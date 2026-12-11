import Std.Data.HashMap.Basic
import Stk.Types
namespace Stk.Regions

open Stk.Types

-- A requested span is zero-based and end-exclusive internally. 'numbered'
-- distinguishes a coordinate request covering the full record from a name.
structure Region where
  beg : Nat := 0
  stop : Option Nat := none
  numbered : Bool := false
  minus : Bool := false
  deriving Inhabited

abbrev RegionIndex := Std.HashMap String (List Region)

-- A single separator ends each field, so neighboring delimiters produce an
-- empty field. With strand support the format is strictly tab-delimited.
def fields (s : String) (tabs : Bool) : List String :=
  if tabs then s.splitOn "\t"
  else (s.toList.splitOnP Char.isWhitespace).map String.ofList

def numberField (tabs : Bool) (s : String) : Option Nat :=
  if tabs then s.toNat?
  else if (s.toList.head?.map Char.isDigit).getD false then some (atoi s).toNat
  else none

def addRegion (tabs : Bool) (idx : RegionIndex) (line : String) : RegionIndex := Id.run do
  let f := fields line tabs
  let name := f.head?.getD ""
  if name.isEmpty then return idx
  let minus := tabs && (f[5]?.getD "").startsWith "-"
  let region : Region := match f[1]?.bind (numberField tabs) with
    | none => { minus }
    | some x =>
      match f[2]?.bind (numberField tabs) with
      | some y => { beg := x, stop := some y, numbered := true, minus }
      | none => { beg := x - 1, stop := if x == 0 then none else some x, numbered := true, minus }
  return idx.insert name (region :: idx.getD name [])

def slice (cs : Array Char) (beg stop : Nat) : String :=
  String.ofList (cs.extract beg stop).toList

def writePart (s : String) (width : Nat) : String :=
  if s.isEmpty then "" else wrapLine s width

def subseq (o : Opts) (fs : Inputs) : Result := Id.run do
  if o.pos.length < 2 then return usageFail "subseq"
  let some bed := fs.get (o.path 1)
    | return failure ("[E::stk_subseq] failed to read the list of regions in file '" ++ o.path 1 ++ "'\n")
  let some src := fs.get o.path
    | return failure "[E::stk_subseq] failed to open the input file/stream\n"
  if o.path == "-" && o.path 1 == "-" then return {}
  let strand := o.has 's'
  let tab := o.has 't'
  let width := o.num 'l' 0
  let idx := (linesOf bed).foldl (addRegion strand) {}
  let mut out := ""
  let mut err := ""
  for rec in records src do
    if let some regs := idx[rec.name]? then
      let seq := rec.seq.toList.toArray
      let qual := rec.qual.toList.toArray
      let sigil := if qual.isEmpty then ">" else "@"
      for rg in regs.reverse do
        if rg.beg >= seq.size then
          err := err ++ "[subseq] " ++ rec.name ++ ": " ++ toString rg.beg ++ " >= " ++ toString seq.size ++ "\n"
        else
          let stop := min seq.size (rg.stop.getD seq.size)
          let startLabel := toString (rg.beg + 1)
          let sub := slice seq rg.beg stop
          let sub := if rg.minus then revcomp sub else sub
          if tab then
            out := out ++ rec.name ++ "\t" ++ startLabel ++ (if strand then "\t\n" else "\t") ++ sub ++ "\n"
          else
            let suffix := if rg.numbered then ":" ++ startLabel ++ "-" ++ toString stop else ""
            out := out ++ sigil ++ header { rec with name := rec.name ++ suffix } ++ "\n"
            if strand then out := out ++ sub ++ "\n"
            else
              out := out ++ writePart sub width
              if !qual.isEmpty then
                out := out ++ "+\n" ++ writePart (slice qual rg.beg stop) width
  return { out, err }

abbrev Changes := Std.HashMap Nat Char
abbrev ChangeIndex := Std.HashMap String Changes

-- The change table reader consumes four whitespace-delimited fields and then
-- skips any remaining columns on that line.
inductive ChangeField where
  | name
  | position (key : String)
  | oldBase (key : String) (pos : Nat)
  | newBase (key : String) (pos : Nat)

def changeIndex (s : String) : ChangeIndex := Id.run do
  let mut idx : ChangeIndex := {}
  let mut field := ChangeField.name
  for line in linesOf s do
    for token in fields line false do
      match field with
      | .name => field := .position token
      | .position k => field := .oldBase k (atoi token).toNat
      | .oldBase k n => field := .newBase k n
      | .newBase k n =>
        if let [c] := token.toList then
          if c.isAlpha && n > 0 then
            let changes := idx.getD k {}
            idx := idx.insert k (changes.insert (n - 1) c)
        field := .name
        break
  return idx

def applyChanges (s : String) (changes : Changes) : String := Id.run do
  let mut i := 0
  let mut out := ""
  for c in s.toList do
    out := out.push (changes.getD i c)
    i := i + 1
  return out

def mutfa (o : Opts) (fs : Inputs) : Result := Id.run do
  if o.pos.length < 2 then return usageFail "mutfa"
  let some changes := fs.get (o.path 1) | return openFail "mutfa"
  let some seqs := fs.get o.path | return openFail "mutfa"
  if o.path == "-" && o.path 1 == "-" then return {}
  let idx := changeIndex changes
  let mut out := ""
  for rec in records seqs do
    let seq := match idx[rec.name]? with
      | none => rec.seq
      | some changes => applyChanges rec.seq changes
    out := out ++ render { name := rec.name, seq } 60
  return { out }

-- Both paired commands advance in input order (not by name). The first
-- input determines record count and labels; mismatches are warnings.
def paired {S : Type} (cmd : String) (o : Opts) (fs : Inputs) (init : S)
    (combine : S → Rec → Rec → String × S) (footer : S → String) : Result := Id.run do
  if o.pos.length < 2 then return usageFail cmd
  let some left := fs.get o.path | return openFail cmd
  let some right := fs.get (o.path 1) | return openFail cmd
  let lefts := records left
  let mut rights := if o.path == "-" && o.path 1 == "-" then [] else records right
  if !lefts.isEmpty && rights.isEmpty then return { code := 139 }
  let mut lastName := ""
  let mut state := init
  let mut out := ""
  let mut err := ""
  let tag := "[stk_" ++ cmd ++ "] "
  for a in lefts do
    let b := rights.headD { name := lastName }
    rights := rights.drop 1
    lastName := b.name
    if a.name != b.name then
      err := err ++ tag ++ "Different sequence names: " ++ a.name ++ " != " ++ b.name ++ "\n"
    if a.seq.length != b.seq.length then
      err := err ++ tag ++ "Unequal sequence length: " ++ toString a.seq.length ++ " != " ++ toString b.seq.length ++ "\n"
    let (seq, next) := combine state a b
    out := out ++ render { name := a.name, seq } 60
    state := next
  return { out, err := err ++ footer state }

def maskBase (src mask : Char) : Char :=
  match mask with
  | 'x' => src.toLower
  | 'X' => src
  | c => c

def famask (o : Opts) (fs : Inputs) : Result :=
  paired "famask" o fs ()
    (fun _ a b => (String.ofList (List.zipWith maskBase a.seq.toList b.seq.toList), ()))
    (fun _ => "")

structure MergeCfg where
  intersect : Bool
  maskN : Bool
  suppress : Bool
  random : Bool
  qualCutoff : Nat

structure Counts where
  same : Nat := 0
  diff : Nat := 0
  homHet : Nat := 0
  hetHom : Nat := 0
  hetHet : Nat := 0
  deriving Inhabited

def Counts.tally (s : Counts) (a b na nb : Nat) : Counts :=
  match na, nb with
  | 1, 1 => if a == b then { s with same := s.same + 1 } else { s with diff := s.diff + 1 }
  | 1, 2 => { s with homHet := s.homHet + 1 }
  | 2, 1 => { s with hetHom := s.hetHom + 1 }
  | 2, 2 => { s with hetHet := s.hetHet + 1 }
  | _, _ => s

def Counts.summary (s : Counts) : String :=
  "[stk_mergefa] (same,diff,hom-het,het-hom,het-het)=(" ++
    String.intercalate "," ([s.same, s.diff, s.homHet, s.hetHom, s.hetHet].map toString) ++ ")\n"

structure MergeState where
  counts : Counts := {}
  rng : UInt32 := 0x1330e
  deriving Inhabited

def alleleCount : Nat → Nat
  | 1 | 2 | 4 | 8 => 1
  | 3 | 5 | 6 | 9 | 10 | 12 => 2
  | 7 | 11 | 13 | 14 => 3
  | 15 => 4
  | _ => 0

def codeChars : Array Char := #['x','A','C','M','G','R','S','V','T','W','Y','H','K','D','B','N']

-- Only bit 17 of the LCG is observed. Multiplication and addition modulo
-- 2^18 suffice for the entire stream, including across record boundaries.
def draw (rng : UInt32) : Bool × UInt32 :=
  let next := (rng * 0xe66d + 11) &&& 0x3ffff
  ((next &&& 0x20000) != 0, next)

def firstAllele (mask : Nat) : Nat :=
  if (mask &&& 1) != 0 then 1 else if (mask &&& 2) != 0 then 2
  else if (mask &&& 4) != 0 then 4 else 8

-- Return the new mask, whether it may be upper case, and the new RNG state.
def pickMask (a b na nb : Nat) (rng : UInt32) : Nat × Bool × UInt32 := Id.run do
  let u := a ||| b
  if alleleCount u > 2 then return (a, false, rng)
  if na == 1 && nb == 1 then return (u, true, rng)
  let (keep, r) := draw rng
  if keep then return (u, true, r)
  if a != b then return (a &&& b, true, r)
  let (low, r') := draw r
  let first := firstAllele u
  return (if low then first else u - first, true, r')

def goodBase (c : Char) (qual : Array Char) (i cutoff : Nat) : Bool :=
  c.isUpper && ((qual[i]?.map fun q => decide (q.toNat >= cutoff)).getD true)

def mergeRecord (cfg : MergeCfg) (s : MergeState) (x y : Rec) : String × MergeState := Id.run do
  let qa := x.qual.toList.toArray
  let qb := y.qual.toList.toArray
  let mut rng := s.rng
  let mut counts := s.counts
  let mut out := ""
  let mut i := 0
  for ca in x.seq.toList, cb in y.seq.toList do
    let a := ntMask ca
    let b := ntMask cb
    let na := alleleCount a
    let nb := alleleCount b
    let ga := goodBase ca qa i cfg.qualCutoff
    let gb := goodBase cb qb i cfg.qualCutoff
    let good := if cfg.intersect then ga || gb else ga && gb
    if good then counts := counts.tally a b na nb
    let (mask, upper, next) :=
      if cfg.intersect then (a &&& b, !(cfg.maskN && (a == 15 || b == 15)), rng)
      else if cfg.random then pickMask a b na nb rng
      else (a ||| b, true, rng)
    rng := next
    let c := codeChars.getD mask 'N'
    let upper := good && upper && (!cfg.suppress || (na == 1 && nb == 1))
    out := out.push (if upper then c else c.toLower)
    i := i + 1
  return (out, { counts, rng })

def mergefa (o : Opts) (fs : Inputs) : Result := Id.run do
  if o.has 'i' && o.has 'm' then
    return failure "[stk_mergefa] `-i' and `-h' cannot be applied at the same time.\n"
  let cfg : MergeCfg := {
    intersect := o.has 'i' || o.has 'm'
    maskN := o.has 'm'
    suppress := o.has 'h'
    random := o.has 'r'
    qualCutoff := (33 + atoi (o.val 'q' "0")).toNat
  }
  return paired "mergefa" o fs {} (mergeRecord cfg) (fun s => s.counts.summary)

def run (cmd : String) (o : Opts) (fs : Inputs) : Result :=
  match cmd with
  | "subseq" => subseq o fs
  | "mutfa" => mutfa o fs
  | "famask" => famask o fs
  | "mergefa" => mergefa o fs
  | _ => usageFail cmd

end Stk.Regions
