import Stk.Types
namespace Stk.Reads

open Stk.Types

-- Commands without getopt inspect argv literally. With no path they accept a pipe.
def textInput (cmd : String) (o : Opts) (fs : Inputs) (f : List Rec → Result) : Result :=
  if o.pos.isEmpty && fs.tty then
    let r := usageFail cmd
    if r.err.endsWith "\n" then r else {r with err := r.err ++ "\n"}
  else
    match fs.get o.path with
    | none => openFail cmd
    | some s => f (records s)

def countReads (rs : List Rec) : Result :=
  let totals := rs.foldl (fun (a : Nat × Nat) r => (a.1 + 1, a.2 + r.seq.length)) (0, 0)
  {out := toString totals.1 ++ "\t" ++ toString totals.2 ++ "\n"}

def squash (s : String) : String := Id.run do
  let mut prev : Option Char := none
  let mut out := ""
  for c in s.toList do
    if prev != some c then out := out.push c
    prev := some c
  return out

def hpcReads (rs : List Rec) : Result := {out := rs.foldl (fun s r =>
  if r.seq.isEmpty then s else s ++ ">" ++ r.name ++ "\n" ++ cstr (squash r.seq) ++ "\n") ""}

def mateNames (a b : String) : Bool :=
  a == b || match a.toList.reverse, b.toList.reverse with
    | d::'/'::xs, e::'/'::ys => !xs.isEmpty && d.isDigit && e.isDigit && xs == ys
    | _, _ => false

-- The pending slot copies nonempty fields. Its other fields (in particular,
-- an earlier comment) persist when the slot is reused. The second read of
-- a pair is printed directly rather than through the pending slot.
def bufferRead (old new : Rec) : Rec :=
  let copy (s t : String) := if t.isEmpty then s else t
  ⟨copy old.name new.name, copy old.comment new.comment, copy old.seq new.seq, copy old.qual new.qual⟩

def pairText (r : Rec) (pref : Option String) (n : Nat) : String :=
  match pref with
  | none => render r
  | some p => render {r with name := p ++ toString n}

def pairedReads (rs : List Rec) (pref : Option String) : Result := Id.run do
  let mut held : Rec := {}
  let mut n := 1
  let mut out := ""
  for r in rs do
    if held.name.isEmpty then held := bufferRead held r
    else if mateNames held.name r.name then
      out := out ++ pairText held pref n ++ pairText r pref n
      n := n + 1
      held := {held with name := ""}
    else
      if pref.isSome then out := out ++ pairText held pref n
      n := n + 1
      held := bufferRead held r
  if pref.isSome && !held.name.isEmpty then out := out ++ pairText held pref n
  return {out}

def merge (a b : List Rec) (s : String) : Result :=
  match a, b with
  | [], [] => {out := s}
  | [], _::_ => {out := s, err := "[W::stk_mergepe] the 1st file has fewer records.\n"}
  | _::_, [] => {out := s, err := "[W::stk_mergepe] the 2nd file has fewer records.\n"}
  | r::rs, t::ts => merge rs ts (s ++ render r ++ render t)

def mergeInputs (o : Opts) (fs : Inputs) : Result :=
  match o.pos with
  | a::b::_ =>
    match fs.get a, fs.get b with
    | some x, some y => merge (records x) (if a == "-" && b == "-" then [] else records y) ""
    | _, _ => openFail "mergepe"
  | _ => usageFail "mergepe"

def splitName (pref : String) (i : Nat) : String :=
  let digits := toString i
  pref ++ "." ++ String.ofList (List.replicate (5 - digits.length) '0') ++ digits ++ ".fa"

def splitRecords (rs : List Rec) (pref : String) (count width : Nat) : Result := Id.run do
  if count == 0 then return if rs.isEmpty then {} else {code := 1}
  let mut bins := Array.replicate count ""
  let mut i := 0
  for r in rs do
    bins := bins.modify i (· ++ render r width)
    i := if i + 1 == count then 0 else i + 1
  return {files := bins.toList.zipIdx.map fun (s, k) => (splitName pref (k+1), s)}

def splitUsage (o : Opts) : Result :=
  let u := usageFail "split"
  {u with err := ((u.err.replace "[0]" ("[" ++ toString (atoi (o.val 'l' "0")) ++ "]")).replace
    "[10]\n  -l" ("[" ++ toString (atoi (o.val 'n' "10")) ++ "]\n  -l"))}

def splitInput (o : Opts) (fs : Inputs) : Result :=
  match o.pos with
  | pref::p::_ =>
    match fs.get p with
    | some s => splitRecords (records s) pref (o.num 'n' 10) (o.num 'l' 0)
    | none => openFail "split"
  | [_] => {code := 139}
  | [] => splitUsage o

-- Parse the decimal part of a CLI floating-point argument (including scale
-- exponents and an optional leading sign), not just integer percentages.
def parseRate (s : String) : Float := Id.run do
  let cs := s.toList.dropWhile Char.isWhitespace
  let neg := cs.head? == some '-'
  let ds := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let special := (String.ofList (ds.take 3)).toLower
  if special == "inf" then return if neg then (-1.0 / 0.0) else (1.0 / 0.0)
  if special == "nan" then return if neg then -(0.0 / 0.0) else (0.0 / 0.0)
  let whole := ds.takeWhile Char.isDigit
  let tail := ds.drop whole.length
  let (frac, after) := match tail with
    | '.'::rest => let f := rest.takeWhile Char.isDigit; (f, rest.drop f.length)
    | _ => ([], tail)
  let exponent := match after with
    | 'e'::es | 'E'::es => atoi (String.ofList es)
    | _ => 0
  let digits := (whole ++ frac).dropWhile (· == '0')
  let n := (digits.take 32).foldl (fun a c => a*10 + (c.toNat - 48)) (0 : Nat)
  let scale := exponent - Int.ofNat frac.length + Int.ofNat (digits.length - 32)
  let x : Float := if n == 0 || scale < -400 then 0.0
    else if scale > 400 then (1.0 / 0.0)
    else OfScientific.ofScientific n (scale < 0) scale.natAbs
  return if neg then -x else x

-- Decimal display rounded once from the stored IEEE value (including ties
-- to even). trimfq prints the current cutoff with two places in its usage.
def rateText (x : Float) : String := Id.run do
  let bits := x.toBits.toNat
  let sign := if bits >= 2^63 then "-" else ""
  let exp := bits / 2^52 % 2048
  let frac := bits % 2^52
  if exp == 2047 then return sign ++ (if frac == 0 then "inf" else "nan")
  let m := if exp == 0 then frac else 2^52 + frac
  let p := (100*m) * 2^(max 1 exp - 1075)
  let d := 2^(1075 - max 1 exp)
  let base := p / d
  let rem := (p % d) * 2
  let cents := if rem > d || (rem == d && base % 2 == 1) then base+1 else base
  let lo := cents % 100
  return sign ++ toString (cents / 100) ++ "." ++ (if lo < 10 then "0" else "") ++ toString lo

structure TrimCfg where
  cut : Float
  floorLen : Nat
  leftCut : Nat
  rightCut : Nat
  capLen : Nat

def trimCfg (o : Opts) : TrimCfg :=
  ⟨parseRate (o.val 'q' "0.05"), o.num 'l' 30, o.num 'b' 0, o.num 'e' 0, o.num 'L' 0⟩

def probTable : Array Float := ((List.range 256).map fun i =>
  Float.pow 10.0 (-((max 3 (i-33)).toUInt64.toFloat / 10.0))).toArray

-- Earliest window attaining the highest sum of character qualities.
def bestWindow (qs : Array Char) (len : Nat) : Nat := Id.run do
  let mut sum := 0
  let mut best := 0
  let mut bi := 0
  for j in [:qs.size] do
    sum := sum + qs[j]!.toNat
    if j >= len then sum := sum - qs[j-len]!.toNat
    if j+1 >= len && sum > best then
      bi := j+1-len
      best := sum
  return bi

-- Coordinates are a zero-based start and a length. Ties in the best-scoring
-- interval do not move the right endpoint. Zero score does not reset the
-- running start, so a neutral left prefix and neutral right suffix differ.
def trimRange (cfg : TrimCfg) (r : Rec) : Nat × Nat := Id.run do
  let n := r.seq.length
  if cfg.leftCut > 0 || cfg.rightCut > 0 || cfg.capLen > 0 then
    let b := min n cfg.leftCut
    let len := n - cfg.rightCut - b
    return (b, if cfg.capLen > 0 then min len cfg.capLen else len)
  if r.qual.isEmpty || n <= cfg.floorLen then return (0, n)
  let qs := r.qual.toList.toArray
  let mut sum := 0.0
  let mut start := 0
  let mut peak := 0.0
  let mut (beg, len) := (0, 0)
  for i in [:qs.size] do
    let p := probTable[min 255 qs[i]!.toNat]!
    sum := sum + (cfg.cut - p)
    if sum > peak then
      peak := sum
      beg := start
      len := i + 1 - start
    if sum < 0.0 then
      start := i + 1
      sum := 0.0
  if len >= cfg.floorLen then return (beg, len)
  return (if peak > 0.0 then bestWindow qs cfg.floorLen else 0, cfg.floorLen)

def trimText (cfg : TrimCfg) (r : Rec) (emptyFastq : Bool := false) : String :=
  let (b, n) := trimRange cfg r
  let q := !r.qual.isEmpty || emptyFastq
  let seg (s : String) := if b == 0 && n >= s.length then s else ((s.drop b).take n).toString
  (if q then "@" else ">") ++ header r ++ "\n" ++ seg r.seq ++ "\n" ++
    (if q then "+\n" ++ seg r.qual ++ "\n" else "")

def trimUsage (o : Opts) (cfg : TrimCfg) : Result :=
  let u := usageFail "trimfq"
  {u with err := ((u.err.replace "[0.05]" ("[" ++ rateText cfg.cut ++ "]")).replace
    "[30]" ("[" ++ toString (atoi (o.val 'l' "30")) ++ "]"))}

-- Rec deliberately stores the letters and qualities, not the header marker.
-- For trimfq alone, a present '+' section matters even if both are empty.
-- Recover that one bit, and only make this extra pass when it can affect output.
inductive MarkStage where
  | seek
  | bases (seen : Nat)
  | quals (left : Nat)

def emptyFastqMarks (s : String) : Array Bool := Id.run do
  let mut marks : Array Bool := #[]
  let mut st := MarkStage.seek
  for line in linesOf s do
    match st with
    | .seek =>
      if line.contains '>' || line.contains '@' then
        marks := marks.push false
        st := .bases 0
    | .bases seen =>
      if line.startsWith ">" || line.startsWith "@" then
        marks := marks.push false
        st := .bases 0
      else if line.startsWith "+" then
        if seen == 0 then marks := marks.modify (marks.size-1) (fun _ => true)
        st := .quals seen
      else st := .bases (seen + line.length)
    | .quals left =>
      if line.length > left then return marks
      if line.length == left then st := .seek else st := .quals (left - line.length)
  return marks

def trimFile (cfg : TrimCfg) (s : String) : String := Id.run do
  let rs := records s
  let marks := if rs.any (fun r => r.seq.isEmpty) then emptyFastqMarks s else #[]
  let mut i := 0
  let mut out := ""
  for r in rs do
    out := out ++ trimText cfg r (marks[i]?.getD false)
    i := i+1
  return out

def trimInput (o : Opts) (fs : Inputs) : Result :=
  let cfg := trimCfg o
  if o.pos.isEmpty then trimUsage o cfg
  else match fs.get o.path with
    | none => openFail "trimfq"
    | some s => {out := trimFile cfg s}

def run (cmd : String) (o : Opts) (fs : Inputs) : Result :=
  match cmd with
  | "size" => textInput cmd o fs countReads
  | "hpc" => textInput cmd o fs hpcReads
  | "rename" => textInput cmd o fs (pairedReads · (some (o.pos[1]?.getD "")))
  | "dropse" => textInput cmd o fs (pairedReads · none)
  | "mergepe" => mergeInputs o fs
  | "split" => splitInput o fs
  | "trimfq" => trimInput o fs
  | _ => usageFail cmd

end Stk.Reads
