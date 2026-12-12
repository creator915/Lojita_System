import Aln.Core
import Std.Data.HashMap.Basic
namespace Aln.Mark
open Aln.Core

def eligible (o : Opts) (r : Rec) : Bool :=
  !r.has (4 + 256 + 2048) && (o.has "include-fails" || !r.has 512)

def paired (r : Rec) : Bool := r.has 1 && !r.has 8

def clearDup (r : Rec) : Rec :=
  {r with flag := r.flag &&& 0xfbff,
          tags := r.tags.filter fun t => !["do:", "dt:", "dc:"].contains (take t 3)}

-- Keep negative starts distinct when clipping extends past position one.
def endPoint (p : Nat) (cg : String) (rev : Bool) : Int :=
  let ops := cigarOps cg
  let clip := ((if rev then ops.reverse else ops).takeWhile fun x =>
    x.2 == 'H' || x.2 == 'S').foldl (fun n x => n+x.1) 0
  if rev then Int.ofNat (p + max 1 (cigarLen cg) + clip - 1)
  else Int.ofNat p - Int.ofNat clip

def score (r : Rec) : Nat :=
  (if r.qual == "*" then r.len * 255 else
    r.qual.toList.foldl (fun n q => if q.toNat >= 48 then n + (q.toNat-33) else n) 0) +
  (if paired r then nat (r.tag "ms") else 0)

abbrev Point := String × Int × Bool
abbrev Key := Point × String × String × Option (Point × Bool)

structure Entry where
  i : Nat
  r : Rec
  key : Key
  points : Nat

def entry (o : Opts) (i : Nat) (r : Rec) : Entry :=
  let rg := if o.has "use-read-groups" then r.tag "RG" else ""
  let bc := if o.has "barcode-tag" then r.tag (o.get "barcode-tag")
            else if o.has "barcode-name" then ((r.name.splitOn ":")[7]?).getD ""
            else ""
  let rev := r.has 16
  let mr := r.has 32
  let ref := if r.mate == "=" then r.ref else r.mate
  let p := endPoint r.pos r.cigar rev
  let q := endPoint r.mpos (r.tag "MC") mr
  -- Same-strand templates use their outer ends in template mode.
  -- Distinguish the two records even when both ends coincide.
  let same := paired r && rev == mr
  let left := same && (ref != r.ref && r.has 64 ||
    ref == r.ref && (p < q || (p == q && r.has 64)))
  let outer := same && o.get "m" != "s"
  let u := if outer then endPoint r.pos r.cigar (!left) else p
  let v := if outer then endPoint r.mpos (r.tag "MC") left else q
  let other := if paired r then some ((ref,v,mr),left) else none
  ⟨i,r,((r.ref,u,rev),rg,bc,other),score r⟩

def singleKey (x : Entry) : Key :=
  let r := x.r
  ((r.ref,endPoint r.pos r.cigar (r.has 16),r.has 16),x.key.2.1,x.key.2.2.1,none)

def better (x y : Entry) : Bool :=
  if paired x.r != paired y.r then paired x.r
  else if x.r.has 512 != y.r.has 512 then y.r.has 512
  else if x.points != y.points then x.points > y.points
  else paired x.r && x.r.name < y.r.name

abbrev Winners := Std.HashMap Key Entry

def compete (w : Winners) (k : Key) (x : Entry) : Winners :=
  match w.get? k with
  | some y => if better x y then w.insert k x else w
  | none => w.insert k x

def error (s : String) := "samtools markdup: error, " ++ s ++ ".\n\n"

-- A pair competes for its own template and also displaces any singleton
-- at the same end. The converse does not hold.
def indexReads (o : Opts) (s : Sam) (xs : List Entry) : Except String Winners := do
  let refs := s.refs.map Prod.fst
  let mut prev := (0,0)
  let mut w : Winners := {}
  for x in xs do
    let r := x.r
    if r.ref != "*" then
      let t := refs.idxOf r.ref
      if t < prev.1 || (t == prev.1 && r.pos < prev.2) then
        throw (error "not in coordinate sorted order")
      prev := (t,r.pos)
    if !eligible o r then continue
    if paired r then
      if r.tag "MC" == "" then
        throw (error "no MC tag. Please run samtools fixmate on file first" ++
               error "unable to assign pair hash key")
      if let some y := w.get? x.key then
        if r.tag "ms" == "" || y.r.tag "ms" == "" then
          throw (error "no ms score tag. Please run samtools fixmate on file first" ++
                 error ("unable to get score for read '" ++ r.name ++ "'"))
      w := compete w (singleKey x) x
    w := compete w x.key x
  if s.bad != 0 then throw (error "unable to read from file")
  return w

def near (d : Nat) (a b : String) : Bool := Id.run do
  if d == 0 then return false
  let ay::ax::ap := (a.splitOn ":").reverse | return false
  let by'::bx::bp := (b.splitOn ":").reverse | return false
  if ap != bp || [ax,ay,bx,by'].any (·.toNat?.isNone) then return false
  let close := fun (a b : Nat) => decide (a-b+(b-a) <= d)
  return close (nat ax) (nat bx) && close (nat ay) (nat by')

structure Link where
  original : String
  optical : Bool

structure Dups where
  primary : Std.HashMap Nat Link := {}
  names : Std.HashMap String Link := {}
  extra : Std.HashMap Nat Nat := {}

def findDups (o : Opts) (xs : List Entry) (w : Winners) : Dups := Id.run do
  let mut d : Dups := {}
  for x in xs do
    if !eligible o x.r then continue
    let some y := w.get? x.key | continue
    if x.i == y.i then continue
    let l : Link := ⟨y.r.name,near (o.num "d") x.r.name y.r.name⟩
    d := {primary := d.primary.insert x.i l, names := d.names.insert x.r.name l,
          extra := d.extra.insert y.i (d.extra.getD y.i 0 + 1)}
  return d

def mark (o : Opts) (r : Rec) (l : Link) : Rec :=
  let tags := r.tags ++ (if o.has "t" then ["do:Z:" ++ l.original] else []) ++
    (if o.num "d" > 0 then [if l.optical then "dt:Z:SQ" else "dt:Z:LB"] else [])
  {r with flag := r.flag ||| 1024, tags}

structure Stats where
  read : Nat := 0
  written : Nat := 0
  pairs : Nat := 0
  single : Nat := 0
  dp : Nat := 0
  ds : Nat := 0
  dn : Nat := 0
  op : Nat := 0
  os : Nat := 0
  onp : Nat := 0

def render (o : Opts) (xs : List Entry) (d : Dups) : Strs × Stats := Id.run do
  let mut st : Stats := {read := xs.length}
  let mut out := []
  for x in xs do
    let mut r := x.r
    if eligible o r then
      let p := paired r
      if p then st := {st with pairs := st.pairs+1}
      else st := {st with single := st.single+1}
      if let some l := d.primary.get? x.i then
        r := mark o r l
        if p then st := {st with dp := st.dp+1, op := st.op+l.optical.toNat}
        else st := {st with ds := st.ds+1, os := st.os+l.optical.toNat}
      else if o.has "duplicate-count" && !r.has 1024 then
        r := {r with tags := r.tags ++ ["dc:i:" ++ toString (d.extra.getD x.i 0 + 1)]}
    else if o.has "S" && r.has (4 + 256 + 2048) then
      if let some l := d.names.get? r.name then
        r := mark o r l
        st := {st with dn := st.dn+1, onp := st.onp+l.optical.toNat}
    if o.has "r" && r.has 1024 then continue
    st := {st with written := st.written+1}
    out := r.line :: out
  return (out.reverse,st)

-- Find the integral part of X solving distinct = X * (1 - exp(-n/X)).
-- Approximate the exponential by repeated squaring in fixed point.
def estimate (n dup : Nat) : Nat := Id.run do
  if n <= dup || dup == 0 then return 0
  let unit := 2^96
  let mut lo := n - dup
  let mut hi := n*n + 1
  for _ in [0:hi.log2+1] do
    let m := (lo+hi)/2
    let mut e := unit - unit*n/(m*2^40)
    for _ in [0:40] do
      e := e*e/unit
    if m*(unit-e) <= (n-dup)*unit then lo := m else hi := m
  return lo

def report (c : Ctx) (o : Opts) (s : Stats) : String × String :=
  let n := (s.pairs-s.op)/2
  let dup := (s.dp-s.op)/2
  let warning := if n <= dup || dup == 0 then
    "samtools markdup: warning, unable to calculate estimated library size. Read pairs " ++
    toString n ++ " should be greater than duplicate pairs " ++ toString dup ++
    ", which should both be non zero.\n\n" else ""
  let fields := [
    ("READ",s.read),("WRITTEN",s.written),("EXCLUDED",s.read-s.pairs-s.single),
    ("EXAMINED",s.pairs+s.single),("PAIRED",s.pairs),("SINGLE",s.single),
    ("DUPLICATE PAIR",s.dp),("DUPLICATE SINGLE",s.ds),
    ("DUPLICATE PAIR OPTICAL",s.op),("DUPLICATE SINGLE OPTICAL",s.os),
    ("DUPLICATE NON PRIMARY",s.dn),("DUPLICATE NON PRIMARY OPTICAL",s.onp),
    ("DUPLICATE PRIMARY TOTAL",s.dp+s.ds),("DUPLICATE TOTAL",s.dp+s.ds+s.dn),
    ("ESTIMATED_LIBRARY_SIZE",estimate n dup)]
  let body := if o.has "json" then
      "{\n    \"COMMAND\": " ++ reprStr c.cl ++ ",\n" ++
      String.intercalate ",\n" (fields.map fun (k,v) =>
        "    \"" ++ k ++ "\": " ++ toString v) ++ "\n}\n"
    else "COMMAND: " ++ c.cl ++ "\n" ++
      unlines (fields.map fun (k,v) => k ++ ": " ++ toString v) ++ "\n"
  (warning,body)

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := parse c.args "lfTdmO@" ["read-coords","coords-order","barcode-tag","barcode-rgx",
    "input-fmt-option","output-fmt-option","reference","verbosity"]
    [("mode","m"),("output-fmt","O"),("threads","@")]
  let c := c.permuted o.pos
  let path := o.file
  let dest := o.pos[1]?.getD "-"
  if !c.exists path then
    return fail (openErr path ++ "samtools markdup: error, failed to open \"" ++ path ++
                 "\" for input: No such file or directory\n")
  let s := loadSam path
  if s.header.any (fun h => h.startsWith "@HD\t" && (h.splitOn "\t").contains "SO:queryname") then
    return fail (error "queryname sorted, must be sorted by coordinate")
  let head := if o.has "no-PG" then s.header else pg c s.header
  let xs := s.reads.zipIdx.map fun (r,i) => entry o i (if o.has "c" then clearDup r else r)
  match indexReads o s xs with
  | .error msg => return (fail (s.warn ++ msg)).put dest (unlines head)
  | .ok w =>
    let (rows,stats) := render o xs (findDups o xs w)
    let res := ({err := s.warn} : Resp).put dest (unlines (head ++ rows))
    if !(o.has "s" || o.has "f" || o.has "json") then return res
    let (warn,body) := report c o stats
    let res := {res with err := res.err ++ warn}
    if o.has "f" then return res.put (o.get "f") body
    return {res with err := res.err ++ body}

end Aln.Mark
