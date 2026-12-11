import Bed.Types
import Bed.Help
namespace Bed.Pairs
open Bed.Types

structure PairRec where
  l : Rec
  r : Rec
  fields : List String
  deriving Inhabited

def parse (s : String) : Except Res (List PairRec) := do
  let mut ret := []
  let mut n := 0
  for line in s.splitOn "\n" do
    n := n+1
    if line == "" || headerLine line then continue
    let f := ((line.dropEndWhile (· == '\r')).toString).splitOn "\t"
    if f.length < 6 then throw (fail "It looks as though you have less than 6 columns.  Are you sure your files are tab-delimited?\n")
    if f.length == 9 then throw (fail ("Unexpected number of fields: " ++ toString n ++ ".  Verify that your files are TAB-delimited and that your BEDPE file has 6,7,8 or 10 fields.  Exiting...\n"))
    let side := fun (i strand : Nat) => do
      let some start := (atS f (i+1)).toInt? | throw {code := 134,err := "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  stoll\n"}
      let some stop := (atS f (i+2)).toInt? | throw {code := 134,err := "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  stoll\n"}
      let fs := [atS f i,toString start,toString stop,atS f 6,atS f 7,atS f strand]
      pure (Rec.mk (atS f i) start stop fs "bed")
    ret := ⟨← side 0 8, ← side 3 9, f⟩ :: ret
  return ret.reverse

def isHit (frac : Float) (same opp : Bool) (a b : Rec) : Bool :=
  let ov := overlap a b
  ov > 0 && Float.ofInt ov >= Float.ofInt a.width * frac && (!same || a.strand == b.strand) && (!opp || a.strand != b.strand)
def errKind (c : Ctx) (msg : String) := fail ("\n*****\n*****ERROR: " ++ msg ++ "\n*****\n" ++ (Bed.Help.help c.cmd).err)

def toBed (c : Ctx) (ps : List PairRec) : Res := Id.run do
  let t := c.val "-type" "either"
  if !["either","both","neither","xor","notboth","ispan","ospan","notispan","notospan"].contains t then return errKind c "Request \"either\" or \"both\" or \"neither\" or \"xor\" or \"notboth\" or \"ispan\" or \"ospan\" or \"notispan\" or \"notospan\""
  let b := c.recs "-b"
  let frac := decimal (c.val "-f" "0.000000001")
  let hit := isHit frac (c.has "-s") (c.has "-S")
  let mut out := #[]
  for a in ps do
    let aa := tab a.fields
    if t.endsWith "span" then
      if a.l.chrom != a.r.chrom then continue
      let (l,r) := if a.l.start <= a.r.start then (a.l,a.r) else (a.r,a.l)
      let inner := t.endsWith "ispan"
      let sp := l.coords (if inner then l.stop else l.start) (if inner then r.start else r.stop)
      let hits := b.filter (hit sp)
      if t.startsWith "not" then
        if hits.isEmpty then out := out.push aa
      else
        for v in hits do out := out.push (aa ++ "\t" ++ v.text)
    else
      let x := b.filter (hit a.l)
      let y := b.filter (hit a.r)
      let both := !x.isEmpty && !y.isEmpty
      if x.isEmpty && y.isEmpty then
        if ["neither","notboth"].contains t then out := out.push aa
      else if t == "either" || (both && t == "both") || (!both && ["notboth","xor"].contains t) then
        for v in x ++ y do out := out.push (aa ++ "\t" ++ v.text)
  return ok (lines out.toList)

def repB (b : PairRec) (flip : Bool) : String :=
  let (l,r) := if flip then (b.r,b.l) else (b.l,b.r)
  tab ([l.chrom,toString l.start,toString l.stop,r.chrom,toString r.start,toString r.stop,l.name,(if flip then "" else atS b.fields 7),l.strand,r.strand])

def toPair (c : Ctx) (ps qs : List PairRec) : Res := Id.run do
  let t := c.val "-type" "both"
  if !["both","neither","either","notboth"].contains t then return errKind c "Request \"both\",\"neither\",\"either\",or \"notboth\""
  let frac := decimal (c.val "-f" "0.000000001")
  let slop := int (c.val "-slop")
  let widen := fun (r : Rec) => r.coords (max 0 (r.start - (if c.has "-ss" && r.strand == "+" then 0 else slop))) (r.stop + (if c.has "-ss" && r.strand == "-" then 0 else slop))
  let mut out := #[]
  for a in ps do
    let l := widen a.l
    let r := widen a.r
    let mut someHit := false
    let mut fullHit := false
    for flip in [false,true] do
      for b in qs do
        if c.has "-rdn" && a.l.name == b.l.name then continue
        let (u,v) := if flip then (b.r,b.l) else (b.l,b.r)
        let h1 := isHit frac (!c.has "-is") false l u
        let h2 := isHit frac (!c.has "-is") false r v
        if h1 || h2 then someHit := true
        if h1 && h2 then fullHit := true
        if (t == "both" && h1 && h2) || (t == "either" && (h1 || h2)) then
          out := out.push (tab a.fields ++ "\t" ++ repB b (if h1 && h2 then false else if h1 then flip else !flip))
    if (t == "neither" && !someHit) || (t == "notboth" && !fullHit) then out := out.push (tab a.fields)
  return ok (lines out.toList)

def run (c : Ctx) : Res :=
  match parse (c.input "-a") with
  | .error e => e
  | .ok as' => if c.cmd == "pairtobed" then toBed c as' else
      match parse (c.input "-b") with
      | .error e => e
      | .ok bs => toPair c as' bs

end Bed.Pairs
