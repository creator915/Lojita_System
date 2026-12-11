import Stk.Types
namespace Stk.Misc
open Stk.Types

private def alleles? (c : Char) : Option (Char × Char) :=
  match c.toUpper with
  | 'M' => some ('A','C') | 'R' => some ('A','G') | 'W' => some ('A','T')
  | 'S' => some ('C','G') | 'Y' => some ('C','T') | 'K' => some ('G','T')
  | _ => none

private def listHet (r : Rec) : String := Id.run do
  let mut out := ""
  let mut i := 0
  for c in r.seq.toList do
    i := i+1
    if (alleles? c).isSome then
      out := out ++ r.name ++ "\t" ++ toString i ++ "\t" ++ String.singleton c ++ "\n"
  return out

private def randBase (rs : List Rec) : String := Id.run do
  let mut out := ""
  let mut state : UInt64 := 0
  for r in rs do
    let mut s := ""
    for c in r.seq.toList do
      match alleles? c with
      | none => s := s.push c
      | some (a,b) =>
        state := (25214903917 * state + 11) &&& 281474976710655
        let t := if state < 140737488355328 then b else a
        s := s.push (if c.isLower then t.toLower else t)
    out := out ++ render {name := r.name, seq := s} 60
  return out

private def runLine (name : String) (start stop : Nat) (c : Char) : String :=
  name ++ "\t" ++ toString start ++ "\t" ++ toString stop ++ "\t" ++ String.singleton c ++ "\n"

private def hRuns (rs : List Rec) (n : Nat) : String := Id.run do
  let mut out := ""
  let last := rs.length-1
  for (r,idx) in rs.zipIdx do
    let mut prev := '\x00'
    let mut start := 0
    let mut stop := 0
    for c in r.seq.toList do
      if stop == 0 || c != prev then
        if stop > start && stop - start >= n then out := out ++ runLine r.name start stop prev
        prev := c
        start := stop
      stop := stop+1
    if idx == last && stop > start && stop - start >= n then out := out ++ runLine r.name start stop prev
  return out

private def solid (c : Char) : Bool :=
  c == 'A' || c == 'C' || c == 'G' || c == 'T'

private def kCounts (r : Rec) (query rc : Array Char) : String := Id.run do
  let a := (r.seq.toList.map Char.toUpper).toArray
  let k := query.size
  let mut nf := 0
  let mut nr := 0
  let mut ef := 0
  let mut er := 0
  if k <= a.size then
    for i in [:a.size-k+1] do
      let mut df := 0
      let mut dr := 0
      let mut valid := true
      for j in [:k] do
        let t := a[i+j]!
        if !solid t then
          valid := false
          break
        if query[j]! != t then df := df+1
        if rc[j]! != t then dr := dr+1
        if df > 1 && dr > 1 then break
      if valid then
        if df <= 1 then
          nf := nf+1
          if df == 0 then ef := ef+1
        else if dr <= 1 then
          nr := nr+1
          if dr == 0 then er := er+1
  let (strand,c,e) := if nf > nr then ("+",nf,ef) else ("-",nr,er)
  return r.name ++ "\t" ++ toString a.size ++ "\t" ++ strand ++ "\t" ++
    toString c ++ "\t" ++ toString e ++ "\n"

def run (cmd : String) (o : Opts) (fs : Inputs) : Result := Id.run do
  if cmd == "kfreq" then
    if o.pos.length < 2 then return failure "Usage: seqtk kfreq <kmer> <in.fa>\n"
    let q := (o.path 0).toUpper
    if q.isEmpty then return {code := 139}
    if !q.toList.all solid then
      return {err := "executable: seqtk.c:1794: stk_kfreq: Assertion `c >= 1 && c <= 4' failed.\n", code := 134}
    let some s := fs.get (o.path 1) | return openFail cmd
    return {out := String.join ((records s).map fun r => kCounts r q.toList.toArray (revcomp q).toList.toArray)}
  if o.pos.isEmpty then
    if cmd == "hrun" then return failure "Usage: seqtk hrun <in.fa> [minLen=7]\n"
    return usageFail cmd
  let some s := fs.get (o.path) | return openFail cmd
  let rs := records s
  if cmd == "hrun" then return {out := hRuns rs (atoi (o.pos[1]?.getD "7")).toNat}
  if cmd == "randbase" then return {out := randBase rs}
  return {out := String.join (rs.map listHet)}

end Stk.Misc
