import Aln.Core
namespace Aln.Filter
open Aln.Core

-- Template subsampling uses a 32-bit hash and compares the low 24 bits.
def hashQ (name : String) (seed : UInt32) : Nat :=
  let key := (bytes name).foldl (fun (a : UInt32) b => a*31 + b.toUInt32) 0 ^^^ seed
  let a := key + ~~~(key <<< 15)
  let b := a ^^^ (a >>> 10)
  let d := b + (b <<< 3)
  let f := d ^^^ (d >>> 6)
  let g := f + ~~~(f <<< 11)
  ((g ^^^ (g >>> 16)) &&& 0xffffff).toNat

def initSeed (n : Nat) : UInt32 := Id.run do
  if n == 0 then return 0
  let mut a := #[n.toUInt32]
  for i in [1:345] do
    if i < 31 then
      a := a.push (((a[i-1]?.getD 0).toNat * 16807 % 2147483647).toUInt32)
    else if i < 34 then a := a.push (a[i-31]?.getD 0)
    else a := a.push ((a[i-31]?.getD 0) + (a[i-3]?.getD 0))
  return (a[344]?.getD 0) >>> 1

def boolStr (b : Bool) := if b then "1" else "0"
def truth (s : String) := s != "" && s != "0"

def atom (r : Rec) (e : String) : Option String := Id.run do
  if e.startsWith "[" && e.endsWith "]" then return some (r.tag (take (drop e 1) 2))
  if e.startsWith "\"" && e.endsWith "\"" then return some (take (drop e 1) (e.length-2))
  if e.startsWith "flag." then
    let name := (drop e 5).toUpper
    let some f := flag? (if name == "PROPER_PAIR" then "PROPER_PAIR" else name) | return none
    return some (boolStr (r.has f))
  if let some n := parseNum e then return some (toString n)
  if e.toInt?.isSome then return some e
  match e with
  | "qname" => return some r.name
  | "mapq" => return some (toString r.mq)
  | "cigar" => return some r.cigar
  | "flag" => return some (toString r.flag)
  | "rname" => return some r.ref
  | "pos" => return some (toString r.pos)
  | "endpos" => return some (toString r.last)
  | "mpos" | "pnext" => return some (toString r.mpos)
  | "mrname" | "rnext" => return some (if r.mate == "=" then r.ref else r.mate)
  | "tlen" | "isize" => return some (toString r.tlen)
  | "seq" => return some r.seq
  | "qual" => return some r.qual
  | "qlen" => return some (toString (cigarLen r.cigar "MIS=X"))
  | "rlen" => return some (toString (cigarLen r.cigar))
  | "sclen" => return some (toString (cigarLen r.cigar "S"))
  | "hclen" => return some (toString (cigarLen r.cigar "H"))
  | _ => return none

def opInfo : List (String × Nat) :=
  [("||",1),("&&",2),("==",3),("!=",3),("=~",3),("!~",3),(">=",4),("<=",4),("<",4),(">",4),
   ("|",5),("^",6),("&",7),("+",8),("-",8),("*",9),("/",9),("%",9)]

def splitExpr (e : String) : Option (String × String × String) := Id.run do
  let mut depth := 0
  let mut quoted := false
  let mut best := 10
  let mut atPos := 0
  let mut op := ""
  let mut skip := 0
  for (c,i) in e.toList.zipIdx do
    if i < skip then continue
    if c == '"' then quoted := !quoted
    if quoted then continue
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if i == 0 || depth > 0 || !"|&=!<>+-*/%^".contains c then continue
    if let some (key,prec) := opInfo.find? (fun k => (drop e i).startsWith k.1) then
      skip := i + key.length
      if prec <= best then
        op := key
        best := prec
        atPos := i
  if best == 10 then return none
  return some (take e atPos,op,drop e (atPos+op.length))

def applyOp (a op b : String) : String := Id.run do
  let x := int a
  let y := int b
  if (a == "" || b == "") && !["&&","||"].contains op then return "0"
  match op with
  | "||" => return boolStr (truth a || truth b)
  | "&&" => return boolStr (truth a && truth b)
  | "==" => return boolStr (a == b)
  | "!=" => return boolStr (a != b)
  | "=~" | "!~" =>
    let test := if b.startsWith "^" then a.startsWith (drop b 1) else
                if b.endsWith "$" then a.endsWith (take b (b.length-1)) else a.contains b
    return boolStr (test == (op == "=~"))
  | ">=" => return boolStr (x >= y)
  | "<=" => return boolStr (x <= y)
  | "<" => return boolStr (x < y)
  | ">" => return boolStr (x > y)
  | "&" => return toString (x.toNat &&& y.toNat)
  | "|" => return toString (x.toNat ||| y.toNat)
  | "^" => return toString (x.toNat ^^^ y.toNat)
  | "+" => return toString (x+y)
  | "-" => return toString (x-y)
  | "*" => return toString (x*y)
  | "/" => return toString (x/y)
  | _ => return toString (x%y)

def evalExpr (r : Rec) (e : String) : Nat → Option String
  | 0 => none
  | n+1 => do
    let s := trim e
    if let some (a,op,b) := splitExpr s then
      return applyOp (← evalExpr r a n) op (← evalExpr r b n)
    if s.startsWith "!" then return boolStr (!truth (← evalExpr r (drop s 1) n))
    if s.endsWith ")" && s.contains '(' then
      let fn := (s.splitOn "(").headD ""
      let v ← evalExpr r (take (drop s (fn.length+1)) (s.length-fn.length-2)) n
      match fn with
      | "" => return v
      | "length" => return toString v.length
      | "abs" => return toString (int v).natAbs
      | "exists" => return boolStr (v != "")
      | _ => none
    else atom r s

def bed (s : String) : List (String × Nat × Nat) := (lines s).filterMap fun l =>
  let fs := ((l.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
  match fs with
  | a::b::c::_ => if b.toNat?.isSome then some (a,nat b + 1,nat c) else none
  | [a,b] => some (a,nat b,nat b)
  | _ => none

def inBed (r : Rec) (bs : List (String × Nat × Nat)) :=
  bs.any (fun (a,b,c) => a == r.ref && r.pos <= c && r.last >= b)

def inRegion (r : Rec) (s : String) : Bool := Id.run do
  if s == "." then return true
  if s == "*" then return r.ref == "*"
  if s == r.ref then return true
  let [name,reg] := s.splitOn ":" | return false
  let ps := (reg.replace "," "").splitOn "-"
  let endPos := (ps[1]?.getD "").toNat?.getD 2147483647
  return r.ref == name && r.pos <= endPos && r.last >= nat (ps.headD "")

end Aln.Filter
