import Yq.Types
namespace Yq.Binary64
open Yq.Types

-- A finite binary64 magnitude is m * 2^e.  Subnormals have e = -1074.
structure B where
  neg : Bool
  m : Nat
  e : Int
  deriving Inhabited, BEq

private def scale (base : Nat) (a b : Nat) (e : Int) : Nat × Nat :=
  if e >= 0 then (a*base^e.toNat,b) else (a,b*base^e.natAbs)

private def cmpPow (base a b : Nat) (e : Int) : Bool :=
  let (n,d) := scale base a b (-e)
  n >= d

private def nearestEven (a b : Nat) : Nat :=
  let q := a/b
  let r := a%b
  if 2*r > b || (2*r == b && q%2 == 1) then q+1 else q

def make (neg : Bool) (a b : Nat) : Option B := Id.run do
  if b == 0 then return none
  if a == 0 then return some ⟨neg,0,0⟩
  let k := (a.log2 : Int) - (b.log2 : Int)
  let k := if cmpPow 2 a b k then k else k - 1
  if k > 1023 then return none
  if k < -1075 then return some ⟨neg,0,0⟩
  let e := max (-1074) (k-52)
  let (n,d) := scale 2 a b (-e)
  let m := nearestEven n d
  if m == 0 then return some ⟨neg,0,0⟩
  if m >= 9007199254740992 then
    return if e == 971 then none else some ⟨neg,m/2,e+1⟩
  return some ⟨neg,m,e⟩

def read (s : String) : Option B := do
  let s := (s.replace "_" "").toLower
  let neg := s.startsWith "-"
  let t := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let es := t.splitOn "e"
  if es.length > 2 then none else
  let es' := es[1]?.getD "0"
  let e ← (if es'.startsWith "+" then (es'.drop 1).toString else es').toInt?
  let parts := (es.headD "").splitOn "."
  if parts.length > 2 then none else
  let ds := parts[1]?.getD ""
  let digits := parts.headD "" ++ ds
  let n ← digits.toNat?
  let p := e - (ds.length : Int)
  if n == 0 || p + digits.length < -325 then return ⟨neg,0,0⟩
  if p > 308 then none else
  let (a,b) := scale 10 n 1 p
  make neg a b

private def ratio (v : B) := scale 2 v.m 1 v.e

private def candidate (v : B) (n : Nat) (e : Int) : Bool :=
  let (a,b) := scale 10 n 1 e
  make v.neg a b == some v

private def shortest (v : B) : Nat × Int := Id.run do
  let (a,b) := ratio v
  let k := ((toString a).length : Int) - ((toString b).length : Int)
  let k := if cmpPow 10 a b k then k else k-1
  for i in List.range 17 do
    let exp := k - (i : Int)
    let (n,d) := scale 10 a b (-exp)
    let near := nearestEven n d
    for c in [near,near-1,near+1] do
      if candidate v c exp then return (c,exp)
  let exp := k-16
  let (n,d) := scale 10 a b (-exp)
  return (nearestEven n d,exp)

def reprNum (json : Bool) (v : B) : String := Id.run do
  let sign := if v.neg then "-" else ""
  if v.m == 0 then return sign ++ "0"
  let (n,e) := shortest v
  let ds := (toString n).toList
  let pos := (ds.length : Int) + e
  let ds := (ds.reverse.dropWhile (· == '0')).reverse
  let sci := if json then pos <= -6 || pos > 21 else pos <= -4 || pos > 6
  if sci then
    let k := pos - 1
    let powText := toString k.natAbs
    let fraction := if ds.tail.isEmpty then "" else "." ++ String.ofList ds.tail
    return sign ++ String.singleton (ds.headD '0') ++ fraction ++ "e" ++ (if k < 0 then "-" else "+") ++
      (if powText.length < 2 then "0" else "") ++ powText
  if pos <= 0 then return sign ++ "0." ++ String.ofList (List.replicate pos.natAbs '0' ++ ds)
  if pos >= ds.length then return sign ++ String.ofList (ds ++ List.replicate (pos.toNat-ds.length) '0')
  return sign ++ String.ofList (ds.take pos.toNat) ++ "." ++ String.ofList (ds.drop pos.toNat)

def jsonNode (v : B) : Val :=
  let (a,b) := ratio v
  let n := a/b
  if a%b == 0 && n < 9223372036854775808 + (if v.neg then 1 else 0) then
    num (if v.neg then -Int.ofNat n else Int.ofNat n)
  else .scalar (reprNum false v) {tag := "!!float"}

def calculate (op : String) (a b : B) : String := Id.run do
  let (x,xd) := ratio a
  let (y,yd) := ratio b
  let xi : Int := if a.neg then -Int.ofNat x else Int.ofNat x
  let yi : Int := if b.neg then -Int.ofNat y else Int.ofNat y
  let sgn := a.neg != b.neg
  let inf := fun (neg : Bool) => if neg then "-Inf" else "+Inf"
  if op == "/" && y == 0 then return if x == 0 then "NaN" else inf sgn
  if op == "%" && y == 0 then return "NaN"
  let (neg,n,d) := match op with
    | "%" => (a.neg, (x*yd) % (xd*y), xd*yd)
    | "*" => (sgn,x*y,xd*yd)
    | "/" => (sgn,x*yd,xd*y)
    | _ =>
      let z := xi*(yd : Int) + (if op == "-" then -yi else yi)*(xd : Int)
      (z < 0 || (z == 0 && a.neg && b.neg == (op == "+")),z.natAbs,xd*yd)
  return ((make neg n d).map (reprNum false)).getD (inf neg)

def numericOp (op : String) (a b : Val) : Option Val := do
  if !(op == "+" || op == "-" || op == "*" || op == "/" || op == "%") then none else
  if !(a.tag == "!!int" || a.tag == "!!float") || !(b.tag == "!!int" || b.tag == "!!float") then none else
  if op != "/" && a.tag == "!!int" && b.tag == "!!int" then none else
  let x ← read a.text
  let y ← read b.text
  return .scalar (calculate op x y) {a.ann with tag := "!!float"}

end Yq.Binary64
