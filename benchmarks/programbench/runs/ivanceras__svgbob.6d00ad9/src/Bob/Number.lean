import Std.Data.HashMap.Basic
namespace Bob.Number

-- IEEE binary32 magnitudes (positive bits) with an independent sign bit.
structure F where
  neg : Bool
  mag : Nat
  deriving Inhabited

def infMag : Nat := 255 * 2^23

private def mulPow (p q b : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (p,q*b^e.natAbs) else (p*b^e.toNat,q)

private def rounded (n d : Nat) : Nat :=
  let v := n/d
  let rem2 := 2*(n%d)
  if rem2 > d || (rem2 == d && v%2 == 1) then v+1 else v

def pack (p q : Nat) : Nat := Id.run do
  if p == 0 then return 0
  let approx := (p.log2 : Int) - (q.log2 : Int)
  let (n,d) := mulPow q 1 2 approx
  let e := if p*d < n then approx-1 else approx
  if e > 127 then return infMag
  if e < -150 then return 0
  let exp := max e (-126)
  let (pn,qn) := mulPow p q 2 (23-exp)
  let mant := rounded pn qn
  return (exp+126).toNat * 2^23 + mant

def fraction (m : Nat) : Nat × Nat :=
  let ex : Nat := m/2^23
  let rest : Nat := m%2^23
  if ex == 0 then (rest,2^149) else mulPow (rest+2^23) 1 2 ((ex : Int)-150)

private def desig (s : String) : String :=
  if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s

def parse (s : String) : F := Id.run do
  let neg := s.startsWith "-"
  let s := (desig s).toLower
  if s == "nan" then return ⟨false,infMag+1⟩
  if s == "inf" || s == "infinity" then return ⟨neg,infMag⟩
  let parts := s.splitOn "e"
  let exp := (parts[1]?.map fun e => if e.startsWith "+" then (desig e).toInt?.getD 0 else e.toInt?.getD 0).getD 0
  let mant := (parts.headD "").splitOn "."
  let right := mant[1]?.getD ""
  let str := (mant.headD "" ++ right)
  let str := String.ofList (str.toList.dropWhile (· == '0'))
  if str.isEmpty then return ⟨neg,0⟩
  let order := exp - (right.length : Int) + (str.length : Int)
  if order > 40 then return ⟨neg,infMag⟩
  if order < -50 then return ⟨neg,0⟩
  let (p,q) := mulPow (str.toNat?.getD 0) 1 10 (exp - (right.length : Int))
  return ⟨neg, pack p q⟩

def timesInt (f : F) (i : Int) : F :=
  let sign := f.neg != (i < 0)
  if f.mag > infMag || (i == 0 && f.mag == infMag) then ⟨false,infMag+1⟩
  else if f.mag == infMag then ⟨sign,infMag⟩
  else
    let (n,d) := fraction f.mag
    ⟨sign, pack (i.natAbs*n) d⟩

def timesFraction (f : F) (i : Int) (den : Nat) : F :=
  let m := pack i.natAbs den
  if f.mag > infMag || (m == 0 && f.mag == infMag) then ⟨false,infMag+1⟩
  else if f.mag == infMag then ⟨f.neg != (i < 0),infMag⟩
  else
    let (a,b) := fraction f.mag
    let (c,d) := fraction m
    ⟨f.neg != (i < 0), pack (a*c) (b*d)⟩

def subF (f g : F) : F :=
  if f.mag > infMag || g.mag > infMag || (f.mag == infMag && g.mag == infMag && f.neg == g.neg) then ⟨false,infMag+1⟩
  else if f.mag == infMag then f
  else if g.mag == infMag then ⟨!g.neg,g.mag⟩
  else
    let (a,b) := fraction f.mag
    let (c,d) := fraction g.mag
    let v := (if f.neg then -(a:Int) else a) * (d: Int) - (if g.neg then -(c:Int) else c) * (b:Int)
    ⟨v < 0 || (v == 0 && f.neg && !g.neg), pack v.natAbs (b*d)⟩

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def dec (n : Nat) (e : Int) : String :=
  let digits := (toString n).toList
  let index := (digits.length : Int) + e
  let v := if e ≥ 0 then toString n ++ zeros e.toNat
    else if index ≤ 0 then "0." ++ zeros index.natAbs ++ toString n
    else String.ofList (digits.take index.toNat) ++ "." ++ String.ofList (digits.drop index.toNat)
  if e < 0 then ((v.dropEndWhile (· == '0')).dropEndWhile (· == '.')).toString else v

private def short (m : Nat) : String := Id.run do
  if m == 0 then return "0"
  let (a,b) := fraction m
  if a%b == 0 && a/b < 10000000 then return toString (a/b)
  let g := ((toString a).length : Int) - ((toString b).length : Int)
  let (n,d) := mulPow b 1 10 g
  let exp := if a*d < n then g-1 else g
  for i in [:9] do
    let e := exp-(i:Int)
    let (p,q) := mulPow a b 10 (-e)
    let k := p/q
    let choices := if 2*(p%q) >= q then [k+1,k] else [k,k+1]
    for x in choices do
      let (n,d) := mulPow x 1 10 e
      if pack n d == m then return dec x e
  return toString (a/b)

def showF (f : F) : String :=
  if f.mag > infMag then "NaN"
  else (if f.neg then "-" else "") ++ (if f.mag == infMag then "inf" else short f.mag)

def showScaled (f : F) (i : Int) : String :=
  if f.mag == 127*2^23 && !f.neg then toString i else showF (timesInt f i)

def showSpan (f : F) (start size : Int) : String :=
  if f.mag == 127*2^23 && !f.neg then toString size
  else showF (subF (timesInt f (start+size)) (timesInt f start))

end Bob.Number
