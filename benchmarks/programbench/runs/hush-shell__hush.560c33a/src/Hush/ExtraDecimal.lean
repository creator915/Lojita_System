import LojitaCtx.Posix.Types
namespace Hush.ExtraDecimal

-- All scaling and tie decisions are integer operations. In particular printing a
-- small float must not go through the runtime's fixed-six-decimal debug display.
private def scale (radix : Nat) (p : Int) : Nat × Nat :=
  (radix ^ p.toNat, radix ^ (-p).toNat)

private def roundEven (num den : Nat) : Nat :=
  let q := num / den
  let r := 2 * (num % den)
  if r > den || (r == den && q % 2 == 1) then q+1 else q

private def floorLog (base a b : Nat) (guess : Int) : Int :=
  let (p,q) := scale base guess
  if a*q < b*p then guess-1 else guess

private def signedBits (negative : Bool) (mag : Nat) : Float :=
  Float.ofBits ((if negative then 2^63 + mag else mag).toUInt64)

-- significand * 10^exponent, rounded once to binary64
def ofDecimal (negative : Bool) (significand : Nat) (exponent : Int) : Option Float := do
  if significand == 0 then return signedBits negative 0
  let order : Int := ((toString significand).length : Int) - 1 + exponent
  if order > 308 then none else
  if order < -324 then return signedBits negative 0 else
  let (mul,den) := scale 10 exponent
  let num := significand * mul
  let e := floorLog 2 num den ((num.log2 : Int) - den.log2)
  if e > 1023 then none else
  let unitExp := max e (-1022) - 52
  let (u,v) := scale 2 unitExp
  let mant := roundEven (num*v) (den*u)
  let bits := (unitExp + 1074).toNat * 2^52 + mant
  if bits ≥ 2047 * 2^52 then none else
  return signedBits negative bits

private def inInterval (lo hi den : Nat) (even : Bool) (num : Nat) : Bool :=
  (lo < num*den && num*den < hi) || (even && (lo == num*den || num*den == hi))

private def shortest (mid lo hi den : Nat) (even : Bool) (k : Int) (budget : Nat) : Nat × Int :=
  let (ten,inv) := scale 10 k
  let m := mid * inv
  let d := den * ten
  let q := roundEven m d
  let alt := if q == m/d then q+1 else m/d
  let accepts := inInterval (lo*inv) (hi*inv) d even
  if accepts q then (q,k)
  else if accepts alt then (alt,k)
  else match budget with
  | 0 => (q,k)
  | n+1 => shortest mid lo hi den even (k-1) n

private def decimalText (q : Nat) (k : Int) : String :=
  let raw := toString q
  let digits := (raw.dropEndWhile (· == '0')).toString.toList
  let places : Int := raw.length + k
  let k := places - digits.length
  if 0 < places && places ≤ 16 then
    if k ≥ 0 then String.ofList (digits ++ List.replicate k.toNat '0') ++ ".0"
    else String.ofList (digits.take places.toNat ++ ['.'] ++ digits.drop places.toNat)
  else if -5 < places && places ≤ 0 then
    String.ofList (['0','.'] ++ List.replicate (-places).toNat '0' ++ digits)
  else
    let mant := if digits.length ≤ 1 then String.ofList digits
      else String.ofList (digits.take 1 ++ ['.'] ++ digits.drop 1)
    mant ++ "e" ++ toString (places-1)

def toJsonNumber (f : Float) : String :=
  let bits := f.toBits.toNat
  let e := bits / 2^52 % 2048
  let frac := bits % 2^52
  let sign := if bits ≥ 2^63 then "-" else ""
  if e == 2047 then "null"
  else if e == 0 && frac == 0 then sign ++ "0.0"
  else
    let sig := if e == 0 then frac else frac + 2^52
    let (mul,v) := scale 2 ((max 1 e : Nat) - (1075 : Int))
    let mid := 4 * sig * mul
    let den := 4 * v
    let lo := mid - (if e > 1 && frac == 0 then mul else 2*mul)
    let hi := mid + 2*mul
    let k := floorLog 10 mid den (((toString mid).length : Int) - (toString den).length)
    let (q,exp) := shortest mid lo hi den (sig % 2 == 0) k 16
    sign ++ decimalText q exp

end Hush.ExtraDecimal

