import Std
namespace Xq.XNum

def natFloat (n : Nat) : Float := OfScientific.ofScientific n false 0
def nan : Float := 0 / 0

def exponent? (s : String) : Option Int := do
  let neg := s.startsWith "-"
  let digits := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let n ← digits.toNat?
  return if neg then -(Int.ofNat n) else Int.ofNat n

def magnitude? (s : String) : Option Float := do
  if s.toLower == "inf" || s.toLower == "infinity" then return 1/0
  let (coeff,exp) ← match (s.replace "E" "e").splitOn "e" with
    | [v] => some (v, (0 : Int))
    | [v,e] => (exponent? e).map fun k => (v,k)
    | _ => none
  let (w, f) ← match coeff.splitOn "." with
    | [i] => some (i, "")
    | [i, j] => some (i, j)
    | _ => none
  let m ← (w ++ f).toNat?
  if m == 0 then return 0
  let pow := exp - Int.ofNat f.length
  let order := pow + Int.ofNat ((toString m).length-1)
  if order > 308 then return 1/0
  if order < -324 then return 0
  return OfScientific.ofScientific m (pow < 0) pow.natAbs

def readNum (s : String) : Float :=
  let neg := s.startsWith "-"
  let body := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let x := (magnitude? body).getD nan
  if neg then -x else x

def zeros (n : Nat) := String.ofList (List.replicate n '0')

def fixed (q : Nat) (p : Int) : String :=
  let s := toString q
  if p ≥ 0 then s ++ zeros p.toNat else
  let k := (-p).toNat
  let frac := if s.length > k then (s.takeEnd k).toString else zeros (k - s.length) ++ s
  let frac := (frac.toList.reverse.dropWhile (· == '0')).reverse
  let whole := if s.length > k then (s.dropEnd k).toString else "0"
  if frac.isEmpty then whole else whole ++ "." ++ String.ofList frac

-- Count in units of the smallest binary64 subnormal. Halfway bounds computed
-- with integers let us print a shortest decimal without fixed-precision loss.
def ticks (bits : Nat) : Nat :=
  let e := bits / 2^52
  let m := bits % 2^52
  if e == 0 then m else (2^52 + m) <<< (e-1)

def decimal (x : Float) : String := Id.run do
  let bits := x.toBits.toNat
  let u := ticks bits
  let d := 2^1074
  let lo := u + ticks (bits-1)
  let hi := u + ticks (bits+1)
  let tie := bits % 2 == 0
  let est : Int := Int.ofNat (toString u).length - Int.ofNat (toString d).length
  let k := if u * 10^(-est).toNat < d * 10^est.toNat then est-1 else est
  for i in List.range 17 do
    let p := k - Int.ofNat i
    let b := 10^(-p).toNat
    let n := u*b
    let den := d*10^p.toNat
    let floorN := n/den
    let rem2 := (n%den)*2
    let q := if rem2 > den || (rem2 == den && floorN%2 == 1) then floorN+1 else floorN
    for coeff in [q, q+1, q-1] do
      let v := 2*coeff*den
      if (lo*b < v || (tie && lo*b == v)) && (v < hi*b || (tie && hi*b == v)) then
        return fixed coeff p
  return toString x

def exponentForm (s : String) : String := Id.run do
  let whole := (s.splitOn ".").headD ""
  let digits := (s.toList.filter (· != '.')).dropWhile (· == '0')
  let lead := (s.toList.filter (· != '.')).length - digits.length
  let exp := (whole.length : Int) - lead - 1
  if exp >= -4 && exp < 6 then return s
  let significant := (digits.reverse.dropWhile (· == '0')).reverse
  let h :: tail := significant | return s
  let mantissa := if tail.isEmpty then String.singleton h else String.ofList (h :: '.' :: tail)
  let exponent := toString exp.natAbs
  return mantissa ++ (if exp < 0 then "e-" else "e+") ++ (if exponent.length < 2 then "0" else "") ++ exponent

def showNum (v : Float) : String :=
  if v.isNaN then "NaN" else if v.isInf then (if v < 0 then "-Inf" else "+Inf") else
  if v == 0 then (if v.toBits.toNat ≥ 2^63 then "-0" else "0") else
  let x := v.abs
  let s := if x <= 9007199254740992 && x == x.floor then toString x.toUInt64.toNat else decimal x
  let s := exponentForm s
  if v < 0 then "-" ++ s else s

-- CLI float formatting uses zero fractional digits, ties to even. round()
-- instead returns a separate integer type, with halfway cases away from zero.
def roundedMag (v : Float) (tiesEven : Bool) : Nat := Id.run do
  let x := v.abs
  if x.isNaN || x.isInf then return 0
  if x < 9007199254740992 then
    let whole := x.floor
    let q := whole.toUInt64.toNat
    let f := x - whole
    return if f > 0.5 || (f == 0.5 && (!tiesEven || q%2 == 1)) then q+1 else q
  return ticks x.toBits.toNat / 2^1074

def roundInt (v : Float) : Int :=
  if v.isNaN || v.abs ≥ 9223372036854775808 then -9223372036854775808 else
  let z := Int.ofNat (roundedMag v false)
  if v < 0 then -z else z

def cliNum (v : Float) : String :=
  if v.isNaN || v.isInf then showNum v else
  let s := toString (roundedMag v true)
  if v.toBits.toNat >= 2^63 then "-" ++ s else s

def trunc (v : Float) : Float := if v < 0 then v.ceil else v.floor

def remainder (x y : Float) : Float :=
  if y.isInf && !x.isInf then x else x - trunc (x/y)*y

def rnd (v : Float) : Float :=
  let lo := v.floor
  if v - lo >= 0.5 then lo + 1 else lo

end Xq.XNum
