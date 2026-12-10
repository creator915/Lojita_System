import Std
namespace Minimap.Numbers

private def takeSign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | rest => (false, rest)

-- The pattern contains only lowercase ASCII. Don't fold Unicode lookalikes.
private def spells : List Char → List Char → Bool
  | [], [] => true
  | c :: cs, p :: ps => (c == p || c == p.toUpper) && spells cs ps
  | _, _ => false

private def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

-- In decimal orders up to 308 this retains at least 1075 fractional places
-- whenever digits are discarded. Every binary64 rounding midpoint (including
-- the first subnormal tie) is a multiple of 2^(-1075), hence of 10^(-1075).
-- No midpoint can lie strictly inside one discarded-tail interval.
private def keepDigits : Nat := 1400

private structure Mantissa where
  anyDigit : Bool := false
  coeff : Nat := 0  -- first keepDigits significant digits, ignoring leading zeros
  sigDigits : Nat := 0  -- includes all discarded digits
  fracDigits : Nat := 0  -- includes all zeros after the point
  sticky : Bool := false  -- at least one discarded digit was nonzero

private def addDigit (a : Mantissa) (fraction : Bool) (d : Nat) : Mantissa :=
  let a := { a with anyDigit := true, fracDigits := if fraction then a.fracDigits + 1 else a.fracDigits }
  if a.sigDigits == 0 && d == 0 then a
  else if a.sigDigits < keepDigits then
    { a with sigDigits := a.sigDigits + 1, coeff := a.coeff * 10 + d }
  else
    { a with sigDigits := a.sigDigits + 1, sticky := a.sticky || d != 0 }

private def scanDigits (fraction : Bool) (a : Mantissa) : List Char → Mantissa × List Char
  | [] => (a, [])
  | c :: cs =>
    match digit? c with
    | none => (a, c :: cs)
    | some d => scanDigits fraction (addDigit a fraction d) cs

private def expDigits (cap acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match digit? c with
    | none => none
    | some d => expDigits cap (min cap (acc * 10 + d)) cs

private def readExp (cap : Nat) (cs : List Char) : Option Int := do
  let (neg, c :: rest) := takeSign cs | none
  let first ← digit? c
  let n ← expDigits cap first rest
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def infBits : Nat := 0x7ff0000000000000

-- The truncated decimal is exactly n/d. A positive discarded tail can
-- change the nearest binary64 value only at an exact midpoint.
private def rationalBits (n d : Nat) (sticky : Bool) : Nat :=
  let guess := Int.ofNat n.log2 - Int.ofNat d.log2
  let e := if (n <<< (-guess).toNat) < (d <<< guess.toNat) then guess - 1 else guess
  if e > 1023 then infBits else
  let binade := max e (-1022)
  let shift := 52 - binade
  let num := n <<< shift.toNat
  let den := d <<< (-shift).toNat
  let q := num / den
  let twiceRem := 2 * (num % den)
  let up := twiceRem > den || (twiceRem == den && (sticky || q % 2 == 1))
  let significand := if up then q + 1 else q
  -- Adding the *whole* rounded significand packs the implicit bit into the
  -- biased exponent, including carries to the next binade or to infinity.
  -- The base is zero throughout the subnormal range.
  ((binade + 1022).toNat <<< 52) + significand

private def magnitudeBits (a : Mantissa) (exp : Int) : Nat :=
  if a.coeff == 0 then 0 else
  let order := Int.ofNat a.sigDigits - 1 + exp - Int.ofNat a.fracDigits
  if order > 308 then infBits else
  if order < -324 then 0 else
  let power := order + 1 - Int.ofNat (min a.sigDigits keepDigits)
  rationalBits (a.coeff * 10 ^ power.toNat) (10 ^ (-power).toNat) a.sticky

private def parseMagnitude (cs : List Char) : Option Nat := do
  if spells cs "inf".toList || spells cs "infinity".toList then return infBits
  if spells cs "nan".toList then return 0x7ff8000000000000
  let (a, rest) := scanDigits false {} cs
  let (a, rest) := match rest with
    | '.' :: afterPoint => scanDigits true a afterPoint
    | xs => (a, xs)
  if !a.anyDigit then none else
  -- At this cap even maximal cancellation by the mantissa cannot bring the
  -- result back into range. Still consume and validate *all* exponent digits.
  let cap := max a.sigDigits a.fracDigits + 400
  let exp ← match rest with
    | [] => some (0 : Int)
    | 'e' :: xs | 'E' :: xs => readExp cap xs
    | _ => none
  return magnitudeBits a exp

/-- Parse an entire CLI argument as binary64 without trimming or locale rules.
    Preserves signed zero (including underflow) and signed infinity; accepts
    signed NaNs without promising a particular NaN payload or sign bit. -/
def parseScale (s : String) : Option Float := do
  let (neg, cs) := takeSign s.toList
  let bits ← parseMagnitude cs
  return Float.ofBits (UInt64.ofNat (if neg then 0x8000000000000000 + bits else bits))

end Minimap.Numbers
