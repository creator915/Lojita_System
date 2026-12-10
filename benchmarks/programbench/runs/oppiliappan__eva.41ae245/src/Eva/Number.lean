import Eva.Types
namespace Eva.Number

open Eva.Types

-- Quotient nearest to n/d, using the even quotient for an exact halfway case.
private def nearestEven (n d : Nat) : Nat :=
  let q := n / d
  let r2 := 2 * (n % d)
  if r2 > d || (r2 == d && q % 2 == 1) then q + 1 else q

-- Express n/d in units of the smallest subnormal. The truncated quotient
-- locates its binade; only the division that produces the significand rounds.
private def magnitudeBits (n d : Nat) : Nat :=
  if n == 0 then 0 else
    let a := n <<< 1074
    let k := (a / d).log2 - 52
    if k >= 2046 then 0x7ff0000000000000 else
      -- A carry out of the significand increments the exponent automatically;
      -- this covers both the subnormal boundary and rounding to infinity.
      (k <<< 52) + nearestEven a (d <<< k)

private def floatOfMagnitude (negative : Bool) (n d : Nat) : Float :=
  let sign := if negative then 0x8000000000000000 else 0
  Float.ofBits (UInt64.ofNat (sign + magnitudeBits n d))

private def scanDecimal : List Char → Nat → Nat → Bool → Bool → Option (Nat × Nat)
  | [], n, places, _, seen =>
    if seen then some (n, places) else none
  | c :: cs, n, places, dot, seen =>
    if c == '.' && !dot then scanDecimal cs n places true seen
    else if '0' <= c && c <= '9' then
      scanDecimal cs (n * 10 + (c.toNat - 48)) (if dot then places + 1 else places) dot true
    else none

/-- Parse a signed or unsigned decimal-point literal, without discarding a minus on zero. -/
def readNumber (s : String) : Option Float := do
  let (negative, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | rest => (false, rest)
  let (n, places) ← scanDecimal cs 0 0 false false
  return floatOfMagnitude negative n (10 ^ places)

-- Split a finite binary64 into its integral and fractional parts *after*
-- rounding exactly at the requested decimal scale.
private def fixedParts (field mant scale : Nat) : Nat × Nat :=
  let expo := max field 1
  let sig := if field == 0 then mant else (1 <<< 52) + mant
  let num := (sig * scale) <<< (expo - 1075)
  let scaled := nearestEven num (1 <<< (1075 - expo))
  (scaled / scale, scaled % scale)

private def groupRev : List Char → Nat → List Char → List Char
  | [], _, acc => acc
  | c :: cs, count, acc =>
    if count == 3 then groupRev cs 1 (c :: ',' :: acc)
    else groupRev cs (count+1) (c :: acc)

private def grouped (cs : List Char) : String :=
  String.ofList (groupRev cs.reverse 0 [])

private def digit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 65 + (n - 10))

private def wholeDigits (b : Nat) : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | k+1, n, acc =>
    let ds := digit (n % b) :: acc
    if n < b then ds else wholeDigits b k (n / b) ds

-- Each multiply here is a binary64 operation, not an exact-rational multiply.
-- E.g. in base 36 binary64 (1/3) * 36 is exactly 12 after rounding.
private def fractDigits (base : Float) : Nat → Float → List Char → List Char
  | 0, _, acc => acc.reverse
  | k+1, f, acc =>
    let p := f * base
    let i := p.toUInt64
    let ds := digit i.toNat :: acc
    let r := p - i.toFloat
    if r == 0 then ds.reverse else fractDigits base k r ds

private def decimalText (neg : Bool) (whole frac places : Nat) : String :=
  let head := (if neg then "-" else "") ++ grouped (toString whole).toList
  if places == 0 then head else
    let ds := (toString frac).toList
    head ++ "." ++ String.ofList (List.replicate (places - ds.length) '0' ++ ds)

private def otherText (neg : Bool) (whole places radix : Nat) (rounded : Float) : String :=
  let b := if 1 <= radix && radix <= 36 then radix else 10
  let ds := if b == 1 then ['0'] else wholeDigits b (whole.log2 + 1) whole []
  let signedDs := if neg then '-' :: ds else ds
  let head := if neg && signedDs.length >= 10 then "-" ++ grouped ds
              else grouped (List.replicate (10 - signedDs.length) ' ' ++ signedDs)
  let tail := if rounded == rounded.floor || places == 0 then "0" else
    let f := rounded - rounded.floor
    String.ofList (fractDigits (UInt64.ofNat b).toFloat places f [])
  head ++ "." ++ tail

/-- Render in fixed notation. Nondecimal radices use the fixed-decimal value
    as their input and group the left-padded, signed integer field. -/
def present (cfg : Settings) (x : Float) : Reply :=
  let bits := x.toBits.toNat
  let neg := bits >= 0x8000000000000000
  let field := (bits >>> 52) % 2048
  let mant := bits % (1 <<< 52)
  if field == 2047 then
    some (x, if mant != 0 then "NaN" else if neg then "-inf" else "inf")
  else
    let scale := 10 ^ cfg.fix
    let (whole, frac) := fixedParts field mant scale
    if cfg.radix == 1 && whole != 0 then none else
      let rounded := floatOfMagnitude neg (whole * scale + frac) scale
      some (rounded, if cfg.radix == 10 then decimalText neg whole frac cfg.fix
                     else otherText neg whole cfg.fix cfg.radix rounded.abs)

end Eva.Number
