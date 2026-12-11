import Xsv.Types
import LojitaCtx.Posix.Types
namespace Xsv.StatsFloat

open Xsv.Types

-- Work on the magnitude until the final packing step, so underflow preserves -0.
private def hiddenBit : Nat := 2 ^ 52
private def infBits : Nat := 2047 * hiddenBit
private def pack (neg : Bool) (magnitude : Nat) : Float :=
  Float.ofBits (UInt64.ofNat ((if neg then 2 ^ 63 else 0) + magnitude))

private def scale (base : Nat) (n d : Nat) : Int → Nat × Nat
  | .ofNat e   => (n * base ^ e, d)
  | .negSucc e => (n, d * base ^ (e + 1))

private def floorLog2 (n d : Nat) : Int :=
  let k := Int.ofNat n.log2 - Int.ofNat d.log2
  let (x,y) := scale 2 n d (-k)
  if x < y then k - 1 else k

private def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

private def ratioBits (n d : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let e := floorLog2 n d
  if e > 1023 then return infBits
  let (x,y) := scale 2 n d (52 - max (-1022) e)
  return (e + 1022).toNat * hiddenBit + roundEven x y

private def sign (s : Field) : Bool × Field :=
  match s with
  | 45 :: t => (true, t)
  | 43 :: t => (false, t)
  | t => (false, t)

private def digit (c : UInt8) := c >= 48 && c <= 57
private def digitVal (c : UInt8) : Nat := c.toNat - 48

private def readBounded (ds : Field) (cap : Nat) : Nat :=
  ds.foldl (fun n c => min cap (10 * n + digitVal c)) 0

def integer? (s : Field) : Option Int := do
  let (neg, ds) := sign s
  guard (!ds.isEmpty && ds.all digit)
  let lim := if neg then 9223372036854775808 else 9223372036854775807
  let x := readBounded ds (lim + 1)
  guard (x <= lim)
  return if neg then -(Int.ofNat x) else Int.ofNat x

private def exponent? (s : Field) (cap : Nat) : Option Int := do
  if s.isEmpty then return 0
  let c :: t := s | none
  guard (c == 69 || c == 101)
  let (neg, ds) := sign t
  guard (!ds.isEmpty && ds.all digit)
  let n := Int.ofNat (readBounded ds cap)
  return if neg then -n else n

-- Binary64 rounding boundaries terminate in decimal with fewer than 1100
-- significant digits. Beyond that prefix only the zero/nonzero tail matters.
private def decimal? (neg : Bool) (s : Field) : Option Float := do
  let whole := s.takeWhile digit
  let rest := s.dropWhile digit
  let (frac, expPart) := match rest with
    | 46 :: t => (t.takeWhile digit, t.dropWhile digit)
    | _ => ([], rest)
  guard (!whole.isEmpty || !frac.isEmpty)
  let exp ← exponent? expPart (whole.length + frac.length + 2048)
  let ds := (whole ++ frac).dropWhile (· == 48)
  if ds.isEmpty then return pack neg 0
  let order := Int.ofNat ds.length - 1 + exp - Int.ofNat frac.length
  if order > 308 then return pack neg infBits
  if order < -324 then return pack neg 0
  let kept := ds.take 1100
  let sticky := (ds.drop 1100).any (· != 48)
  let c := kept.foldl (fun n ch => 10 * n + digitVal ch) 0
  let (m,e) := if sticky then
      (c * 10 + 1, order - Int.ofNat kept.length)
    else (c, order + 1 - Int.ofNat kept.length)
  let (n,d) := scale 10 m 1 e
  return pack neg (ratioBits n d)

def floating? (s : Field) : Option Float :=
  let (neg, ds) := sign s
  match ds.head? with
  | some c =>
    if digit c || c == 46 then decimal? neg ds
    else if ds.length > 8 then none
    else match (txt ds).toLower with
      | "inf" | "infinity" => some (pack neg infBits)
      | "nan" => some (pack neg (infBits + 2 ^ 51))
      | _ => none
  | none => none

def ofInt (x : Int) : Float :=
  if x.natAbs < 2 ^ 64 then
    let f := (UInt64.ofNat x.natAbs).toFloat
    if x < 0 then -f else f
  else pack (x < 0) (ratioBits x.natAbs 1)

-- Find the coarsest decimal grid that intersects the rounding interval.
-- At an exact midpoint the even binary significand owns the endpoint.
private def grid (closed : Bool) (d : Nat) :
    Nat → Nat → Nat → Nat → Int → Nat × Int
  | 0, _, m, _, e => (roundEven m d, e)
  | fuel + 1, lo, m, hi, e =>
    let q := m / d
    let x := q * d
    let y := x + d
    let lower := x > lo || (closed && x == lo)
    let upper := y < hi || (closed && y == hi)
    if lower && (!upper || m - x < y - m) then (q,e)
    else if upper then (q+1,e)
    else grid closed d fuel (10*lo) (10*m) (10*hi) (e-1)

private def zeros (n : Nat) := String.ofList (List.replicate n '0')

private def fixed (c : Nat) (e : Int) : String :=
  let ds := toString c
  match e with
  | .ofNat k => ds ++ zeros k
  | .negSucc k =>
    let places := k + 1
    let len := ds.length
    if places >= len then "0." ++ zeros (places - len) ++ ds
    else
      String.ofList (ds.toList.take (len - places)) ++ "." ++
        String.ofList (ds.toList.drop (len - places))

def display (f : Float) : String := Id.run do
  let bits := f.toBits.toNat
  let mag := bits % (2 ^ 63)
  let sgn := if bits == mag then "" else "-"
  if mag > infBits then return "NaN"
  if mag == infBits then return sgn ++ "inf"
  if mag == 0 then return sgn ++ "0"
  let eb := mag / hiddenBit
  let frac := mag % hiddenBit
  let m := (if eb == 0 then 0 else hiddenBit) + frac
  let be := Int.ofNat (max 1 eb) - 1077
  let (mul, den) := scale 2 1 1 be
  let mid := 4 * m * mul
  let lo := (4 * m - (if eb > 1 && frac == 0 then 1 else 2)) * mul
  let hi := (4 * m + 2) * mul
  -- log10(2) ≈ 78913 / 2^18; start above the largest possible grid.
  let order := (floorLog2 mid den * 78913) / 262144 + 2
  let (mul10, den10) := scale 10 1 den (-order)
  let (c,e) := grid (m % 2 == 0) den10 21 (lo*mul10) (mid*mul10) (hi*mul10) order
  return sgn ++ fixed c e

end Xsv.StatsFloat
