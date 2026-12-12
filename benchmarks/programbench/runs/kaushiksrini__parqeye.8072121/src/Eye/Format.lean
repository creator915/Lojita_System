import LojitaCtx.Posix.Types
namespace Eye.Format

/- Physical numbers are little endian. DECIMAL on a byte array is instead
   a two's-complement big-endian integer, including on FIXED_LEN_BYTE_ARRAY. -/
private def little (a : ByteArray) (start width : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [:width] do
    n := n * 256 + (a[start + width - 1 - i]?.getD 0).toNat
  return n

private def signed (n bits : Nat) : Int :=
  let modulus := 2 ^ bits
  let u := n % modulus
  if 2 * u < modulus then Int.ofNat u else Int.ofNat u - Int.ofNat modulus

private def bigSigned (a : ByteArray) : Int := Id.run do
  let mut n : Int := if (a[0]?.getD 0) >= 128 then -1 else 0
  for b in a.data do
    n := n * 256 + Int.ofNat b.toNat
  return n

private def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

private def decimal (v : Int) (scale : Nat) : String :=
  if scale == 0 then toString v
  else if scale > 76 then "null"
  else
    let base := 10 ^ scale
    (if v < 0 then "-" else "") ++ toString (v.natAbs / base) ++ "." ++ pad scale (v.natAbs % base)

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def blob (a : ByteArray) : String := Id.run do
  let mut s := "b\""
  for i in [:min 60 a.size] do
    let b := (a[i]?.getD 0).toNat
    if b >= 33 && b <= 126 then
      s := s.push (Char.ofNat b)
    else
      s := ((s ++ "\\x").push (hexDigit (b / 16))).push (hexDigit (b % 16))
  return if a.size > 60 then s ++ "\"…" else s ++ "\""

private def bytesValue (conv scale : Nat) (a : ByteArray) : String :=
  match conv with
  | 0 | 4 =>
    match String.fromUTF8? a with
    | some s => "\"" ++ s ++ "\""
    | none => blob a
  | 5 => decimal (bigSigned a) scale
  | _ => blob a

-- Gregorian cycles beginning on March 1 put the leap day last. Euclidean
-- division keeps the day of the era nonnegative even before year zero.
private def date (days : Int) : String :=
  let z := days + 719468
  let d := (z % 146097).toNat
  let y := (d - d / 1460 + d / 36524 - d / 146096) / 365
  let doy := d - (365*y + y/4 - y/100)
  let m := (5*doy + 2) / 153
  let month := if m < 10 then m + 3 else m - 9
  let day := doy - (153*m + 2) / 5 + 1
  let year := (z / 146097) * 400 + Int.ofNat y + (if m < 10 then 0 else 1)
  let sign := if year < 0 then "-" else if year > 9999 then "+" else ""
  sign ++ pad 4 year.natAbs ++ "-" ++ pad 2 month ++ "-" ++ pad 2 day

private def clock (ns : Nat) : String :=
  let sec := ns / 1000000000
  let part := ns % 1000000000
  let frac :=
    if part == 0 then ""
    else if part % 1000000 == 0 then "." ++ pad 3 (part / 1000000)
    else if part % 1000 == 0 then "." ++ pad 6 (part / 1000)
    else "." ++ pad 9 part
  pad 2 (sec / 3600) ++ ":" ++ pad 2 (sec / 60 % 60) ++ ":" ++ pad 2 (sec % 60) ++ frac

private def nanosPerDay : Int := 86400000000000

private def timestamp (ns : Int) : String :=
  date (ns / nanosPerDay) ++ " " ++ clock (ns % nanosPerDay).toNat

private def int96 (a : ByteArray) : String :=
  let julian := Int.ofNat (little a 8 4)
  timestamp ((julian - 2440588) * nanosPerDay + Int.ofNat (little a 0 8))

-- 100 and 101 allow a schema reader to pass through nanosecond logical
-- TIMESTAMP and TIME, which have no corresponding legacy ConvertedType.
private def intValue (u bits conv scale : Nat) : String :=
  let v := signed u bits
  match conv with
  | 5 => decimal v scale
  | 6 => date v
  | 7 => clock (v.toNat * 1000000)
  | 8 => clock (v.toNat * 1000)
  | 9 => timestamp (v * 1000000)
  | 10 => timestamp (v * 1000)
  | 11 => toString (u % 256)
  | 12 => toString (u % 65536)
  | 13 | 14 => toString u
  | 15 => toString (signed u 8)
  | 16 => toString (signed u 16)
  | 100 => timestamp v
  | 101 => clock v.toNat
  | _ => toString v

-- Use exact dyadic ratios. In particular, rounding a Float32 is performed
-- on its widened value, not on the shortest Float32 decimal approximation.
private def nearest (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

private def trimZeros (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)

private def fixed (digits scaled : Nat) : String :=
  let unit := 10 ^ digits
  let frac := trimZeros (pad digits (scaled % unit))
  toString (scaled / unit) ++ "." ++ (if frac.isEmpty then "0" else frac)

private def compactExponent (n : Nat) : String :=
  let digits := (toString n).toList
  let tail := trimZeros (String.ofList digits.tail)
  String.singleton (digits.headD '0') ++ (if tail.isEmpty then "" else "." ++ tail) ++
    "e" ++ toString (digits.length - 1)

-- Round to five significant digits, with exactly four after the point.
private def scientific (n d : Nat) : String :=
  let (mant, power) :=
    if n >= d then
      let k := (toString (n / d)).length - 1
      (nearest (n * 10000) (d * 10 ^ k), Int.ofNat k)
    else
      let k := (toString ((d - 1) / n)).length
      (nearest (n * 10 ^ (k + 4)) d, -(Int.ofNat k))
  if mant == 100000 then "1.0000e" ++ toString (power + 1)
  else toString (mant / 10000) ++ "." ++ pad 4 (mant % 10000) ++ "e" ++ toString power

-- Decide if the shortest *plain* decimal fits the nine-character budget.
-- Only the nearest decimal on the finest allowed grid needs testing.
-- Compare to the binary64 rounding interval, in units of a quarter ulp.
-- Just below a normal power of two the spacing may be half as large.
private def shortFixed (n d step places : Nat) (halfBelow even : Bool) : Option String :=
  if places == 0 then none
  else
    let scale := 10 ^ places
    let target := n * scale
    let candidate := nearest target d
    let t := candidate * d
    let delta := 4 * (max t target - min t target)
    let bound := step * scale * (if halfBelow && t < target then 1 else 2)
    if delta < bound || (delta == bound && even) then some (fixed places candidate)
    else none

private def finiteFloat (n d step : Nat) (halfBelow even neg : Bool) : String :=
  let whole := n / d
  let budget := if neg then 8 else 9
  if n % d == 0 then
    if whole < 999999 then toString whole ++ ".0"
    else if whole < 10 ^ budget then compactExponent whole
    else scientific n d
  else
    let places := budget - (toString whole).length - 1
    match shortFixed n d step places halfBelow even with
    | some s => s
    | none =>
      if n * 1000000 < d || n > 999999 * d then scientific n d
      else fixed 6 (nearest (n * 1000000) d)

private def ieee (bits : Nat) (single : Bool) : String :=
  let hidden := if single then 2 ^ 23 else 2 ^ 52
  let expCount := if single then 256 else 2048
  let field := bits / hidden
  let neg := field >= expCount
  let sign := if neg then "-" else ""
  let exponent := field % expCount
  let frac := bits % hidden
  if exponent + 1 == expCount then
    if frac == 0 then sign ++ "inf" else "NaN"
  else
    let widen := if single then 2 ^ 29 else 1
    let m := (if exponent == 0 then frac else hidden + frac) * widen
    let e := max exponent 1
    let offset := (if single then 127 else 1023) + 52
    let step := 2 ^ (e - offset)
    let denominator := 2 ^ (offset - e)
    sign ++ finiteFloat (m * step) denominator step
      (frac == 0 && exponent > 1) (m % 2 == 0) neg

/-- Display an unprefixed Parquet scalar using its physical and converted
    type IDs. Use converted type 99 when no annotation is present. -/
def format (typ conv scale : Nat) (raw : ByteArray) : String :=
  match typ with
  | 0 => if raw[0]?.getD 0 == 0 then "false" else "true"
  | 1 => intValue (little raw 0 4) 32 conv scale
  | 2 => intValue (little raw 0 8) 64 conv scale
  | 3 => int96 raw
  | 4 => ieee (little raw 0 4) true
  | 5 => ieee (little raw 0 8) false
  | 6 | 7 => bytesValue conv scale raw
  | _ => "null"

end Eye.Format
