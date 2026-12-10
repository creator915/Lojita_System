import Std

namespace Repeat.Values

private def maxU64 : Nat := 18446744073709551615
private def billion : Nat := 1000000000

private def byteWidth (c : Char) : Nat :=
  if c.toNat < 128 then 1 else if c.toNat < 2048 then 2
  else if c.toNat < 65536 then 3 else 4

private def isSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 ||
    n == 8287 || n == 12288

private def digit (c : Char) : Nat := c.toNat - '0'.toNat

-- A unit has either a subsecond multiplier or a whole-second multiplier.
private def unitScale : String → Option (Bool × Nat)
  | "ns" | "nsec" | "nanos" => some (false, 1)
  | "us" | "usec" => some (false, 1000)
  | "ms" | "msec" | "millis" => some (false, 1000000)
  | "s" | "sec" | "secs" | "second" | "seconds" => some (true, 1)
  | "m" | "min" | "mins" | "minute" | "minutes" => some (true, 60)
  | "h" | "hr" | "hrs" | "hour" | "hours" => some (true, 3600)
  | "d" | "day" | "days" => some (true, 86400)
  | "w" | "week" | "weeks" => some (true, 604800)
  | "M" | "month" | "months" => some (true, 2630016)
  | "y" | "year" | "years" => some (true, 31557600)
  | _ => none

private def addUnit (total n start stop : Nat) (rev : List Char) : Except String Nat := do
  let some (whole, scale) := unitScale (String.ofList rev.reverse)
    | throw s!"unknown unit at {start}-{stop}"
  let quantity := scale * n
  if quantity > maxU64 then throw "number is too large"
  let next := total + (if whole then quantity * billion else quantity)
  if next / billion > maxU64 then throw "number is too large"
  return next

private inductive DurState where
  | first (origin : Nat) (started : Bool)
  | number (n : Nat)
  | word (n start : Nat) (rev : List Char)

-- Keep byte offsets for diagnostics, independently of the character cursor.
private def scanDuration : List Char → Nat → Nat → DurState → Except String Nat
  | [], pos, total, st =>
    match st with
    | .first _ true => .ok total
    | .first _ false => .error "value was empty"
    | .number _ => .error s!"unknown unit at {pos}-{pos}"
    | .word n start rev => addUnit total n start pos rev
  | c :: cs, pos, total, st => do
    let next := pos + byteWidth c
    match st with
    | .first origin _ =>
      if c.isDigit then scanDuration cs next total (.number (digit c))
      else if isSpace c then scanDuration cs next total st
      else throw s!"expected number at {origin}"
    | .number n =>
      if c.isDigit then
        let nn := n * 10 + digit c
        if nn > maxU64 then throw "number is too large"
        scanDuration cs next total (.number nn)
      else if isSpace c then scanDuration cs next total st
      else if c.isAlpha then scanDuration cs next total (.word n pos [c])
      else throw s!"invalid character at {pos}"
    | .word n start rev =>
      if c.isAlpha then scanDuration cs next total (.word n start (c :: rev))
      else if c.isDigit then
        let t ← addUnit total n start pos rev
        scanDuration cs next t (.number (digit c))
      else if isSpace c then
        let t ← addUnit total n start pos rev
        scanDuration cs next t (.first next true)
      else throw s!"invalid character at {pos}"

private def parseDuration (s : String) : Except String Nat :=
  scanDuration s.toList 0 0 (.first 0 false)

-- The conversion APIs are intended for validated values; invalid input gives zero.
def durationNs (s : String) : Nat := (parseDuration s).toOption.getD 0

private def tsFormat := "timestamp format is invalid"
private def tsDigit := "bad character where digit is expected"
private def tsRange := "numeric component is out of range"

private def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def leapsThrough (y : Nat) : Nat := y / 4 - y / 100 + y / 400

private def monthLength (y : Nat) : Nat → Nat
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

private def daysToMonth (y m : Nat) : Nat :=
  ([1,2,3,4,5,6,7,8,9,10,11] : List Nat).foldl
    (fun n k => if k < m then n + monthLength y k else n) 0

-- Digits past the nanosecond place still participate in syntax checking.
private def fraction : List UInt8 → Nat → Nat → Except String Nat
  | [], ns, _ => .ok ns
  | b :: bs, ns, place =>
    if b == 90 then if bs.isEmpty then .ok ns else .error tsFormat
    else if 48 ≤ b && b ≤ 57 then fraction bs (ns + (b.toNat - 48) * place) (place / 10)
    else .error tsDigit

private def parseStamp (s : String) : Except String Nat := do
  let bs := s.toUTF8
  if bs.size < 19 then throw tsFormat
  let b (i : Nat) := (bs[i]?.getD 0).toNat
  if b 4 != 45 || b 7 != 45 || (b 10 != 84 && b 10 != 32) || b 13 != 58 || b 16 != 58 then
    throw tsFormat
  let positions : List Nat := [0,1,2,3,5,6,8,9,11,12,14,15,17,18]
  if !positions.all (fun i => 48 ≤ b i && b i ≤ 57) then throw tsDigit
  let pair (i : Nat) := (b i - 48) * 10 + (b (i+1) - 48)
  let y := pair 0 * 100 + pair 2
  let m := pair 5
  let d := pair 8
  let h := pair 11
  let mi := pair 14
  let se := pair 17
  if y < 1970 || m == 0 || m > 12 || d == 0 || d > monthLength y m ||
      h ≥ 24 || mi ≥ 60 || se > 60 then throw tsRange
  let tailBytes := bs.data.toList.drop 19
  let ns ← match tailBytes with
    | [] => pure 0
    | b0 :: rest =>
      if b0 == 46 then fraction rest 0 100000000
      else if b0 == 90 && rest.isEmpty then pure 0
      else throw tsFormat
  let days := (y - 1970) * 365 + (leapsThrough (y-1) - leapsThrough 1969) +
    daysToMonth y m + (d-1)
  return (((days * 24 + h) * 60 + mi) * 60 + min se 59) * billion + ns

def utcNs (s : String) : Nat := (parseStamp s).toOption.getD 0

private def reason? {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error msg => some msg

-- Retain the decimal spelling: fractional trailing zeros set COUNT's precision,
-- and an exponent changes the value but does not contribute precision digits.
private inductive Literal where
  | nan
  | infinity (neg : Bool)
  | decimal (neg : Bool) (whole frac : List Char) (expNeg : Bool) (expo : List Char)

private def takeSign : List Char → Bool × List Char
  | '+' :: cs => (false, cs)
  | '-' :: cs => (true, cs)
  | cs => (false, cs)

private def parseLiteral (s : String) : Option Literal := do
  let (neg, cs) := takeSign s.toList
  let c :: _ := cs | none
  if c.isAlpha then
    match String.ofList (cs.map Char.toLower) with
    | "nan" => return .nan
    | "inf" | "infinity" => return .infinity neg
    | _ => none
  else
    let (whole, tailChars) := cs.span Char.isDigit
    let (frac, tailChars) := match tailChars with
      | '.' :: rest => rest.span Char.isDigit
      | other => ([], other)
    if whole.isEmpty && frac.isEmpty then none
    match tailChars with
    | [] => return .decimal neg whole frac false []
    | 'e' :: rest | 'E' :: rest =>
      let (expNeg, expo) := takeSign rest
      if expo.isEmpty || !expo.all Char.isDigit then none
      return .decimal neg whole frac expNeg expo
    | _ => none

private def validateFloat (s : String) : Option String :=
  if s.isEmpty then some "cannot parse float from empty string"
  else if (parseLiteral s).isSome then none
  else some "invalid float literal"

-- Return just the scalar diagnostic; the option parser supplies the flag context.
def validate (key val : String) : Option String :=
  match key with
  | "num" | "count-by" | "offset" => validateFloat val
  | "every" | "for-duration" => reason? (parseDuration val)
  | "until-time" => reason? (parseStamp val)
  | _ => none

-- Finite magnitudes are in units of the minimum binary64 subnormal, 2^(-1074).
-- This allows a single rounding rule for normal/subnormal conversion and addition
-- without depending on platform float parsing or formatting.
private inductive F64 where
  | nan
  | infinity (neg : Bool)
  | finite (neg : Bool) (units : Nat)
  deriving BEq

private def nearestEven (n d : Nat) : Nat :=
  let q := n / d
  let r := 2 * (n % d)
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

private def rounded (neg : Bool) (n d : Nat) : F64 :=
  let shift := (n / d).log2 - 52
  if shift > 2045 then .infinity neg
  else
    let mantissa := nearestEven n (d <<< shift)
    if shift == 2045 && mantissa ≥ (1 <<< 53) then .infinity neg
    else .finite neg (mantissa <<< shift)

private def scaledDecimal (neg : Bool) (coef : Nat) (scale : Int) : F64 :=
  if scale < 0 then rounded neg (coef <<< 1074) (10 ^ scale.natAbs)
  else rounded neg ((coef * 10 ^ scale.toNat) <<< 1074) 1

private def fromDecimal (neg : Bool) (whole frac : List Char)
    (expNeg : Bool) (expo : List Char) : F64 := Id.run do
  let digits := (whole ++ frac).dropWhile (· == '0')
  if digits.isEmpty then return .finite neg 0
  let len := digits.length
  let cap := len + frac.length + 400
  let e := expo.foldl (fun n c => min cap (n * 10 + digit c)) 0
  let order : Int := (if expNeg then -(Int.ofNat e) else Int.ofNat e) +
    Int.ofNat (len - 1) - Int.ofNat frac.length
  if order < -324 then return .finite neg 0
  if order > 308 then return .infinity neg
  -- Every binary64 rounding midpoint is a multiple of 10^(-1075).
  -- For order ≤ 308 a 1400-digit decimal prefix goes past that place;
  -- a sticky bit suffices to decide a tie at the prefix itself.
  let kept := digits.take 1400
  let coef := kept.foldl (fun n c => n * 10 + digit c) 0
  let scale := order - Int.ofNat (kept.length - 1)
  if (digits.drop 1400).any (· != '0') then
    return scaledDecimal neg (10 * coef + 1) (scale - 1)
  return scaledDecimal neg coef scale

private def value : Literal → F64
  | .nan => .nan
  | .infinity neg => .infinity neg
  | .decimal neg whole frac expNeg expo => fromDecimal neg whole frac expNeg expo

private def places : Literal → Nat
  | .decimal _ _ frac _ _ => frac.length
  | _ => 0

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def formatFinite (mag prec : Nat) : String := Id.run do
  let p := min prec 1074
  let coeff := nearestEven (mag * 10 ^ p) (1 <<< 1074)
  let s := toString coeff
  if p == 0 then return s
  let digits := s.toList
  let n := digits.length
  let mant := if n ≤ p then "0." ++ zeros (p - n) ++ s
    else String.ofList (digits.take (n-p)) ++ "." ++ String.ofList (digits.drop (n-p))
  return mant ++ zeros (prec - p)

private def showFixed (prec : Nat) : F64 → String
  | .nan => "NaN"
  | .infinity false => "inf"
  | .infinity true => "-inf"
  | .finite neg mag => (if neg then "-" else "") ++ formatFinite mag prec

private def addFloat : F64 → F64 → F64
  | .nan, _ | _, .nan => .nan
  | .infinity s, .infinity t => if s == t then .infinity s else .nan
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s a, .finite t b =>
    if s == t then rounded s (a+b) 1
    else if a == b then .finite false 0
    else if a > b then rounded s (a-b) 1
    else rounded t (b-a) 1

-- Number of iterations for a validated numeric limit. Use a saturating
-- unsigned count, with negative and unordered values contributing no runs.
def iterations (s : String) : Nat :=
  match (parseLiteral s).map value with
  | some (.finite false mag) => min maxU64 (mag >>> 1074)
  | some (.infinity false) => maxU64
  | _ => 0

private def opposite : F64 → F64
  | .nan => .nan
  | .infinity neg => .infinity (!neg)
  | .finite neg mag => .finite (!neg) mag

-- In a binary exponent band, doubles lie on a uniform grid. Jump over
-- same-spacing additions only in its interior. If d is half a grid unit
-- modulo the grid, an even grid index is needed for a constant increment.
private def skipAdds (x step : F64) (limit : Nat) : Nat × F64 := Id.run do
  let .finite s a := x | return (0, x)
  let .finite t b := step | return (0, x)
  let shift := a.log2 - 52
  let grid := 1 <<< shift
  if 2 * (b % grid) == grid && (a >>> shift) % 2 != 0 then return (0, x)
  let delta := nearestEven b grid * grid
  if delta == 0 then return (0, x)
  let increasing := s == t
  let room := if increasing then (1 <<< (shift + 53)) - 1 - a
    else a - (if shift == 0 then 0 else 1 <<< (shift + 52)) - 1
  let k := min limit (room / delta)
  let moved := k * delta
  return (k, .finite s (if increasing then a + moved else a - moved))

private def advance (step x : F64) : Nat → F64
  | 0 => x
  | n+1 =>
    let y := addFloat x step
    if y == x || n == 0 then y
    else
      let jumped := skipAdds y step n
      advance step jumped.2 (n - jumped.1)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.sub_le _ _)

-- Prime the running counter one increment behind its initial value. Each
-- addition rounds separately (not offset + i*step in a single expression).
def counter (offset countBy : String) (i : Nat) : String := Id.run do
  let some off := parseLiteral offset | return "NaN"
  let some byLit := parseLiteral countBy | return "NaN"
  let step := value byLit
  let before := addFloat (value off) (opposite step)
  return showFixed (places byLit) (advance step before (i + 1))

end Repeat.Values
