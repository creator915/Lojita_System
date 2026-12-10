import LojitaCtx.Posix.Types
namespace Outdated.Time

private def asciiDigit (c : Char) : Nat := c.toNat - '0'.toNat

private def hexDigit (v : Nat) : Char :=
  Char.ofNat ((if v < 10 then '0'.toNat else 'a'.toNat - 10) + v)

private def quote (s : String) : String :=
  let body := s.foldl (fun (acc : String) c =>
    let n := c.toNat
    if n == 34 || n == 92 then (acc.push '\\').push c
    else if n < 32 || n ≥ 128 then
      ((acc ++ "\\x").push (hexDigit (n / 16))).push (hexDigit (n % 16))
    else acc.push c) "\""
  body.push '"'

private def layout := "2006-01-02T15:04:05Z07:00"

private def mismatch (raw : String) (xs : List Char) (piece : String) : String :=
  "parsing time " ++ quote raw ++ " as " ++ quote layout ++ ": cannot parse " ++
    quote (String.ofList xs) ++ " as " ++ quote piece

private def rangeError (raw field : String) : String :=
  "parsing time " ++ quote raw ++ ": " ++ field ++ " out of range"

private def digits : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, xs, acc => some (acc, xs)
  | n+1, c :: xs, acc =>
    if c.isDigit then digits n xs (acc * 10 + asciiDigit c) else none
  | _+1, [], _ => none

private def fixed (raw : String) (xs : List Char) (piece : String) (n : Nat) :
    Except String (Nat × List Char) :=
  match digits n xs 0 with
  | none => .error (mismatch raw xs piece)
  | some r => .ok r

private def literal (raw : String) (xs : List Char) (c : Char) : Except String (List Char) :=
  if xs.head? == some c then .ok (xs.drop 1) else .error (mismatch raw xs (String.singleton c))

private def hourField (raw : String) (xs : List Char) : Except String (Nat × List Char) :=
  match digits 2 xs 0 with
  | some r => .ok r
  | none => fixed raw xs "15" 1

-- Consume all the digits, but keep at most nine; remaining slots are right-padded.
private def fractionDigits : List Char → Nat → Nat → Nat × List Char
  | [], slots, acc => (acc * 10 ^ slots, [])
  | c :: cs, slots, acc =>
    if c.isDigit then
      fractionDigits cs (slots - 1) (if slots == 0 then acc else 10 * acc + asciiDigit c)
    else (acc * 10 ^ slots, c :: cs)

private def fraction (xs : List Char) : Nat × List Char :=
  match xs with
  | mark :: first :: more =>
    if (mark == '.' || mark == ',') && first.isDigit then fractionDigits more 8 (asciiDigit first)
    else (0, xs)
  | _ => (0, xs)

-- In the reference parser offset fields have fixed width, not clock-field range checks.
private def numericZone (sign : Int) (xs : List Char) : Option (Int × List Char) := do
  let (h, ':' :: more) ← digits 2 xs 0 | none
  let (m, rest) ← digits 2 more 0
  return (sign * Int.ofNat ((60 * h + m) * 60), rest)

private def zone : List Char → Option (Int × List Char)
  | 'Z' :: cs => some (0, cs)
  | '+' :: cs => numericZone 1 cs
  | '-' :: cs => numericZone (-1) cs
  | _ => none

private def leapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def daysInMonth (y : Nat) : Nat → Nat
  | 2 => if leapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

-- Use March as month 0 so that a leap day always ends a year. Shift the year
-- origin back by one Gregorian cycle so year 0000 also uses Nat arithmetic.
private def marchMonthStart (m : Nat) : Nat := (153 * m + 2) / 5

private def serialDay (year month day : Nat) : Nat :=
  let y := year + (if month ≤ 2 then 399 else 400)
  let m := if month ≤ 2 then month + 9 else month - 3
  365 * y + y / 4 - y / 100 + y / 400 + marchMonthStart m + (day - 1)

private def unixDayZero : Nat := serialDay 1970 1 1

/-- Parse a raw RFC3339 string interior into nanoseconds since the Unix epoch,
without wrapping at the limits of a 64-bit nanosecond count. -/
private def parseFields (raw : String) : Except String Int := do
  let (yr, xs) ← fixed raw raw.toList "2006" 4
  let xs ← literal raw xs '-'
  let (mo, xs) ← fixed raw xs "01" 2
  if mo == 0 || mo > 12 then throw (rangeError raw "month")
  let xs ← literal raw xs '-'
  let (dy, xs) ← fixed raw xs "02" 2
  let xs ← literal raw xs 'T'
  let (hh, xs) ← hourField raw xs
  if hh ≥ 24 then throw (rangeError raw "hour")
  let xs ← literal raw xs ':'
  let (mm, xs) ← fixed raw xs "04" 2
  if mm ≥ 60 then throw (rangeError raw "minute")
  let xs ← literal raw xs ':'
  let (ss, xs) ← fixed raw xs "05" 2
  if ss ≥ 60 then throw (rangeError raw "second")
  let (ns, xs) := fraction xs
  let some (offset, rest) := zone xs | throw (mismatch raw xs "Z07:00")
  if !rest.isEmpty then throw ("parsing time " ++ quote raw ++ ": extra text: " ++ quote (String.ofList rest))
  if dy == 0 || dy > daysInMonth yr mo then throw (rangeError raw "day")
  let days := Int.ofNat (serialDay yr mo dy) - Int.ofNat unixDayZero
  let seconds := 86400 * days + Int.ofNat (hh * 3600 + mm * 60 + ss) - offset
  return seconds * 1000000000 + Int.ofNat ns

/-- Model the byte indexing of Go's parser: each input byte occupies one
    character in the parser view, even if it is not part of valid UTF-8. -/
def parseWire (bs : ByteArray) : Except String Int :=
  parseFields (bs.data.foldl (fun s b => s.push (Char.ofNat b.toNat)) "")

def parseTime (s : String) : Except String Int := parseWire s.toUTF8

-- Inverse of serialDay on the dates needed by logStamp. The last century of
-- the era and the last year of a four-year group may contain the extra day.
private def civilDate (z : Nat) : Nat × Nat × Nat :=
  let era := z / 146097
  let inEra := z % 146097
  let century := min 3 (inEra / 36524)
  let inCentury := inEra - century * 36524
  let four := inCentury / 1461
  let inFour := inCentury % 1461
  let single := min 3 (inFour / 365)
  let inYear := inFour - single * 365
  let mp := (5 * inYear + 2) / 153
  let y := era * 400 + century * 100 + four * 4 + single
  ((if mp < 10 then y else y+1) - 400,
    if mp < 10 then mp+3 else mp-9, inYear - marchMonthStart mp + 1)

private def padded (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- UTC log prefix, with a four-digit minimum year width. -/
def logStamp (unixSeconds : Nat) : String :=
  let (year, month, day) := civilDate (unixDayZero + unixSeconds / 86400)
  padded 4 year ++ "/" ++ padded 2 month ++ "/" ++ padded 2 day ++ " " ++
    padded 2 (unixSeconds / 3600 % 24) ++ ":" ++ padded 2 (unixSeconds / 60 % 60) ++
    ":" ++ padded 2 (unixSeconds % 60)

end Outdated.Time
