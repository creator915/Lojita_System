import Ds.Types
namespace Ds.Dates
open Ds.Types

private structure Date where
  year : Nat
  month : Nat
  day : Nat

private def leap (y : Nat) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def months (y : Nat) : List Nat :=
  [31, if leap y then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

-- Count days from a Monday, 0001-01-01. Use one extra 400-year cycle
-- so that even year 0000 and the day before 0001-01-01 fit in Nat.
private def ordinal (date : Date) : Nat :=
  let y := date.year + 399
  365 * y + y / 4 - y / 100 + y / 400 +
    ((months date.year).take (date.month - 1)).sum + date.day - 1

private def monthAt (m offset : Nat) : List Nat → Nat × Nat
  | [] => (m, offset + 1)
  | len :: rest =>
    if offset < len then (m, offset + 1)
    else monthAt (m + 1) (offset - len) rest

private def fromOrdinal (days : Nat) : Date :=
  -- Cap the century and year quotients: the extra day at the end
  -- of a 400- or 4-year block still belongs to its final year.
  let eras := days / 146097
  let a := days % 146097
  let centuries := min 3 (a / 36524)
  let b := a - centuries * 36524
  let quads := b / 1461
  let c := b % 1461
  let years := min 3 (c / 365)
  let y := eras * 400 + centuries * 100 + quads * 4 + years - 399
  let (m, d) := monthAt 1 (c - years * 365) (months y)
  ⟨y, m, d⟩

private def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

private def iso (date : Date) : String :=
  pad 4 date.year ++ "-" ++ pad 2 date.month ++ "-" ++ pad 2 date.day

private def fraction (ns : Nat) : String :=
  if ns == 0 then ""
  else "." ++ String.ofList (((pad 9 ns).toList.reverse.dropWhile (· == '0')).reverse)

def nowStr (ns : Nat) : String :=
  let seconds := ns / 1000000000
  let days := ordinal ⟨1970, 1, 1⟩ + seconds / 86400
  iso (fromOrdinal days) ++ "T" ++ pad 2 (seconds / 3600 % 24) ++ ":" ++
    pad 2 (seconds / 60 % 60) ++ ":" ++ pad 2 (seconds % 60) ++
    fraction (ns % 1000000000) ++ "Z"

private def digits (n : Nat) (s : String) : Option Nat :=
  if s.length == n then s.toNat? else none

-- A shorter date inherits the omitted fields, not the day, from now.
private def numeric (today : Option Date) (s : String) : Option Date := do
  let (y, m, d) ← match s.splitOn "-" with
    | [y, m, d] => do pure (← digits 4 y, ← digits 2 m, ← digits 2 d)
    | [m, d] => do pure ((← today).year, ← digits 2 m, ← digits 2 d)
    | [d] => do
      let t ← today
      guard (d.length ≤ 2)
      pure (t.year, t.month, ← d.toNat?)
    | _ => none
  guard (m > 0 && d > 0)
  let lastDay ← (months y)[m - 1]?
  guard (d ≤ lastDay || ((s.splitOn "-").length == 2 && m == 2 && d == 29))
  return fromOrdinal (ordinal ⟨y, m, d⟩)

private def weekdays : List String :=
  ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]

private def relative (today : Date) (s : String) : Option Date := do
  let day := ordinal today
  match s with
  | "today" => return today
  | "yesterday" => return fromOrdinal (day - 1)
  | "tomorrow" => return fromOrdinal (day + 1)
  | _ =>
    let name := (s.splitOn "-").getLast?.getD s
    let names := if name.length == 3 then weekdays.map fun w => (w.take 3).toString else weekdays
    let target := names.idxOf name
    guard (target < 7)
    let start := day - (day + 1) % 7
    let d := start + (target + 1) % 7
    return fromOrdinal (if s.startsWith "next-" || d < day then d + 7 else d)

def due (now arg : String) : Except String String :=
  let today := numeric none (now.take 10).toString
  let result := numeric today arg <|> today.bind (fun t => relative t arg.toLower)
  match result with
  | some date => .ok (iso date ++ "T00:00:00Z")
  | none => .error ("Invalid due date format: " ++ arg ++
      "\nExpected format: YYYY-MM-DD, MM-DD or DD, relative date like 'next-monday', 'today', etc.")

def absolute (date : String) : Nat :=
  let d := (numeric none (date.take 10).toString).getD ⟨1,1,1⟩
  (ordinal d - 146097) * 86400

def fromAbsolute (n : Nat) : String :=
  iso (fromOrdinal (n / 86400 + 146097)) ++ "T00:00:00Z"

-- A comparable instant even if fractional precision and numeric zones differ.
def instant (s : String) : Nat :=
  let number := fun (i n : Nat) => ((s.drop i).take n).toString.toNat?.getD 0
  let base := absolute s + (number 11 2 * 60 + number 14 2) * 60 + number 17 2
  let zone := (s.takeEnd 6).toString
  let offset := number (s.length - 5) 2 * 3600 + number (s.length - 2) 2 * 60
  let utc := if zone.startsWith "-" then base + offset else if zone.startsWith "+" then base - offset else base
  let frac := if s.contains "." then String.ofList ((s.drop 20).toString.toList.takeWhile Char.isDigit) else ""
  utc * 1000000000 + frac.toNat?.getD 0 * 10^(9-frac.length)

end Ds.Dates
