import Ag.Types
namespace Ag.AggDate

open Ag.Types

/-- Proleptic Gregorian day number relative to 1970-01-01. The March-based
    year keeps the leap day at the end of a four-year cycle. -/
private def dayNumber (year month day : Int) : Int :=
  let y := if month ≤ 2 then year-1 else year
  let m := if month ≤ 2 then month+9 else month-3
  let yw := y % 400
  (y / 400) * 146097 + yw*365 + yw/4 - yw/100 + (153*m+2)/5 + day-1 - 719468

private def civilDay (n : Int) : Int × Nat × Nat :=
  let z := n + 719468
  let d := z % 146097
  let yr := (d - d / 1460 + d / 36524 - d / 146096) / 365
  let dy := d - (365 * yr + yr / 4 - yr / 100)
  let mp := (5 * dy + 2) / 153
  let month := if mp < 10 then mp + 3 else mp - 9
  let year := (z / 146097)*400 + yr + (if month ≤ 2 then 1 else 0)
  (year, month.toNat, (dy - (153*mp+2)/5 + 1).toNat)

private def offsetSeconds (s : String) : Option Int := do
  if s == "" || s == "Z" || s == "z" then return 0
  if !(s.startsWith "+" || s.startsWith "-") then failure
  let rest := (s.drop 1).toString.replace ":" ""
  if rest.length != 4 && rest.length != 2 then failure
  let h ← (rest.take 2).toString.toNat?
  let m ← if rest.length == 2 then some 0 else (rest.drop 2).toString.toNat?
  if h ≥ 24 || m ≥ 60 then failure
  let secs : Int := Int.ofNat (h*3600 + m*60)
  return if s.startsWith "-" then -secs else secs

private def billion : Int := 1000000000

private def readTime (s : String) : Option Int := do
  let isTime := fun (c : Char) => c.isDigit || c == ':' || c == '.'
  let fields := str (s.toList.takeWhile isTime)
  let offset ← offsetSeconds (str (s.toList.dropWhile isTime))
  let ps := fields.splitOn ":"
  if ps.length != 2 && ps.length != 3 then failure
  let h ← (ps[0]?.getD "").toNat?
  let m ← (ps[1]?.getD "").toNat?
  let parts := (ps[2]?.getD "0").splitOn "."
  if parts.length > 2 then failure
  let sec ← (parts[0]?.getD "").toNat?
  let frac := parts[1]?.getD ""
  if h ≥ 24 || m ≥ 60 || sec ≥ 60 || !frac.toList.all Char.isDigit then failure
  let ns ← ((frac ++ "000000000").take 9).toString.toNat?
  return (Int.ofNat (h*3600 + m*60 + sec) - offset)*billion + ns

def readStamp (iso : String) : Option Int := do
  let s := ((trim iso).replace " UTC" "Z").replace " " "T"
  let dt := s.splitOn "T"
  if dt.length > 2 then failure
  let date := dt[0]?.getD ""
  let neg := date.startsWith "-"
  let ymd := (if neg || date.startsWith "+" then (date.drop 1).toString else date).splitOn "-"
  if ymd.length != 3 then failure
  let y ← (ymd[0]?.getD "").toNat?
  let m ← (ymd[1]?.getD "").toNat?
  let d ← (ymd[2]?.getD "").toNat?
  let year : Int := if neg then -(Int.ofNat y) else Int.ofNat y
  let days := dayNumber year m d
  if civilDay days != (year,m,d) then failure
  let t ← readTime (dt[1]?.getD "00:00:00Z")
  return days * 86400 * billion + t

private def pad (n x : Nat) : String :=
  let s := toString x
  str (List.replicate (n-s.length) '0') ++ s

def showStamp (ns : Int) : String :=
  let t := ns / billion
  let nano := (ns % billion).toNat
  let (y,m,d) := civilDay (t/86400)
  let tod := (t % 86400).toNat
  let frac := if nano == 0 then ""
    else if nano % 1000000 == 0 then "." ++ pad 3 (nano/1000000)
    else if nano % 1000 == 0 then "." ++ pad 6 (nano/1000)
    else "." ++ pad 9 nano
  (if y < 0 then "-" else if y > 9999 then "+" else "") ++ pad 4 y.natAbs ++ "-" ++
    pad 2 m ++ "-" ++ pad 2 d ++ "T" ++ pad 2 (tod/3600) ++ ":" ++
    pad 2 (tod/60%60) ++ ":" ++ pad 2 (tod%60) ++ frac ++ "+00:00"

def duration? (s : String) : Option Int := do
  let cs := (trim s).toList
  let n ← (str (cs.takeWhile Char.isDigit)).toNat?
  let unit ← match str (cs.dropWhile Char.isDigit) with
    | "ns" => some 1
    | "us" => some 1000
    | "ms" => some 1000000
    | "s" => some 1000000000
    | "m" => some 60000000000
    | "h" => some 3600000000000
    | "d" => some 86400000000000
    | "w" => some 604800000000000
    | _ => none
  if n == 0 then failure
  return Int.ofNat (n * unit)

def run (field : String) (width : Int) (date : Eval) (r : Row) : Except String (Option Row) := do
  let v ← date r
  let err := "Expected date, found '" ++ v.display ++ "'.  Use parseDate() to convert a value to a date"
  let .date stamp := v | throw err
  let some ns := readStamp stamp | throw err
  return some (r.put field (.date (showStamp (ns - ns % width))))

end Ag.AggDate
