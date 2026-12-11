import Ag.Types
namespace Ag.ExprDate

open Ag.Types

def secNs : Int := 1000000000
def dayNs : Int := 86400 * secNs

def unitNs? : String → Option Int
  | "ns" => some 1
  | "us" | "µs" => some 1000
  | "ms" => some 1000000
  | "s" => some secNs
  | "m" => some (60 * secNs)
  | "h" => some (3600 * secNs)
  | "d" => some dayNs
  | "w" => some (7 * dayNs)
  | _ => none

private def durationAux : Nat → List Char → Int → Option Int
  | 0, _, _ => none
  | _+1, [], acc => some acc
  | fuel+1, cs, acc => do
    let (ds, rest) := cs.span Char.isDigit
    let (unit, tail) := rest.span (fun c => c.isAlpha || c == 'µ')
    let n ← (str ds).toNat?
    let k ← unitNs? (str unit)
    durationAux fuel tail (acc + Int.ofNat n * k)

def duration? (s : String) : Option Int :=
  let t := trim s
  let neg := t.startsWith "-"
  let ds := if neg || t.startsWith "+" then t.toList.drop 1 else t.toList
  if ds.isEmpty then none else
    (durationAux (ds.length + 1) ds 0).map (fun n => if neg then -n else n)

private def leap (y : Int) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def monthDays (y : Int) (m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28) else
  if [4,6,9,11].contains m then 30 else 31

-- March-based 400-year eras make the leap day the last day of an era.
def daysFromCivil (year : Int) (m d : Nat) : Int :=
  let y := year - (if m ≤ 2 then 1 else 0)
  let era := y / 400
  let yr := y % 400
  let mp := ((m : Int) + (if m ≤ 2 then 9 else -3))
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  era * 146097 + yr * 365 + yr / 4 - yr / 100 + doy - 719468

def civilFromDays (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := mp + (if mp < 10 then 3 else -9)
  ((era * 400 + yoe) + (if m ≤ 2 then 1 else 0), m.toNat, d.toNat)

def pad (width n : Nat) : String :=
  let s := toString n
  str (List.replicate (width - s.length) '0') ++ s

def formatISO (ns : Int) : String :=
  let (y,m,d) := civilFromDays (ns / dayNs)
  let tod := (ns % dayNs).toNat
  let frac := tod % 1000000000
  let sec := tod / 1000000000
  let f := if frac == 0 then "" else
    "." ++ (if frac % 1000000 == 0 then pad 3 (frac / 1000000)
      else if frac % 1000 == 0 then pad 6 (frac / 1000) else pad 9 frac)
  (if y < 0 then "-" else if y > 9999 then "+" else "") ++ pad 4 y.natAbs ++
    "-" ++ pad 2 m ++ "-" ++ pad 2 d ++ "T" ++ pad 2 (sec / 3600) ++
    ":" ++ pad 2 (sec / 60 % 60) ++ ":" ++ pad 2 (sec % 60) ++ f ++ "+00:00"

private def normalizeSpaces (s : String) : String :=
  String.intercalate " " (((str (s.toList.map (fun c => if c.isWhitespace then ' ' else c))).splitOn " ").filter (· != ""))

private def monthNum? (s : String) : Option Nat :=
  let p := str (s.toLower.toList.take 3)
  let names := ["jan","feb","mar","apr","may","jun","jul","aug","sep","oct","nov","dec"]
  let i := names.idxOf p
  if i < 12 then some (i+1) else none

private def fixYear (s : String) (y : Nat) : Nat :=
  if s.length != 2 then y else if y < 69 then y + 2000 else y + 1900

private def dateParts? (a b c : String) : Option (Int × Nat × Nat) := do
  if let some mon := monthNum? b then
    if a.length == 4 then return (← a.toInt?, mon, ← c.toNat?) else
      return ((fixYear c (← c.toNat?) : Nat), mon, ← a.toNat?)
  if let some mon := monthNum? a then
    return ((fixYear c (← c.toNat?) : Nat), mon, ← b.toNat?)
  if a.length == 4 || a.length > 4 then
    return (← a.toInt?, ← b.toNat?, ← c.toNat?)
  let y ← c.toNat?
  let n ← a.toNat?
  let k ← b.toNat?
  return (Int.ofNat (fixYear c y), if n > 12 then k else n, if n > 12 then n else k)

private def parseDay? (s : String) : Option (Int × Nat × Nat) := do
  let segs := ((s.replace "/" "-").replace "." "-").splitOn "-"
  match segs with
  | [a,b,c] => dateParts? a b c
  | [a] =>
    if a.length == 8 then
      dateParts? (a.take 4 |>.toString) (str (a.toList.drop 4 |>.take 2)) (str (a.toList.drop 6))
    else if a.length == 4 then return (← a.toInt?, 1, 1) else none
  | _ => none

private def zoneOffset? (z : String) : Option Int := do
  match (trim z).toUpper with
  | "" | "Z" | "UTC" | "GMT" | "UT" => return 0
  | "EST" | "CDT" => return -18000
  | "EDT" => return -14400
  | "CST" | "MDT" => return -21600
  | "MST" | "PDT" => return -25200
  | "PST" => return -28800
  | s =>
    if !(s.startsWith "+" || s.startsWith "-") then failure
    let digits := str ((s.toList.drop 1).filter (· != ':'))
    if digits.length != 4 && digits.length != 2 then failure
    let h ← (digits.take 2).toString.toNat?
    let m ← if digits.length == 2 then some 0 else (digits.drop 2).toString.toNat?
    if h ≥ 24 || m ≥ 60 then failure
    let offset := ((h * 60 + m) * 60 : Nat)
    return if s.startsWith "-" then -(Int.ofNat offset) else Int.ofNat offset

private def clock? (s : String) : Option (Nat × Nat × Nat × Nat × Int) := do
  let (ts, zs) := (trim s).toList.span (fun c => c.isDigit || c == ':' || c == '.' || c == ',')
  let z := (trim (str zs)).toUpper
  let am := z.startsWith "AM"
  let pm := z.startsWith "PM"
  let off ← zoneOffset? (if am || pm then (z.drop 2).toString else z)
  if ts.isEmpty then return (0,0,0,0,off)
  let parts := ((str ts).replace "," ".").splitOn ":"
  if parts.length > 3 then failure
  let h ← (parts[0]?.getD "").toNat?
  let m ← (parts[1]?.getD "0").toNat?
  let sp := (parts[2]?.getD "0").splitOn "."
  if sp.length > 2 then failure
  let sec ← (sp[0]?.getD "").toNat?
  let fracStr := sp[1]?.getD ""
  if !fracStr.toList.all Char.isDigit then failure
  let frac ← if fracStr.isEmpty then some 0 else ((fracStr.take 9).toString.toNat?).map (fun n => n * 10^(9 - fracStr.length))
  if (am || pm) && (h == 0 || h > 12) then failure
  let h := if am || pm then h % 12 + (if pm then 12 else 0) else h
  if h ≥ 24 || m ≥ 60 || sec ≥ 60 then failure
  return (h,m,sec,frac,off)

private def stamp? (keepWallClock : Bool) (ymd : Int × Nat × Nat) (t : String) : Option Int := do
  let (y, m, d) := ymd
  if m == 0 || m > 12 || d == 0 || d > monthDays y m || y.natAbs > 262000 then failure
  let (h,mi,sec,frac,off) ← clock? t
  return daysFromCivil y m d * dayNs + ((Int.ofNat ((h*60+mi)*60+sec)) - (if keepWallClock then 0 else off)) * secNs + Int.ofNat frac

private def stripWeekday (ws : List String) : List String :=
  match ws with
  | w :: tail =>
    if ["sun","mon","tue","wed","thu","fri","sat"].contains ((w.take 3).toString.toLower)
    then tail else ws
  | [] => []

private def readWords? (keepWallClock : Bool) (ws : List String) : Option Int := do
  match ws with
  | d :: rest =>
    if let some ymd := parseDay? d then stamp? keepWallClock ymd (String.intercalate " " rest)
    else if !keepWallClock && d.contains '/' && d.contains ':' then
      let (date,clock) := d.toList.span (· != ':')
      stamp? keepWallClock (← parseDay? (str date)) (String.intercalate " " (str (clock.drop 1) :: rest))
    else match rest with
      | b :: c :: tail =>
        -- Conventional asctime spelling: weekday month day time year.
        if c.contains ':' then
          match tail with
          | [y] => stamp? keepWallClock (← dateParts? d b y) c
          | _ => none
        else stamp? keepWallClock (← dateParts? d b c) (String.intercalate " " tail)
      | _ => none
  | [] => none

private def readNs? (keepWallClock : Bool) (input : String) : Option Int := do
  let s := trim input
  let (date, tail) := s.toList.span (fun c => c.isDigit || c == '-' || c == '/' || c == '.')
  if !date.isEmpty && (tail.head? == some 'T' || tail.head? == some 't') then
    stamp? keepWallClock (← parseDay? (str date)) (str (tail.drop 1))
  else
    let ws := (normalizeSpaces (s.replace ", " " ")).splitOn " "
    readWords? keepWallClock (stripWeekday ws)

-- Absolute instants (for date arithmetic) honor the offset. The query-language
-- parseDate instead keeps the written clock fields and labels them UTC.
def epochNs? (input : String) : Option Int := readNs? false input

private def dateFailure (s : String) : String :=
  let firstWord := str (s.toList.takeWhile (fun c => !c.isWhitespace))
  let tok := str ((s.toList.dropWhile (fun c => !c.isAlpha)).takeWhile Char.isAlpha)
  if firstWord.contains '/' && firstWord.contains ':' then "UnrecognizedToken(\":\")"
  else if s.toNat?.any (fun n => n > 2147483647) then "InvalidNumeric(" ++ reprStr s ++ ")"
  else if tok != "" && !(s.toList.head?.any Char.isDigit) && (monthNum? tok).isNone then
    "UnrecognizedToken(" ++ reprStr tok ++ ")"
  else "ImpossibleTimestamp(\"Invalid date range given\")"

def parseDate (v : V) : Except String V :=
  let input := trim v.display
  match readNs? true input with
  | some t => .ok (.date (formatISO t))
  | none => .error ("The 'parseDate' function failed with the error: " ++ dateFailure input)

end Ag.ExprDate
