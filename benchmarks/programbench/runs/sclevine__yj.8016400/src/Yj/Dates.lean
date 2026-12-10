import Yj.Types
namespace Yj.Dates
open Yj.Types

structure Day where
  year : Int
  month : Nat
  day : Nat
  deriving Inhabited

def pad (w n : Nat) : String :=
  let s := toString n
  repeatChar (w-s.length) '0' ++ s

def Day.format (d : Day) : String :=
  (if d.year < 0 then "-" else "") ++ pad 4 d.year.natAbs ++ "-" ++ pad 2 d.month ++ "-" ++ pad 2 d.day

def lastDay (y : Int) (m : Nat) : Nat :=
  if m == 2 then if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28
  else if [4,6,9,11].contains m then 30 else 31

def Day.prev (d : Day) : Day :=
  if d.day > 1 then {d with day := d.day-1}
  else if d.month == 1 then ⟨d.year-1,12,31⟩
  else ⟨d.year,d.month-1,lastDay d.year (d.month-1)⟩

def digits (s : String) (l r : Nat) : Option Nat := do
  guard (s.length >= l && s.length <= r && s.toList.all Char.isDigit)
  s.toNat?

def parseDay (s : String) (toml : Bool) : Option Day := do
  let [sy,sm,sd] := s.splitOn "-" | none
  let y ← digits sy 4 4
  let m ← digits sm (if toml then 2 else 1) 2
  let d ← digits sd (if toml then 2 else 1) 2
  guard (m > 0 && m <= 12 && d > 0 && d <= lastDay y m)
  return ⟨y,m,d⟩

structure Clock where
  hour : Nat
  minute : Nat
  second : Nat
  fraction : String
  zone : String
  deriving Inhabited

def Clock.format (c : Clock) : String :=
  pad 2 c.hour ++ ":" ++ pad 2 c.minute ++ ":" ++ pad 2 c.second ++ c.fraction

def parseZone (s : String) (toml : Bool) : Option String := do
  if s == "" || s == "Z" then return s
  if toml && s == "z" then return "Z"
  guard (s.startsWith "+" || s.startsWith "-")
  let [h,m] := (String.ofList (s.toList.drop 1)).splitOn ":" | none
  let h ← digits h 2 2
  let m ← digits m 2 2
  guard (h <= 24 && m <= 60)
  if h == 0 && m == 0 then return "Z"
  return (if s.startsWith "-" then "-" else "+") ++ pad 2 (h+m/60) ++ ":" ++ pad 2 (m%60)

def parseClock (s : String) (toml : Bool) : Option Clock := do
  let cs := s.toList
  let time := cs.takeWhile fun c => c.isDigit || c == ':' || c == '.' || (!toml && c == ',')
  let zone ← parseZone (String.ofList (cs.drop time.length)) toml
  let plain := time.takeWhile fun c => c != '.' && c != ','
  let frac := time.drop (plain.length + 1)
  guard (time.length == plain.length || (!frac.isEmpty && frac.all Char.isDigit))
  let f := String.ofList (((frac.take 9).reverse.dropWhile (· == '0')).reverse)
  let [hs,ms,ss] := (String.ofList plain).splitOn ":" | none
  let h ← digits hs 1 2
  let m ← digits ms (if toml then 2 else 1) 2
  let sec ← digits ss (if toml then 2 else 1) 2
  guard (h < 24 && m < 60 && sec < 60)
  return ⟨h,m,sec,if f.isEmpty then "" else "."++f,zone⟩

structure Stamp where
  canonical : String
  literal : String

def readStamp (s : String) (toml : Bool) : Option Stamp := do
  let cs := s.toList
  let dayTime := cs.takeWhile fun c => c != 'T' && c != 't' && c != ' '
  let sep := cs[dayTime.length]?
  let lhs := String.ofList dayTime
  let timeOnly := lhs.contains ':'
  let dateOnly := !timeOnly && sep.isNone
  guard (!timeOnly || (toml && sep.isNone))
  let day ← if timeOnly then some ⟨0,1,1⟩ else parseDay lhs toml
  let clock ← if dateOnly then some ⟨0,0,0,"",""⟩
    else parseClock (if timeOnly then s else String.ofList (cs.drop (dayTime.length+1))) toml
  if !toml && !dateOnly then
    guard ((sep == some ' ') == clock.zone.isEmpty)
  if timeOnly then guard clock.zone.isEmpty
  let localStamp := toml && clock.zone.isEmpty
  let zone := if clock.zone.isEmpty then (if toml then "+08:00" else "Z") else clock.zone
  let iso := day.format ++ "T" ++ clock.format ++ zone
  if !localStamp then return ⟨iso,iso⟩
  let utcDay := if clock.hour < 8 then day.prev else day
  let utcClock := {clock with hour := (clock.hour+16)%24}
  let lit := if dateOnly then utcDay.format else if timeOnly then utcClock.format
    else utcDay.format ++ "T" ++ utcClock.format
  return ⟨iso,lit⟩

end Yj.Dates
