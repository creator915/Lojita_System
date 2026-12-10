import LojitaCtx.Posix.Types
namespace CapsLog.Types

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving Inhabited, BEq, Repr

def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthDays (year month : Nat) : Nat :=
  if month == 2 then (if leap year then 29 else 28)
  else if [4,6,9,11].contains month then 30 else 31

def validDate (d : Date) : Bool :=
  d.year >= 1 && d.year <= 9999 && d.month >= 1 && d.month <= 12 &&
  d.day >= 1 && d.day <= monthDays d.year d.month

-- Days since March 1 of year zero, using 400-year Gregorian eras.
def serial (d : Date) : Nat :=
  let y := if d.month <= 2 then d.year-1 else d.year
  let m := if d.month <= 2 then d.month+9 else d.month-3
  y * 365 + y / 4 - y / 100 + y / 400 + (153*m+2)/5 + d.day-1

def fromSerial (s : Nat) : Date :=
  let era := s / 146097
  let doy₀ := s % 146097
  let y := (doy₀ - doy₀/1460 + doy₀/36524 - doy₀/146096)/365
  let day := doy₀ - (365*y + y/4 - y/100)
  let m := (5*day+2)/153
  ⟨400*era+y+(if m >= 10 then 1 else 0), if m >= 10 then m-9 else m+3,
    day-(153*m+2)/5+1⟩

def fromUnixDays (n : Nat) : Date := fromSerial (n + 719468)
def weekday (d : Date) : Nat := (serial d + 3) % 7 -- Sunday = 0

def shiftDay (d : Date) (n : Int) : Date :=
  fromSerial (max (serial ⟨1,1,1⟩) (min (serial ⟨9999,12,31⟩) ((Int.ofNat (serial d) + n).toNat)))

def shiftYear (d : Date) (n : Int) : Date :=
  let y := min 9999 (max 1 ((Int.ofNat d.year + n).toNat))
  ⟨y,d.month,min d.day (monthDays y d.month)⟩

def padNum (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

def isoDate (d : Date) : String :=
  padNum 4 d.year ++ "-" ++ padNum 2 d.month ++ "-" ++ padNum 2 d.day

structure Event where
  name : String
  day : Nat
  month : Nat
  group : String := ""
  deriving Inhabited, Repr

structure GitConfig where
  enabled : Bool := false
  root : String := ""
  remote : String := "origin"
  branch : String := "master"
  key : String := ""
  pubKey : String := ""
  deriving Inhabited

structure Config where
  dir : String := "~/.caps-log/day/"
  format : String := "d%y_%m_%d.md"
  sundayStart : Bool := false
  firstLineSection : Bool := false
  password : String := ""
  encrypt : Bool := false
  decrypt : Bool := false
  git : GitConfig := {}
  events : List Event := []
  recentEventsWindow : Nat := 60
  theme : List (String × String) := []
  deriving Inhabited

structure Entry where
  date : Date
  name : String
  body : String
  deriving Inhabited

structure Scratch where
  name : String
  body : String
  deriving Inhabited

inductive Focus | calendar | sections | tags
  deriving Inhabited, BEq

structure Screen where
  today : Date
  cursor : Date
  sectionIdx : Nat := 0
  tagIdx : Nat := 0
  focus : Focus := .calendar
  scratch : Bool := false
  scratchIdx : Nat := 0
  message : String := ""
  deriving Inhabited

inductive Action | redraw | edit | erase | quit
  deriving Inhabited, BEq

def joinPath (base leaf : String) : String :=
  if base.isEmpty || base.endsWith "/" then base ++ leaf else base ++ "/" ++ leaf

def expandHome (home p : String) : String :=
  if p == "~" then home else if p.startsWith "~/" then joinPath home (p.drop 2).toString else p

def bytes (s : String) : LojitaCtx.Posix.Bytes := s.toUTF8.data.toList
def stringOf (bs : LojitaCtx.Posix.Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map fun b => if b < 128 then Char.ofNat b.toNat else '�'))

end CapsLog.Types
