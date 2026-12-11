import LuaVM.Types
import LuaVM.FileArgs
namespace LuaVM.FileTime
open LuaVM.Types LuaVM.FileArgs

-- There is no clock or timezone authority in VM. Its civil clock is UTC at the epoch.
def now : Int := 0

structure Civil where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  weekday : Nat       -- Sunday = 0
  yday : Nat          -- January 1 = 1

private def leap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)
private def months (y : Int) : List Nat :=
  [31, if leap y then 29 else 28, 31,30,31,30,31,31,30,31,30,31]

-- Number of days before January 1 of year y, relative to January 1 of year 1.
private def jan1 (y : Int) : Int :=
  let n := y - 1
  365*n + n/4 - n/100 + n/400

def toEpoch (year month day hour minute second : Int) : Int :=
  let z := month - 1
  let y := year + z / 12
  let before := ((months y).take (z % 12).toNat).sum
  let days := jan1 y - jan1 1970 + Int.ofNat before + day - 1
  ((days * 24 + hour) * 60 + minute) * 60 + second

private def findMonth (day index : Nat) : List Nat → Nat × Nat
  | [] => (index,day+1)
  | len :: rest =>
    if day < len then (index,day+1) else findMonth (day-len) (index+1) rest

def ofEpoch (t : Int) : Civil :=
  let days := t / 86400
  let tod := (t % 86400).toNat
  let absolute := days + jan1 1970
  let cycle := absolute / 146097
  let r := (absolute % 146097).toNat
  let century := min 3 (r / 36524)
  let r := r - century*36524
  let four := r / 1461
  let r := r % 1461
  let one := min 3 (r / 365)
  let doy := r - one*365
  let year := cycle*400 + Int.ofNat (century*100 + four*4 + one + 1)
  let (month,day) := findMonth doy 1 (months year)
  { year, month, day, hour := tod/3600, minute := tod/60%60, second := tod%60,
    weekday := ((days+4) % 7).toNat, yday := doy+1 }

private def two (n : Nat) := String.ofList (List.replicate (2 - (toString n).length) '0') ++ toString n

private def yearDigits (y : Int) (width : Nat) : String :=
  let sign := if y < 0 then "-" else ""
  let digits := toString y.natAbs
  sign ++ String.ofList (List.replicate (width - sign.length - digits.length) '0') ++ digits

private def dayName (d : Civil) : String :=
  ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"][d.weekday]?.getD ""

private def monthName (d : Civil) : String :=
  ["January","February","March","April","May","June","July","August","September","October","November",
   "December"][d.month - 1]?.getD ""

private def tod (d : Civil) := two d.hour ++ ":" ++ two d.minute ++ ":" ++ two d.second
private def hour12 (d : Civil) := (d.hour + 11)%12+1
private def ampm (d : Civil) := if d.hour < 12 then "AM" else "PM"
private def daySpace (d : Civil) := (if d.day < 10 then " " else "") ++ toString d.day

-- Each ISO week belongs to the year containing its Thursday.
private def isoDay (d : Civil) := (d.weekday + 6)%7+1
private def isoThursday (t : Int) (d : Civil) := ofEpoch (t + (4 - Int.ofNat (isoDay d)) * 86400)

private def key (t : Int) (d : Civil) (utc : Bool) : Char → Option String
  | '%' => some "%"
  | 'a' => some (((dayName d).take 3).toString)
  | 'A' => some (dayName d)
  | 'b' | 'h' => some (((monthName d).take 3).toString)
  | 'B' => some (monthName d)
  | 'c' => some (((dayName d).take 3).toString ++ " " ++ ((monthName d).take 3).toString ++
      " " ++ daySpace d ++ " " ++ tod d ++ " " ++ toString d.year)
  | 'C' => some (yearDigits (d.year / 100) 2)
  | 'd' => some (two d.day)
  | 'D' | 'x' => some (two d.month ++ "/" ++ two d.day ++ "/" ++ two (d.year%100).toNat)
  | 'e' => some (daySpace d)
  | 'F' => some (yearDigits d.year 4 ++ "-" ++ two d.month ++ "-" ++ two d.day)
  | 'g' => some (two ((isoThursday t d).year%100).toNat)
  | 'G' => some (toString (isoThursday t d).year)
  | 'H' => some (two d.hour)
  | 'I' => some (two (hour12 d))
  | 'j' => some (String.ofList (List.replicate (3 - (toString d.yday).length) '0') ++ toString d.yday)
  | 'm' => some (two d.month)
  | 'M' => some (two d.minute)
  | 'n' => some "\n"
  | 'p' => some (ampm d)
  | 'r' => some (two (hour12 d) ++ ":" ++ two d.minute ++ ":" ++ two d.second ++ " " ++ ampm d)
  | 'R' => some (two d.hour ++ ":" ++ two d.minute)
  | 'S' => some (two d.second)
  | 't' => some "\t"
  | 'T' | 'X' => some (tod d)
  | 'u' => some (toString (isoDay d))
  | 'U' => some (two ((d.yday-1 + 7 - d.weekday)/7))
  | 'V' => some (two (((isoThursday t d).yday-1)/7+1))
  | 'w' => some (toString d.weekday)
  | 'W' => some (two ((d.yday-1 + 7 - ((d.weekday+6)%7))/7))
  | 'y' => some (two (d.year%100).toNat)
  | 'Y' => some (toString d.year)
  | 'z' => some "+0000"
  | 'Z' => some (if utc then "GMT" else "UTC")
  | _ => none

private def badKey {α : Type} (cs : List Char) : M α :=
  badArg "os.date" 1 ("invalid conversion specifier '" ++ String.ofList ('%'::cs) ++ "'")

private def render (t : Int) (d : Civil) (utc : Bool) : List Char → List String → M String
  | [], acc => pure (String.join acc.reverse)
  | '%' :: 'E' :: k :: tail, acc =>
    if "cCxXyY".toList.contains k then render t d utc tail (((key t d utc k).getD "")::acc)
    else badKey ['E',k]
  | '%' :: 'O' :: k :: tail, acc =>
    if "deHImMSuUVwWy".toList.contains k then render t d utc tail (((key t d utc k).getD "")::acc)
    else badKey ['O',k]
  | '%' :: k :: tail, acc =>
    match key t d utc k with
    | some s => render t d utc tail (s :: acc)
    | none => badKey [k]
  | ['%'], _ => badKey []
  | c :: tail, acc => render t d utc tail (String.singleton c :: acc)

def entries (d : Civil) : List (Val × Val) :=
  [(.str "year",.int d.year),(.str "month",.int d.month),(.str "day",.int d.day),
   (.str "hour",.int d.hour),(.str "min",.int d.minute),(.str "sec",.int d.second),
   (.str "wday",.int (Int.ofNat (d.weekday+1))),(.str "yday",.int d.yday),(.str "isdst",.bool false)]

private def inFieldRange (n : Int) : Bool := -2147483648 <= n && n <= 2147483647

def date (args : List Val) : M (List Val) := do
  let fmt ← optText "os.date" 1 args[0]? "%c"
  let t ← optInt "os.date" 2 args[1]? (Int.ofNat (← get).epoch)
  let utc := fmt.startsWith "!"
  let form := if utc then (fmt.drop 1).toString else fmt
  let d := ofEpoch t
  if !inFieldRange (d.year-1900) then
    return ← nativeError "os.date" "date result cannot be represented in this installation"
  if form == "*t" then return [← allocTab (entries d)]
  return [.str (← render t d utc form.toList [])]

private def timeField (tab : Val) (field : String) (dflt : Option Int) (shift : Int := 0) : M Int := do
  let v ← rawGet tab (.str field)
  let n? := if v.eqv .nil then dflt else integer? v
  let some n := n? |
    if v.eqv .nil then nativeError "os.time" ("field '" ++ field ++ "' missing in date table")
    else nativeError "os.time" ("field '" ++ field ++ "' is not an integer")
  if !inFieldRange (n-shift) then nativeError "os.time" ("field '" ++ field ++ "' is out-of-bound")
  else return n

def time (args : List Val) : M (List Val) := do
  if missing args[0]? then return [.int (Int.ofNat (← get).epoch)]
  let some (Val.tab id) := args[0]? |
    badArg "os.time" 1 ("table expected, got " ++ kindOf args[0]?)
  let tab := Val.tab id
  let sec ← timeField tab "sec" (some 0)
  let min ← timeField tab "min" (some 0)
  let hour ← timeField tab "hour" (some 12)
  let day ← timeField tab "day" none
  let month ← timeField tab "month" none 1
  let year ← timeField tab "year" none 1900
  let t := toEpoch year month day hour min sec
  let normalized := ofEpoch t
  if !inFieldRange (normalized.year-1900) then
    return ← nativeError "os.time" "time result cannot be represented in this installation"
  for (k,v) in entries normalized do rawSet tab k v
  return [.int t]

def difftime (args : List Val) : M (List Val) := do
  let a ← intArg "os.difftime" 1 args[0]?
  let b ← intArg "os.difftime" 2 args[1]?
  return [.float (intFloat (a-b))]

end LuaVM.FileTime
