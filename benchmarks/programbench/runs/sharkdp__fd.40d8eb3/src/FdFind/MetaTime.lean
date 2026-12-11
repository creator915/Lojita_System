import FdFind.Types
namespace FdFind.MetaTime

def billion : Nat := 1000000000

/-- Local dates are kept distinct until the timezone for the search is known. -/
inductive Stamp where
  | instant (ns : Int)
  | localCivil (wallNs : Int)
  deriving Repr, Inhabited

private def durationScale? (s : String) : Option Nat :=
  match s with
  | "ns" | "nano" | "nsec" | "nanos" | "nanosecond" | "nanoseconds" => some 1
  | "us" | "μs" | "µs" | "micro" | "usec" | "micros" | "microsecond" | "microseconds" => some 1000
  | "ms" | "milli" | "msec" | "millis" | "millisecond" | "milliseconds" => some 1000000
  | "s" | "sec" | "secs" | "second" | "seconds" => some billion
  | "m" | "min" | "mins" | "minute" | "minutes" => some (60 * billion)
  | "h" | "hr" | "hrs" | "hour" | "hours" => some (3600 * billion)
  | "d" | "day" | "days" => some (86400 * billion)
  | "w" | "wk" | "wks" | "week" | "weeks" => some (604800 * billion)
  | "mo" | "mos" | "month" | "months" => some (2630016 * billion)
  | "y" | "yr" | "yrs" | "year" | "years" => some (31557600 * billion)
  | _ => none

private def durNum (c : Char) := c.isDigit || c == '.'

private def sumParts : Nat → List Char → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel+1, cs, ceiling, acc => do
    let raw := String.ofList (cs.takeWhile durNum)
    let tail := (cs.dropWhile durNum).dropWhile Char.isWhitespace
    let letters := fun (c : Char) => c.isAlpha || c == 'µ' || c == 'μ'
    let scale ← durationScale? (String.ofList (tail.takeWhile letters))
    guard (scale < ceiling)
    let more := (tail.dropWhile letters).dropWhile Char.isWhitespace
    let parts := raw.splitOn "."
    let whole ← (parts.headD "").toNat?
    let frac ← match parts with
      | [_] => some 0
      | [_,f] => do
        guard (more.isEmpty && f.length <= 9 && scale <= 3600*billion && scale > 1)
        let n ← f.toNat?
        return n*scale / 10^f.length
      | _ => none
    let total := acc + whole*scale + frac
    guard (total < 2^64 * billion)
    if more.isEmpty then return total
    sumParts fuel more scale total

def durationNs? (s : String) : Option Nat :=
  let cs := if s.startsWith "+" then s.toList.drop 1 else s.toList
  sumParts (cs.length+1) cs (2^64*billion) 0

def leapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def yearStart (y : Nat) : Nat :=
  365 * y + (y+3)/4 - (y+99)/100 + (y+399)/400

private def field? (s : String) (lo hi : Nat) : Option Nat := do
  guard (lo <= s.length && s.length <= hi && s.toList.all Char.isDigit)
  s.toNat?

def dateDays? (s : String) : Option Int := do
  let [year,month,day] := s.splitOn "-" | none
  let y ← field? year 4 4
  let m ← field? month 2 2
  let d ← field? day 2 2
  guard (m > 0 && d > 0)
  let months := [31, if leapYear y then 29 else 28, 31,30,31,30,31,31,30,31,30,31]
  let cap ← months[m-1]?
  guard (d <= cap)
  let serial := yearStart y + (months.take (m-1)).sum + d - 1
  return (Int.ofNat serial - Int.ofNat (yearStart 1970))

/-- Seconds east of UTC, with the ISO sign convention. -/
private def isoOffset? (cs : List Char) : Option Int := do
  let sign :: rest := cs | none
  guard (sign == '+' || sign == '-')
  let (hr, mn) ← match rest with
    | [h1,h2] => some (String.ofList [h1,h2], "00")
    | [h1,h2,':',m1,m2] | [h1,h2,m1,m2] => some (String.ofList [h1,h2], String.ofList [m1,m2])
    | _ => none
  let h ← field? hr 2 2
  let m ← field? mn 2 2
  guard (h < 24 && m < 60)
  let n := Int.ofNat (3600*h + 60*m)
  return if sign == '-' then -n else n

private def secondsPart? (s : String) : Option (Nat × Nat) := do
  let (part, frac) ← match s.splitOn "." with
    | [v]    => some (v, some 0)
    | [v, f] => some (v, (field? f 1 9).map fun n => n * 10^(9-f.length))
    | _      => none
  let whole ← field? part 2 2
  guard (whole < 60)
  return (whole, ← frac)

private def calendar? (s : String) : Option Stamp := do
  let cs := s.toList
  let dateChar := fun (c : Char) => c.isDigit || c == '-'
  let days ← dateDays? (String.ofList (cs.takeWhile dateChar))
  let midnight := days * Int.ofNat (86400*billion)
  match cs.dropWhile dateChar with
  | [] => return .localCivil midnight
  | sep :: body =>
    guard (sep == ' ' || sep == 'T')
    let clockChar := fun (c : Char) => c.isDigit || c == ':' || c == '.'
    let (hour, minute, sec) ← match (String.ofList (body.takeWhile clockChar)).splitOn ":" with
      | [h] => some (h,"00","00")
      | [h,m] => some (h,m,"00")
      | [h,m,sec] => some (h,m,sec)
      | _ => none
    let h ← field? hour 2 2
    let m ← field? minute 2 2
    let (ss, fraction) ← secondsPart? sec
    guard (h < 24 && m < 60)
    let localNs := midnight + Int.ofNat ((3600*h + 60*m + ss)*billion + fraction)
    match body.dropWhile clockChar with
    | []    => return .localCivil localNs
    | ['Z'] => return .instant localNs
    | off   =>
      let z ← isoOffset? off
      return .instant (localNs - z * Int.ofNat billion)

private def unixSeconds? (cs : List Char) : Option Int := do
  let (neg, digits) := match cs with
    | '-' :: xs => (true, xs)
    | '+' :: xs => (false, xs)
    | xs        => (false, xs)
  guard (!neg && !digits.isEmpty && digits.all Char.isDigit)
  let n ← (String.ofList digits).toNat?
  guard (if neg then n <= 2^63 else n < 2^63)
  return if neg then -(Int.ofNat n) else Int.ofNat n

def stamp? (nowNs : Nat) (s : String) : Option Stamp :=
  match s.toList with
  | '@' :: cs => (unixSeconds? cs).map fun sec => .instant (sec * Int.ofNat billion)
  | _ =>
    match calendar? s with
    | some t => some t
    | none => (durationNs? s).map fun age => .instant (Int.ofNat nowNs - Int.ofNat age)

def parseTime (nowNs : Nat) (s : String) : Except String Stamp :=
  match stamp? nowNs s with
  | some t => .ok t
  | none   => .error ("[fd error]: '" ++ s ++ "' is not a valid date or duration. See 'fd --help'.\n")

end FdFind.MetaTime
