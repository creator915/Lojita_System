import Caps.Types
namespace Caps.Dates
open Caps.Types

-- The unconfigured format uses a four-digit (capital Y) year. An explicit
-- %y is different: it emits two digits.
def defaultFormat : String := "d%Y_%m_%d.md"

def leap (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if leap year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

def valid (d : Date) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

-- Days since January 1 of Gregorian year zero (which is a leap year).
def daysBeforeYear (y : Nat) : Nat :=
  y * 365 + (y + 3) / 4 - (y + 99) / 100 + (y + 399) / 400

theorem daysBeforeYear_cycle (y : Nat) : daysBeforeYear (y + 400) = daysBeforeYear y + 146097 := by
  unfold daysBeforeYear
  omega

private def daysBeforeMonth (y m : Nat) : Nat :=
  let ordinary := match m with
    | 0 | 1 => 0
    | 2 => 31 | 3 => 59 | 4 => 90 | 5 => 120 | 6 => 151 | 7 => 181
    | 8 => 212 | 9 => 243 | 10 => 273 | 11 => 304 | 12 => 334 | _ => 365
  ordinary + (if m > 2 && leap y then 1 else 0)

def dayOfYear (d : Date) : Nat := daysBeforeMonth d.year d.month + d.day

def ordinal (d : Date) : Nat := daysBeforeYear d.year + dayOfYear d - 1

def weekday (d : Date) : Nat := (ordinal d + 6) % 7 -- Sunday is zero

private def monthDate (year i : Nat) : Date :=
  let m := ((List.range 12).find? (fun j => i < daysBeforeMonth year (j + 2))).getD 11 + 1
  ⟨year, m, i - daysBeforeMonth year m + 1⟩

def fromOrdinal (n : Nat) : Date :=
  let inEra := n % 146097
  -- Omitting leap days overestimates the year by at most one in an era.
  let q := inEra / 365
  let y := if daysBeforeYear q > inEra then q - 1 else q
  monthDate (400 * (n / 146097) + y) (inEra - daysBeforeYear y)

def addDays (d : Date) (delta : Int) : Date :=
  fromOrdinal (Int.ofNat (ordinal d) + delta).toNat

def today (unixSeconds : Nat) (tz : String) : Date :=
  -- The reference floors the *system* clock to a day, even when the editor's
  -- local date in TZ differs from that UTC day.
  let _ := tz
  fromOrdinal (daysBeforeYear 1970 + unixSeconds / 86400)

theorem today_tz_irrel (seconds : Nat) (a b : String) : today seconds a = today seconds b := rfl

private def zeroPad (n width : Nat) (pad : Char := '0') : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) pad) ++ s

def yearDir (year : Nat) : String := "y" ++ zeroPad year 4

def parseYearDir (name : String) : Option Nat :=
  match name.toList with
  | ['y',a,b,c,d] =>
    if [a,b,c,d].all Char.isDigit then
      (String.ofList [a,b,c,d]).toNat?
    else none
  | _ => none

def validYearDir (name : String) : Bool := (parseYearDir name).isSome

def header (d : Date) : String :=
  "# " ++ zeroPad d.day 2 ++ ". " ++ zeroPad d.month 2 ++ ". " ++ zeroPad (d.year % 100) 2 ++ "."

private def monthNames : List String :=
  ["January","February","March","April","May","June","July","August","September","October","November","December"]

private def weekNames : List String :=
  ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]

private def abbr (s : String) : String := String.ofList (s.toList.take 3)

-- put_time receives a tm with date filled in, but tm_wday and tm_yday both
-- zero. Calendar arithmetic above deliberately does NOT use this convention.
private def printField (c : Char) (d : Date) : String :=
  let mm := zeroPad d.month 2
  let dd := zeroPad d.day 2
  let yy := zeroPad (d.year % 100) 2
  let yyyy := toString d.year
  let mon := (monthNames[d.month - 1]?).getD "?"
  match c with
  | 'y' => yy | 'Y' => yyyy | 'C' => toString (d.year / 100)
  | 'm' => mm | 'd' => dd | 'e' => zeroPad d.day 2 ' '
  | 'b' | 'h' => abbr mon | 'B' => mon
  | 'a' => "Sun" | 'A' => "Sunday" | 'w' => "0" | 'u' => "7"
  | 'j' => "001" | 'U' => "01" | 'W' => "00" | 'V' => "52"
  | 'g' => zeroPad ((d.year + 99) % 100) 2 | 'G' => toString (Int.ofNat d.year - 1)
  | 'D' | 'x' => mm ++ "/" ++ dd ++ "/" ++ yy
  | 'F' => zeroPad d.year 4 ++ "-" ++ mm ++ "-" ++ dd
  | 'H' | 'M' | 'S' => "00" | 'k' => " 0" | 'I' | 'l' => "12"
  | 'p' => "AM" | 'P' => "am"
  | 'R' => "00:00" | 'T' | 'X' => "00:00:00" | 'r' => "12:00:00 AM"
  | 's' => toString ((Int.ofNat (ordinal d) - Int.ofNat (daysBeforeYear 1970)) * 86400)
  | 'c' => "Sun " ++ abbr mon ++ " " ++ zeroPad d.day 2 ' ' ++ " 00:00:00 " ++ yyyy
  | 'Z' | 'z' => "" | '%' => "%"
  | 'n' => "\n" | 't' => "\t"
  | c =>
    let base := "%" ++ String.singleton c
    if c.isDigit then
      String.ofList (List.replicate (c.toNat - '0'.toNat - 2) ' ') ++ base
    else base

private def printModified (m c : Char) (d : Date) : String :=
  let recognized := if m == 'E' then "cCxXyYpPrRTsuZznt%" else "bBhCdegGHIjklmMpPrRsStTuUVwWyZzn%"
  if recognized.toList.contains c then printField c d
  else String.ofList ['%',m,c]

private def printChars (d : Date) : List Char → String
  | [] | ['%'] | ['%','O'] | ['%','E'] => ""
  | '%' :: 'O' :: c :: cs => printModified 'O' c d ++ printChars d cs
  | '%' :: 'E' :: c :: cs => printModified 'E' c d ++ printChars d cs
  | '%' :: c :: cs => printField c d ++ printChars d cs
  | c :: cs => String.singleton c ++ printChars d cs

def format (fmt : String) (d : Date) : String := printChars d fmt.toList

-- Filename selection for encryption is formatted input, not equality with a
-- freshly formatted name. The year-folder and regular-file checks are separate.
-- Keep the raw tm-like components even for February 31 or a partial date.
private structure Parsed where
  year : Nat := 1900
  century : Option Nat := none
  lowYear : Option Nat := none
  month : Option Nat := none
  day : Option Nat := none
  yearDay : Option Nat := none
  week : Option (Bool × Nat) := none -- Monday-start, week index
  weekDay : Option Nat := none

private def Parsed.date (p : Parsed) : Date :=
  let year := match p.century with
    | some c => c * 100 + p.lowYear.getD 0
    | none => p.year
  let first : Date := ⟨year, 1, 1⟩
  let derived := match p.yearDay, p.week, p.weekDay with
    | some j, _, _ => some (addDays first (Int.ofNat (j - 1)))
    | none, some (mon, wk), some wd =>
      let shift := if mon then 6 else 0
      let untilOne := (7 - (weekday first + shift) % 7) % 7
      some (addDays first (Int.ofNat (wk * 7 + untilOne + (wd + shift) % 7) - 7))
    | _, _, _ => none
  match derived with
  | some x => ⟨x.year, p.month.getD x.month, p.day.getD x.day⟩
  | none => ⟨year, p.month.getD 1, p.day.getD 0⟩

private def space (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private inductive Piece where
  | lit (c : Char)
  | conv (c : Char)
  | bad

private def tokenize : List Char → List Piece
  | [] => []
  | ['%'] | ['%', 'E'] | ['%', 'O'] => [.bad]
  | '%' :: 'E' :: c :: cs | '%' :: 'O' :: c :: cs => .conv c :: tokenize cs
  | '%' :: c :: cs => .conv c :: tokenize cs
  | c :: cs => .lit c :: tokenize cs

private def number (input : List Char) (width lo hi : Nat) : Option (Nat × List Char) := do
  let ds := (input.take width).takeWhile Char.isDigit
  if ds.isEmpty then none else
    let n := ds.foldl (fun a c => 10 * a + (c.toNat - '0'.toNat)) 0
    if lo ≤ n && n ≤ hi then some (n, input.drop ds.length) else none

private def common : List Char → List Char → Nat
  | a :: as_, b :: bs_ => if a.toLower == b.toLower then common as_ bs_ + 1 else 0
  | _, _ => 0

private def named (abbreviated : Bool) (input : List Char) :
    List String → Nat → Option (Nat × List Char)
  | [], _ => none
  | x :: xs, i =>
    let n := common x.toList input
    if n == x.length || (abbreviated && n == 3) then some (i, input.drop n)
    else named abbreviated input xs (i + 1)

private abbrev Result := Option (List Char × Parsed)
private abbrev Reader := Char → List Char → Parsed → Result

private def numField (xs : List Char) (p : Parsed) (width lo hi : Nat)
    (set : Nat → Parsed → Parsed := fun _ s => s) : Result := do
  let (n, tail_) ← number xs width lo hi
  return (tail_, set n p)

private def simple : Reader := fun c xs p =>
  match c with
  | 'Y' => numField xs p 4 0 9999 fun n s => {s with year := n, lowYear := none, century := none}
  | 'y' => numField xs p 4 0 9999 fun n s =>
    if n > 99 then {s with year := n, lowYear := none, century := none}
    else {s with year := (if n < 69 then 2000 else 1900) + n, lowYear := some n}
  | 'C' => numField xs p 2 0 99 fun n s => {s with century := some n}
  | 'd' | 'e' =>
    let input := match xs with | c :: cs => if space c then cs else xs | [] => []
    numField input p 2 1 31 fun n s => {s with day := some n}
  | 'm' => numField xs p 2 1 12 fun n s => {s with month := some n}
  | 'j' => numField xs p 3 1 366 fun n s => {s with yearDay := some n}
  | 'w' => numField xs p 1 0 6 fun n s => {s with weekDay := some n}
  | 'U' | 'W' => numField xs p 2 0 53 fun n s => {s with week := some (c == 'W', n)}
  | 'H' => numField xs p 2 0 23 | 'I' => numField xs p 2 1 12
  | 'M' => numField xs p 2 0 59 | 'S' => numField xs p 2 0 60
  | 'b' | 'B' | 'h' => do
    let (i, rest) ← named true xs monthNames 1
    return (rest, {p with month := some i})
  | 'a' | 'A' => do
    let (i, rest) ← named true xs weekNames 0
    return (rest, {p with weekDay := some i})
  | 'p' => (named false xs ["AM","PM"] 0).map fun kv => (kv.2, p)
  | 'Z' =>
    if (xs.head?.map Char.isUpper).getD false then
      (named false xs ["GMT","HST","AST","AKST","PST","MST","CST","EST","CET","IST","EET","JST"] 0).map
        fun kv => (kv.2, p)
    else none
  | '%' => match xs with | '%' :: cs => some (cs, p) | _ => none
  | 't' | 'n' => some (xs.dropWhile space, p)
  | 'c' => some (xs, p) -- empty input expansion in the reference's C locale
  | _ => none

private def readPieces (reader : Reader) (early : Bool) :
    List Piece → List Char → Parsed → Result
  | [], xs, p => some (xs, p)
  | _ :: _, [], _ => none
  | .bad :: _, _, _ => none
  | .lit c :: ps, x :: xs, p =>
    if space c then readPieces reader early ps ((x :: xs).dropWhile space) p
    else if c.toLower == x.toLower then readPieces reader early ps xs p else none
  | .conv c :: ps, x :: xs, p => do
    let (rest, q) ← reader c (x :: xs) p
    -- Finishing a conversion just at EOF stops get_time successfully. Hitting
    -- EOF in a literal, or *before* starting a conversion, is different.
    if early && rest.isEmpty then return ([], q)
    else readPieces reader early ps rest q

private def compound : Reader := fun c xs p =>
  let sub : Option String := match c with
    | 'D' | 'x' => some "%m/%d/%y"
    | 'R' => some "%H:%M"
    | 'T' | 'X' => some "%H:%M:%S"
    | 'r' => some "%I:%M:%S %p"
    | _ => none
  match sub with
  | some f => readPieces simple false (tokenize f.toList) xs p
  | none => simple c xs p

def parse (fmt name : String) : Option Date := do
  let xs := name.toList.dropWhile space
  if xs.isEmpty then none else
    let (rest, p) ← readPieces compound true (tokenize fmt.toList) xs {}
    if rest.isEmpty then some p.date else none

end Caps.Dates
