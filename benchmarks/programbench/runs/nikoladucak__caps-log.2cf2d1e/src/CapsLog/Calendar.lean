import CapsLog.Types
namespace CapsLog.Calendar

open CapsLog.Types

def isLeapYear (y : Nat) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

def valid (d : Date) : Bool :=
  0 < d.year && 0 < d.day && d.day ≤ daysInMonth d.year d.month

private def beforeYear (y : Nat) : Nat :=
  let n := y - 1
  365*n + n/4 - n/100 + n/400

private def beforeMonth (y m : Nat) : Nat :=
  let normal := ([0,31,59,90,120,151,181,212,243,273,304,334] : List Nat)[m-1]?.getD 0
  normal + (if m > 2 && isLeapYear y then 1 else 0)

/-- Zero-based from Gregorian 0001-01-01 (a Monday). -/
def ordinal (d : Date) : Nat :=
  beforeYear d.year + beforeMonth d.year d.month + (d.day - 1)

private def monthAt (y k : Nat) : Date :=
  let m := ((List.range 12).find? fun i => k < beforeMonth y (i+1) + daysInMonth y (i+1)).getD 11 + 1
  ⟨y, m, k - beforeMonth y m + 1⟩

/-- Decompose whole 400-, 100-, 4- and 1-year periods. The caps keep the
    final leap day of a period in its last year. -/
def fromOrdinal (n : Nat) : Date :=
  let a := n / 146097
  let r := n % 146097
  let b := min 3 (r / 36524)
  let r := r - b * 36524
  let c := r / 1461
  let r := r % 1461
  let e := min 3 (r / 365)
  monthAt (a*400 + b*100 + c*4 + e + 1) (r - e*365)

def dateFromDays (daysSince1970 : Nat) : Date :=
  fromOrdinal (beforeYear 1970 + daysSince1970)

/-- Sunday = 0, ... , Saturday = 6. -/
def weekday (d : Date) : Nat := (ordinal d + 1) % 7

def moveDays (d : Date) (forward : Bool) (count : Nat) : Date :=
  fromOrdinal (if forward then ordinal d + count else ordinal d - count)

def changeYear (d : Date) (y : Nat) : Date :=
  let y := max 1 y
  ⟨y, d.month, min d.day (daysInMonth y d.month)⟩

def monthNames : List String :=
  ["January","February","March","April","May","June","July","August","September","October","November","December"]

def weekNames : List String :=
  ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]

def monthName (m : Nat) := monthNames[m-1]?.getD ""
def shortName (s : String) := String.ofList (s.toList.take 3)

private def isoStart (y : Nat) : Nat :=
  let fourth := beforeYear y + 3
  fourth - fourth % 7

private def isoYear (d : Date) : Nat :=
  let n := ordinal d
  if n < isoStart d.year then d.year - 1
  else if isoStart (d.year + 1) ≤ n then d.year + 1 else d.year

private inductive Part where
  | lit (c : Char)
  | field (c flag : Char)

private def expand (c flag : Char) : List Part :=
  let f := fun c => Part.field c flag
  match c with
  | '%' => [.lit '%']
  | 't' => [.lit '\t']
  | 'n' => [.lit '\n']
  | 'F' => [f 'Y', .lit '-', f 'm', .lit '-', f 'd']
  | 'D' | 'x' => [f 'm', .lit '/', f 'd', .lit '/', f 'y']
  | 'h' => [f 'b']
  | _ => [f c]

private def tokenize : List Char → List Part
  | '%' :: '-' :: c :: cs => expand c '-' ++ tokenize cs
  | '%' :: '_' :: c :: cs => expand c '_' ++ tokenize cs
  | '%' :: '0' :: c :: cs => expand c '0' ++ tokenize cs
  | '%' :: 'E' :: c :: cs => expand c ' ' ++ tokenize cs
  | '%' :: 'O' :: c :: cs => expand c ' ' ++ tokenize cs
  | '%' :: c :: cs => expand c ' ' ++ tokenize cs
  | c :: cs => .lit c :: tokenize cs
  | [] => []

private def numberWidth : Char → Nat
  | 'Y' | 'G' => 4
  | 'C' | 'y' | 'g' | 'm' | 'd' | 'e' | 'W' | 'U' | 'V' => 2
  | 'j' => 3
  | 'u' | 'w' => 1
  | _ => 0

private def number (d : Date) : Char → Nat
  | 'Y' => d.year
  | 'C' => d.year / 100
  | 'y' => d.year % 100
  | 'm' => d.month
  | 'd' | 'e' => d.day
  | 'j' => beforeMonth d.year d.month + d.day
  | 'w' => weekday d
  | 'u' => ordinal d % 7 + 1
  | 'U' => (beforeMonth d.year d.month + d.day + 6 - weekday d) / 7
  | 'W' => (beforeMonth d.year d.month + d.day + 6 - ordinal d % 7) / 7
  | 'G' => isoYear d
  | 'g' => isoYear d % 100
  | 'V' => (ordinal d - isoStart (isoYear d)) / 7 + 1
  | _ => 0

private def printPart (d : Date) : Part → String
  | .lit c => String.singleton c
  | .field c flag =>
    match c with
    | 'A' => weekNames[weekday d]?.getD ""
    | 'a' => shortName (weekNames[weekday d]?.getD "")
    | 'B' => monthName d.month
    | 'b' => shortName (monthName d.month)
    | _ =>
      let w := numberWidth c
      let s := toString (number d c)
      let pad := if flag == '_' || (flag == ' ' && c == 'e') then ' ' else '0'
      if w == 0 then "%" ++ String.singleton c
      else if flag == '-' then s
      else String.ofList (List.replicate (w - s.length) pad) ++ s

def formatDate (fmt : String) (d : Date) : String :=
  String.join ((tokenize fmt.toList).map (printPart d))

private abbrev Fields := List (Char × Nat)

private def value (fs : Fields) (key : Char) : Option Nat :=
  (fs.find? fun p => p.1 == key).map Prod.snd

private def pivot (yy : Nat) := (if yy ≤ 68 then 2000 else 1900) + yy

private def finish (fs : Fields) : Option Date := do
  let get := value fs
  let y := get 'Y' <|> ((get 'y').map (fun yy => ((get 'C').map (fun k => 100*k+yy)).getD (pivot yy)))
  let iy := get 'G' <|> ((get 'g').map pivot)
  let wd := get 'w' <|> ((get 'u').map (· % 7))
  let d ← match y, get 'm', get 'd' with
    | some year, some month, some day => some (⟨year,month,day⟩ : Date)
    | _, _, _ =>
      match y, get 'j' with
      | some year, some j => some (fromOrdinal (beforeYear year + j - 1))
      | _, _ =>
        match iy, get 'V', wd with
        | some year, some w, some k => some (fromOrdinal (isoStart year + (w-1)*7 + (k+6)%7))
        | _, _, _ => do
          let year ← y
          let k ← wd
          let sun := (get 'U').isSome
          let w ← get 'U' <|> get 'W'
          let jan := beforeYear year
          let first := (jan + (if sun then 1 else 0)) % 7
          let day := if sun then k else (k + 6) % 7
          some (fromOrdinal (jan + 7*w + day - first - (if first == 0 then 7 else 0)))
  if valid d then some d else none

private def choices (c flag : Char) (cs : List Char) : List (Char × Nat × List Char) := Id.run do
  if ['A','a','B','b'].contains c then
    let months := c == 'B' || c == 'b'
    let names := if months then monthNames else weekNames
    return (List.range names.length).filterMap fun i =>
      let s := names[i]?.getD ""
      let word := if c == 'a' || c == 'b' then shortName s else s
      if cs.take word.length == word.toList then
        some ((if months then 'm' else 'w'), (if months then i+1 else i), cs.drop word.length)
      else none
  let w := numberWidth c
  if w == 0 then return []
  let maxLen := if ['Y','G','C'].contains c then
    (cs.takeWhile (fun ch => ch == ' ' || ch.isDigit)).length else min cs.length w
  let minLen := if flag == '-' then 1 else w
  let key := if c == 'e' then 'd' else c
  return (List.range (maxLen+1-minLen)).filterMap fun offset => do
    let len := minLen + offset
    let tok := String.ofList ((cs.take len).dropWhile (· == ' '))
    let n ← tok.toNat?
    some (key, n, cs.drop len)

private def scan (check : Date → Bool) : List Part → List Char → Fields → Option Date
  | [], [], fs => (finish fs).filter check
  | [], _::_, _ => none
  | .lit c :: ps, x :: xs, fs => if c == x then scan check ps xs fs else none
  | .lit _ :: _, [], _ => none
  | .field c f :: ps, cs, fs =>
    (choices c f cs).findSome? fun (key,n,rest) => scan check ps rest ((key,n) :: fs)

/-- Match a complete filename, not a prefix. The final print check enforces
    padding, literal separators and any redundant date/weekday fields. -/
def parseDate (fmt name : String) : Option Date :=
  let ps := tokenize fmt.toList
  scan (fun d => String.join (ps.map (printPart d)) == name) ps name.toList []

end CapsLog.Calendar
