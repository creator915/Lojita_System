import CapsLog.Types
namespace CapsLog.Filenames

open CapsLog.Types

private def separatorOrNul (c : Char) : Bool :=
  c == '/' || c == '\\' || c.toNat == 0

/-- A nonempty single path component, not the current or parent directory. -/
def isSafeName (s : String) : Bool :=
  !(s.isEmpty || s == "." || s == ".." || s.any separatorOrNul)

private def shortMonths := ["Jan", "Feb", "Mar", "Apr", "May", "Jun",
  "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
private def longMonths := ["January", "February", "March", "April", "May", "June",
  "July", "August", "September", "October", "November", "December"]
private def shortDays := ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
private def longDays := ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]

private inductive Field where
  | year | yy | century | month | day | ordinal | weekday | isoDay
  | weekSun | weekMon | isoWeek | isoYear | isoYY

private def ordinal (d : Date) : Nat := serial d - serial ⟨d.year, 1, 1⟩ + 1

private def isoDay (d : Date) : Nat := (weekday d + 6) % 7 + 1

-- The Thursday in an ISO week determines its week-year.
private def thursday (d : Date) : Date := fromSerial (serial d + 4 - isoDay d)

private def fieldValue (d : Date) : Field → Nat
  | .year => d.year
  | .yy => d.year % 100
  | .century => d.year / 100
  | .month => d.month
  | .day => d.day
  | .ordinal => ordinal d
  | .weekday => weekday d
  | .isoDay => isoDay d
  | .weekSun => (ordinal d - 1 + 7 - weekday d) / 7
  | .weekMon => (ordinal d - 1 + 7 - (isoDay d - 1)) / 7
  | .isoWeek => (ordinal (thursday d) - 1) / 7 + 1
  | .isoYear => (thursday d).year
  | .isoYY => (thursday d).year % 100

private inductive Spelling where
  | digits (width : Nat)
  | spaceDay
  | word (first : Nat) (table : List String)

private inductive Piece where
  | lit (c : Char)
  | field (key : Field) (spelling : Spelling)

private def num (k : Field) (width : Nat) : Piece := .field k (.digits width)

-- Expand to primitive pieces *before* checking path safety or date coverage.
private def directive : Char → Option (List Piece)
  | '%' => some [.lit '%']
  | 'Y' => some [num .year 4]
  | 'y' => some [num .yy 2]
  | 'C' => some [num .century 2]
  | 'm' => some [num .month 2]
  | 'd' => some [num .day 2]
  | 'e' => some [.field .day .spaceDay]
  | 'j' => some [num .ordinal 3]
  | 'b' | 'h' => some [.field .month (.word 1 shortMonths)]
  | 'B' => some [.field .month (.word 1 longMonths)]
  | 'a' => some [.field .weekday (.word 0 shortDays)]
  | 'A' => some [.field .weekday (.word 0 longDays)]
  | 'w' => some [num .weekday 1]
  | 'u' => some [num .isoDay 1]
  | 'U' => some [num .weekSun 2]
  | 'W' => some [num .weekMon 2]
  | 'V' => some [num .isoWeek 2]
  | 'G' => some [num .isoYear 4]
  | 'g' => some [num .isoYY 2]
  | 'F' => some [num .year 4, .lit '-', num .month 2, .lit '-', num .day 2]
  | 'v' => some [.field .day .spaceDay, .lit '-', .field .month (.word 1 shortMonths),
                  .lit '-', num .year 4]
  | 'D' | 'x' => some [num .month 2, .lit '/', num .day 2, .lit '/', num .yy 2]
  | 'n' => some [.lit '\n']
  | 't' => some [.lit '\t']
  | _ => none

private def lexAux : List Char → List Piece → Except String (List Piece)
  | [], acc => .ok acc.reverse
  | ['%'], _ => .error "Incomplete % directive in log filename format"
  | '%' :: c :: cs, acc =>
    match directive c with
    | none => .error ("Unsupported log filename directive: %" ++ String.singleton c)
    | some ps => lexAux cs (ps.reverseAux acc)
  | c :: cs, acc => lexAux cs (.lit c :: acc)

private def compile (fmt : String) : Except String (List Piece) := do
  if fmt.isEmpty || fmt == "." || fmt == ".." then
    throw "Expected a filename, not an empty name or directory"
  let code ← lexAux fmt.toList []
  if code.any (fun | .lit c => separatorOrNul c | .field .. => false) then
    throw "A log filename cannot contain a path separator or NUL"
  return code

-- Only these six fields can contribute to recovering the date. All other
-- fields are constraints on it (e.g. a weekday is not a day of the month).
private structure Parts where
  year : Option Nat := none
  yy : Option Nat := none
  century : Option Nat := none
  month : Option Nat := none
  day : Option Nat := none
  ordinal : Option Nat := none

private def Parts.set (p : Parts) (k : Field) (n : Nat) : Parts :=
  match k with
  | .year => { p with year := some n }
  | .yy => { p with yy := some n }
  | .century => { p with century := some n }
  | .month => { p with month := some n }
  | .day => { p with day := some n }
  | .ordinal => { p with ordinal := some n }
  | _ => p

private def complete (code : List Piece) : Bool :=
  let p := code.foldl (fun (p : Parts) t => match t with
    | .lit _ => p
    | .field k _ => p.set k 0) {}
  (p.year.isSome || p.yy.isSome) && ((p.month.isSome && p.day.isSome) || p.ordinal.isSome)

/-- Check syntax, path safety (including inside composite directives), and
whether the format identifies a calendar date. %y alone has a 100-year window. -/
def checkFormat (fmt : String) : Except String Unit := do
  let code ← compile fmt
  if complete code then return ()
  throw "Expected a year (%Y or %y) and either month/day or day of year (%j)"

/-- The fixed English spellings do not depend on the process locale. -/
private def Spelling.print (v : Nat) : Spelling → String
  | .digits w => padNum w v
  | .spaceDay => if v < 10 then " " ++ toString v else toString v
  | .word first table => table[v - first]?.getD ""

private def render (code : List Piece) (d : Date) : String :=
  code.foldl (fun s t => match t with
    | .lit c => s.push c
    | .field k spelling => s ++ spelling.print (fieldValue d k)) ""

/-- Render a date or safe date fragment; return "" on a bad date, bad
directive, or unsafe filename. Use checkFormat for a reversible log format. -/
def formatDate (fmt : String) (d : Date) : String :=
  match compile fmt with
  | .error _ => ""
  | .ok code =>
    if validDate d then
      let s := render code d
      if isSafeName s then s else ""
    else ""

-- Fixed-width numeric fields allow adjacent directives without backtracking.
private def readDigits : Nat → List Char → Nat → Option (Nat × List Char)
  | 0, cs, n => some (n, cs)
  | _+1, [], _ => none
  | w+1, c :: cs, n =>
    if c.isDigit then readDigits w cs (10 * n + (c.toNat - '0'.toNat)) else none

private def eatPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | x :: xs, c :: cs => if x == c then eatPrefix xs cs else none

private def readWord : List String → Nat → List Char → Option (Nat × List Char)
  | [], _, _ => none
  | w :: ws, n, cs =>
    match eatPrefix w.toList cs with
    | some rest => some (n, rest)
    | none => readWord ws (n + 1) cs

private def Spelling.read : Spelling → List Char → Option (Nat × List Char)
  | .digits w, cs => readDigits w cs 0
  | .spaceDay, ' ' :: cs => readDigits 1 cs 0
  | .spaceDay, cs => readDigits 2 cs 0
  | .word first table, cs => readWord table first cs

private def scan : List Piece → List Char → Parts → Option Parts
  | [], [], p => some p
  | [], _ :: _, _ => none
  | .lit _ :: _, [], _ => none
  | .lit x :: ts, c :: cs, p => if x == c then scan ts cs p else none
  | .field k spelling :: ts, cs, p =>
    match spelling.read cs with
    | some (n, rest) => scan ts rest (p.set k n)
    | none => none

private def Parts.toDate (p : Parts) : Option Date := do
  let y ← match p.year, p.yy, p.century with
    | some y, _, _ => some y
    | none, some yy, some c => some (100 * c + yy)
    | none, some yy, none => some (if yy < 69 then 2000 + yy else 1900 + yy)
    | _, _, _ => none
  if y == 0 || y > 9999 then none
  else match p.ordinal with
    | some j =>
      if j == 0 || j > (if leap y then 366 else 365) then none
      else some (fromSerial (serial ⟨y,1,1⟩ + (j-1)))
    | none => return ⟨y, ← p.month, ← p.day⟩

private def candidate (code : List Piece) (name : String) : Option Date := do
  let p ← scan code name.toList {}
  p.toDate

/-- Recognize exactly a whole canonical filename. Re-rendering the recovered
date checks *all* evidence, including repeated fields, weekdays, and ordinals.
%y without %Y or %C decodes to 1969..2068 (69..99 then 00..68). -/
def parseDate (fmt name : String) : Option Date :=
  match compile fmt with
  | .error _ => none
  | .ok code =>
    if complete code && isSafeName name then
      match candidate code name with
      | none => none
      | some d => if validDate d && render code d == name then some d else none
    else none


/-- On success all path, format, calendar, and filename-roundtrip checks hold. -/
theorem parseDate_sound {fmt name : String} {d : Date} (h : parseDate fmt name = some d) :
    checkFormat fmt = .ok () ∧ isSafeName name = true ∧ validDate d = true ∧
      formatDate fmt d = name := by
  cases hcode : compile fmt with
  | error msg => simp [parseDate, hcode] at h
  | ok code =>
    by_cases hg : (complete code && isSafeName name) = true
    · cases hp : candidate code name with
      | none => simp [parseDate, hcode, hg, hp] at h
      | some x =>
        by_cases hv : (validDate x && (render code x == name)) = true
        · have hx : x = d := by simpa [parseDate, hcode, hg, hp, hv] using h
          subst d
          obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp hg
          obtain ⟨hd, hs⟩ := Bool.and_eq_true_iff.mp hv
          have he : render code x = name := eq_of_beq hs
          refine ⟨?_, hn, hd, ?_⟩
          · unfold checkFormat
            rw [hcode]
            change (if complete code then Except.ok () else .error _) = _
            rw [if_pos hc]
          · simp [formatDate, hcode, hd, he, hn]
        · simp [parseDate, hcode, hg, hp, hv] at h
    · simp [parseDate, hcode, hg] at h

/-- No nonempty result from the formatter can escape a log directory. -/
theorem formatDate_safe {fmt : String} {d : Date} (h : formatDate fmt d ≠ "") :
    isSafeName (formatDate fmt d) = true := by
  cases hcode : compile fmt with
  | error msg => simp [formatDate, hcode] at h
  | ok code =>
    by_cases hd : validDate d = true
    · by_cases hn : isSafeName (render code d) = true
      · simp [formatDate, hcode, hd, hn]
      · simp [formatDate, hcode, hd, hn] at h
    · simp [formatDate, hcode, hd] at h

end CapsLog.Filenames
