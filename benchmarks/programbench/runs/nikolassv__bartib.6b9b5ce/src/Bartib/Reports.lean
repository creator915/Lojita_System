import Bartib.Types
import Bartib.Table
namespace Bartib.Reports
open Bartib.Types

private def paint (sgr s : String) : String :=
  if sgr.isEmpty then s else "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m"

private def fill (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

private def padRight (c : Char) (width : Nat) (s : String) : String :=
  s ++ fill c (width - s.length)

private def amount (nanos : Int) : String := durationString (nanos / 60000000000)

private structure DayRange where
  first : Option Int := none
  last : Option Int := none

private def DayRange.contains (r : DayRange) (day : Int) : Bool :=
  r.first.all (fun a => a ≤ day) && r.last.all (fun b => day ≤ b)

private def between (first last : Int) : DayRange := ⟨some first, some last⟩

private def weekOf (day offset : Int) : DayRange :=
  -- 1970-01-01 is Thursday, three days after Monday.
  let monday := day - (day + 3) % 7 + 7 * offset
  between monday (monday + 6)

private def monthStart (day offset : Int) : Int :=
  let (year, month, _) := civilFromDays day
  let m := Int.ofNat month - 1 + offset
  daysFromCivil (year + m / 12) (m % 12 + 1) 1

private def monthOf (day offset : Int) : DayRange :=
  between (monthStart day offset) (monthStart day (offset + 1) - 1)

private def period (c : Cmd) (today : Int) (exactDate : Option Int) : DayRange :=
  match exactDate with
  | some d => between d d
  | none =>
    if c.flag "today" then between today today
    else if c.flag "yesterday" then between (today - 1) (today - 1)
    else if c.flag "current_week" then weekOf today 0
    else if c.flag "last_week" then weekOf today (-1)
    else {}

private def invalidChars := "input contains invalid characters"
private def tooShort := "premature end of input"
private def outOfRange := "input is out of range"

private def digits (cs : List Char) (width : Nat) : Except String (Nat × List Char) :=
  let cs := cs.dropWhile unicodeWhite
  match cs with
  | [] => .error tooShort
  | c :: _ =>
    if !c.isDigit then .error invalidChars else
    let ds := (cs.take width).takeWhile Char.isDigit
    .ok ((String.ofList ds).toNat?.getD 0, cs.drop ds.length)

private def dash : List Char → Except String (List Char)
  | '-' :: cs => .ok cs
  | [] => .error tooShort
  | _ => .error invalidChars

-- Unlike parseDay, the command-line parser has to retain a reason on failure.
private def inputDay (s : String) : Except String Int := do
  let cs := s.toList.dropWhile unicodeWhite
  let (sign, width, cs) : Int × Nat × List Char := match cs with
    | '-' :: ys => (-1, ys.length, ys)
    | '+' :: ys => (1, ys.length, ys)
    | ys => (1, 4, ys)
  let (yn, cs) ← digits cs width
  let y := sign * Int.ofNat yn
  let cs ← dash cs
  let (m, cs) ← digits cs 2
  if m == 0 || m > 12 then throw outOfRange
  let cs ← dash cs
  let (d, cs) ← digits cs 2
  if d == 0 || d > 31 then throw outOfRange
  if !cs.isEmpty then throw "trailing input"
  let z := daysFromCivil y m d
  if y < -262143 || y > 262142 || civilFromDays z != (y, m, d) then throw outOfRange
  return z

private def dayOption (c : Cmd) (key label : String) : Option Int × String :=
  match c.opt key with
  | none => (none, "")
  | some raw =>
    match inputDay raw with
    | .ok d => (some d, "")
    | .error why => (none, "Can not parse \"" ++ raw ++ "\" as date. Argument for " ++ label ++
        " is ignored (" ++ why ++ ")\n")

private def numberOption (c : Cmd) : Option Nat × String :=
  match c.opt "number" with
  | none => (none, "")
  | some s =>
    let n := parseCount s
    if n.isSome then (n, "")
    else (none, "Can not parse \"" ++ s ++ "\" as number. Argument for -n/--number is ignored\n")

private def roundOpt (c : Cmd) : Option Nat × String := Id.run do
  let some s := c.opt "round" | return (none, "")
  let unit :: rev := s.toList.reverse | return (none, "")
  if unit.toNat ≥ 128 then return (none, "")
  let num := String.ofList rev.reverse
  let magnitude := if num.startsWith "-" || num.startsWith "+" then (num.drop 1).toString else num
  let some n := magnitude.toNat? | return (none, "")
  if n > (if num.startsWith "-" then 9223372036854775808 else 9223372036854775807) then return (none, "")
  match unit with
  | 'm' => return (some n, "")
  | 'h' => return (some (n * 60), "")
  | _ => return (none, "Can not parse \"" ++ s ++ "\" as duration. Argument for --round is ignored\n")

-- Some malformed duration values are fatal in the pinned command. Return its
-- CLI diagnostic as data: the Lean implementation never indexes outside a string.
def earlyError (c : Cmd) : Option (Nat → String) := do
  let raw ← c.opt "round"
  let n := raw.utf8ByteSize
  let unit := raw.toList.getLast?.getD ' '
  let strLoc := "/rustc/ded5c06cf21d2b93bffd5d884aa6e96934ee4234/library/core/src/str/mod.rs:833:21"
  let chronoLoc := "/usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.42/src/lib.rs:712:17"
  let (loc, reason) ← if raw.isEmpty then some (strLoc, "byte index 18446744073709551615 is out of bounds of ``")
    else if unit.toNat ≥ 128 then
      let start := n - (String.singleton unit).utf8ByteSize
      some (strLoc, "byte index " ++ toString (n-1) ++ " is not a char boundary; it is inside '" ++
        String.singleton unit ++ "' (bytes " ++ toString start ++ ".." ++ toString n ++ ") of `" ++ raw ++ "`")
    else if ((roundOpt c).1.getD 0) > 153722867280912 then
      some (chronoLoc, "TimeDelta::" ++ (if unit == 'h' then "hours" else "minutes") ++ " out of bounds")
    else none
  return fun pid => "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ loc ++ ":\n" ++ reason ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private def rounded (step : Option Nat) (t : Stamp) (leap : Bool) : Stamp :=
  match step with
  | none => t
  | some 0 => 0
  | some n =>
    let k := Int.ofNat n
    let secs := t * 60 + (if leap then 59 else 0)
    let r := (Int.ofNat secs.natAbs + k * 30) / (k * 60) * k
    if secs < 0 then -r else r

private def fraction (c : Cmd) : Int :=
  Int.ofNat (((c.opt "_subsecond").bind String.toNat?).getD 0)

private structure Timed where
  act : Activity
  nanos : Int

-- Keep signed nanoseconds through all sums. Negative intervals offset positive
-- ones, and seconds from separate unfinished activities can add to a minute.
private def measure (step : Option Nat) (now : Stamp) (second subsecond : Int) (a : Activity) : Timed :=
  let a := { a with
    start := rounded step a.start a.startLeap
    stop := a.stop.map (fun t => rounded step t a.stopLeap)
    startLeap := step.isNone && a.startLeap
    stopLeap := step.isNone && a.stopLeap }
  ⟨a, a.elapsed now second * 1000000000 + (if a.stop.isNone then subsecond else 0)⟩

private def byProject (c : Cmd) (as : List Activity) : List Activity :=
  match c.opt "project" with
  | some p => as.filter fun a => a.project == p
  | none => as

private structure Selection where
  entries : List Timed
  singleDay : Bool
  messages : String

private def selectEntries (c : Cmd) (as : List Activity) (now : Stamp) : Selection := Id.run do
  let (limit, nmsg) := numberOption c
  let (date, dmsg) := dayOption c "date" "-d/--date"
  let (lower, lmsg) := dayOption c "from" "--from"
  let (upper, umsg) := dayOption c "to" "--to"
  let p := period c (now / 1440) date
  let bounds : DayRange := ⟨lower, upper⟩
  let timed := (byProject c as).map (measure (roundOpt c).1 now c.second (fraction c))
  let selected := timed.filter fun t =>
    let day := t.act.start / 1440
    p.contains day && bounds.contains day
  let ordered := selected.mergeSort (fun a b => a.act.startKey ≤ b.act.startKey)
  let limited := match limit with
    | none => ordered
    | some n => ordered.drop (ordered.length - n)
  return ⟨limited, p.first.isSome && p.first == p.last, nmsg ++ dmsg ++ lmsg ++ umsg ++ (roundOpt c).2⟩

-- Gather adjacent equal keys after sorting while preserving order within each run.
private def runsBy {α κ : Type} [BEq κ] (key : α → κ) (xs : List α) : List (κ × List α) :=
  xs.foldr (fun x groups =>
    let k := key x
    match groups with
    | [] => [(k, [x])]
    | (k', ys) :: gs =>
      if k == k' then (k', x :: ys) :: gs else (k, [x]) :: groups) []

private structure TableRow where
  day : Int
  nanos : Int
  style : String
  cells : List String

private def tableRow (includeDate : Bool) (t : Timed) : TableRow :=
  let a := t.act
  let d := a.start / 1440
  let (stop, style) := match a.stop with
    | none => ("-", "32")
    | some z =>
      if z / 1440 == d then (timeString z, "") else (stampString z, "33")
  ⟨d, t.nanos, style,
    [if includeDate then stampString a.start else timeString a.start,
     stop, a.desc, a.project, amount t.nanos]⟩

private def listOutput (c : Cmd) (sel : Selection) : String := Id.run do
  if sel.entries.isEmpty then return "No activity to display\n"
  let flat := c.flag "no_grouping"
  let rows := sel.entries.map (tableRow (flat && !sel.singleDay))
  let names := ["Started", "Stopped", "Description", "Project", "Duration"]
  let widths := rows.foldl (fun ws r => List.zipWith (fun w (s : String) => max w s.length) ws r.cells)
    (names.map String.length)
  let printRows := fun (rs : List TableRow) =>
    String.join (rs.map fun r => Bartib.Table.line widths r.style r.cells)
  let body := if flat || sel.singleDay then printRows rows else
    String.join ((runsBy TableRow.day rows).map fun (day, rs) =>
      let secs := rs.foldl (fun n r => n + r.nanos) (0 : Int)
      "\n" ++ paint "1" (dateString (day * 1440) ++ "\t" ++ amount secs) ++ "\n" ++ printRows rs)
  return "\n" ++ Bartib.Table.line widths "4" names ++ body ++ "\n"

private def sumNanos (xs : List Timed) : Int :=
  xs.foldl (fun sec t => sec + t.nanos) 0

private structure ReportLine where
  label : String
  value : String
  heading : Bool

private def reportOutput (xs : List Timed) : String := Id.run do
  let sorted := xs.mergeSort fun a b =>
    if a.act.project == b.act.project then a.act.desc ≤ b.act.desc else a.act.project < b.act.project
  let sections : List ReportLine := (runsBy (fun t : Timed => t.act.project) sorted).flatMap fun (p, ts) =>
    let details := (runsBy (fun t : Timed => t.act.desc) ts).map fun (d, group) =>
      ReportLine.mk ("    " ++ d) (amount (sumNanos group)) false
    ReportLine.mk p (amount (sumNanos ts)) true :: details
  let lines := sections ++ [⟨"Total", amount (sumNanos xs), true⟩]
  let nameWidth := sections.foldl (fun w l => max w l.label.length) 0
  let durWidth := lines.foldl (fun w l => max w l.value.length) 0
  let table := sections.map fun l =>
    let s := Bartib.Table.reportLabel nameWidth l.heading l.label ++ " " ++ fill ' ' (durWidth - l.value.length) ++ l.value
    if l.heading then "\n" ++ paint "1" s ++ "\n" else s ++ "\n"
  return String.join table ++ "\n" ++ paint "1" (padRight '.' nameWidth "Total" ++ " " ++ amount (sumNanos xs)) ++ "\n\n"

private def statusOutput (c : Cmd) (as : List Activity) (now : Stamp) : String := Id.run do
  let xs := (byProject c as).map (measure (roundOpt c).1 now c.second (fraction c))
  let scope := match c.opt "project" with
    | none => paint "3" " Status for " ++ paint "1" "ALL" ++ paint "3" " projects "
    | some p => paint "3" " Status for project: " ++ paint "1" p
  let title := paint "2" "\n =======" ++ scope ++ paint "2" " ======= \n"
  let latest := (xs.mergeSort (fun a b => a.act.startKey ≤ b.act.startKey)).find? (fun t => t.act.stop.isNone)
  let active := match latest with
    | none => paint "1" " NO Activity\n\n"
    | some t => paint "1;32" t.act.desc ++ paint "2;3" " on " ++ paint "3" t.act.project ++
                paint "2" " ...... " ++ paint "1" (amount t.nanos) ++ paint "2" "\n\n"
  let today := now / 1440
  let periods := [("Today", between today today), ("Current week", weekOf today 0),
                  ("Current month", monthOf today 0)]
  let stats := periods.map fun (label, r) =>
    let secs := xs.foldl (fun n t =>
      if t.act.start / 1440 ≤ today && r.contains (t.act.start / 1440) then n + t.nanos else n) 0
    paint "3" " " ++ paint "2;3" (" " ++ padRight '.' 30 label ++ " ") ++
      paint "1" (amount secs) ++ paint "3" "\n"
  return title ++ paint "2;3" "\n  NOW: " ++ active ++ String.join stats ++ "\n"

def argNotes (c : Cmd) (now : Stamp) : String :=
  (selectEntries c [] now).messages

/-- Render one read-only view of the parsed log using the supplied local clock. -/
def run (c : Cmd) (log : Log) (now : Stamp) : Result := Id.run do
  match c.name with
  | "status" => return success (log.warnings ++ statusOutput c log.acts now)
  | "list" | "report" =>
    let sel := selectEntries c log.acts now
    let view := if c.name == "list" then listOutput c sel else reportOutput sel.entries
    return success (sel.messages ++ log.warnings ++ view)
  | _ => return failure ("Unknown report command: " ++ c.name ++ "\n")

end Bartib.Reports
