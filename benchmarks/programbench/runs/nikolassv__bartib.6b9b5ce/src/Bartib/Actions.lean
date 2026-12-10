import Bartib.Types
import Bartib.SanityOrder
import Std.Data.HashSet.Basic
namespace Bartib.Actions

open Bartib.Types

private def invalidTime := "input contains invalid characters"
private def shortTime := "premature end of input"
private def rangeTime := "input is out of range"

/-- Read a one- or two-digit clock field, leaving delimiters and excess input for the caller. -/
private def clockField (input : List Char) : Except String (Nat × List Char) :=
  match input.dropWhile unicodeWhite with
  | [] => .error shortTime
  | a :: rest =>
    if !a.isDigit then .error invalidTime else
    let n := a.toNat - '0'.toNat
    match rest with
    | b :: tail =>
      if b.isDigit then .ok (10 * n + (b.toNat - '0'.toNat), tail) else .ok (n, rest)
    | [] => .ok (n, [])

private def parseClock (s : String) : Except String Nat := do
  let (h, sep) ← clockField s.toList
  if h ≥ 24 then throw rangeTime
  let (m, tail) ← match sep with
    | ':' :: rest => clockField rest
    | [] => .error shortTime
    | _ => .error invalidTime
  if m ≥ 60 then throw rangeTime
  if !tail.isEmpty then throw "trailing input"
  return h * 60 + m

private def timeArg (c : Cmd) (now : Stamp) : Option Stamp × String :=
  match c.opt "time" with
  | none => (none, "")
  | some s =>
    match parseClock s with
    | .ok m => (some ((now / 1440) * 1440 + Int.ofNat m), "")
    | .error why => (none, "Can not parse \"" ++ s ++
        "\" as time. Argument for -t/--time is ignored (" ++ why ++ ")\n")

private def numberArg (c : Cmd) : Nat × String :=
  match c.opt "number" <|> c.pos.head? with
  | none => (0, "")
  | some s =>
    match parseCount s with
    | some n => (n, "")
    | none => (0, "Can not parse \"" ++ s ++ "\" as number. Argument for -n/--number is ignored\n")

private def quoteField (s : String) : String := (s.replace "\\" "\\\\").replace "|" "\\|"

private def renderActivity (a : Activity) : String :=
  stampString a.start ++ (match a.stop with
    | some t => " - " ++ stampString t
    | none => "") ++ " | " ++ quoteField a.project ++ " | " ++ quoteField a.desc

private def label (a : Activity) : String :=
  "\"" ++ a.desc ++ "\" (" ++ a.project ++ ")"

private def startedAt (a : Activity) : String :=
  label a ++ " started at " ++ stampString a.start

private inductive RunningEdit where
  | closeAt (t : Stamp)
  | cancel
  | change (project desc : Option String) (time : Option Stamp)

/-- A missing replacement deletes the line. Unedited records retain the supplied raw text. -/
private def editRow (op : RunningEdit) (a : Activity) (raw : String) : Option String × String :=
  if a.stop.isSome then (some raw, "") else
  match op with
  | .closeAt t =>
    (some (renderActivity {a with stop := some t}), "Stopped activity: " ++ startedAt a ++
      " (" ++ durationString ((a.elapsed t) / 60) ++ ")\n")
  | .cancel => (none, "Canceled activity: " ++ startedAt a ++ "\n")
  | .change project desc time =>
    if project.isNone && desc.isNone && time.isNone then (some raw, "") else
    let changed := {a with
      project := project.getD a.project, desc := desc.getD a.desc, start := time.getD a.start,
      startLeap := time.isNone && a.startLeap}
    (some (renderActivity changed), "Changed activity: " ++ startedAt changed ++ "\n")

/-- Merge the file-ordered activity cursor with the physical lines, counting from one.
Every surviving line gets a terminator; issues and other unedited lines are not re-rendered. -/
private def mutate (log : Log) (op : RunningEdit) (notices : String)
    (appended : Option Activity := none) : Result :=
  let rec walk : List String → List Activity → Nat → String → String → String × String
    | [], _, _, out, data => (out, data)
    | raw :: rows, pending, n, out, data =>
      let (pending', row, msg) := match pending with
        | a :: more =>
          if a.line == n then
            let (row, msg) := editRow op a raw
            (more, row, msg)
          else (pending, some raw, "")
        | [] => ([], some raw, "")
      let data' := match row with
        | none => data
        | some s => data ++ s ++ "\n"
      walk rows pending' (n + 1) (out ++ msg) data'
  let (out, data) := walk log.lines log.acts 1 notices ""
  match appended with
  | none => {out, write? := some data}
  | some a =>
    {out := out ++ "Started activity: " ++ label a ++ " at " ++ stampString a.start ++ "\n",
     write? := some (data ++ renderActivity a ++ "\n")}

private def startAt (log : Log) (t : Stamp) (project desc notices : String) : Result :=
  mutate log (.closeAt t) notices (some {
    start := t, stop := none, project, desc, line := log.lines.length + 1})

/-- Take the newest occurrence of each (project, description) pair. -/
private def recentDistinct (acts : List Activity) : List Activity := Id.run do
  let mut seen : Std.HashSet (String × String) := {}
  let mut rev : List Activity := []
  for a in (acts.mergeSort (fun x y => decide (x.startKey ≤ y.startKey))).reverse do
    let key := (a.project, a.desc)
    unless seen.contains key do
      seen := seen.insert key
      rev := a :: rev
  return rev.reverse

private def continueAt (c : Cmd) (log : Log) (t : Stamp) (timeWarning : String) : Result :=
  let (n, numberWarning) := numberArg c
  let notices := timeWarning ++ numberWarning ++ log.warnings
  match recentDistinct log.acts with
  | [] => {out := notices, err := "Error: No activity has been started before.\n", code := 1}
  | first :: rest =>
    let lastIndex := rest.length
    if n > lastIndex + 1 then
      {out := notices, err := "Error: Less than " ++ toString n ++
        " distinct activities have been logged yet\n", code := 1}
    else
      -- Indices are zero based, but the count itself is still accepted and selects the last.
      let a := ((first :: rest)[min n lastIndex]?).getD first
      startAt log t ((c.opt "project").getD a.project) ((c.opt "description").getD a.desc) notices

private def checkLog (log : Log) : Result :=
  if log.issues.isEmpty then success "All lines in the file have been successfully parsed as activities.\n"
  else
    success ("Found " ++ toString log.issues.length ++ " line(s) with parsing errors\n" ++
      String.join (log.issues.map fun i => "\n" ++ i.raw ++ "\n  -> " ++ i.reason ++
        " (Line: " ++ toString i.line ++ ")\n"))

/-- Only a completed record has an end that can overlap a subsequent start.
Carry the greatest such end so an intervening short record cannot hide a longer interval. -/
private def overlappingLines (acts : List Activity) : Std.HashSet Nat := Id.run do
  let mut latest : Option Stamp := none
  let mut flagged : Std.HashSet Nat := {}
  for a in acts do
    if let some t := latest then
      if a.startKey < t then flagged := flagged.insert a.line
    if let some t := a.stopKey then
      latest := some (max (latest.getD t) t)
  return flagged

private def sanityDetail (a : Activity) : String :=
  a.desc ++ " (Started: " ++ stampString a.start ++ ", Ended: " ++
    (a.stop.map stampString).getD "--" ++ ", Line: " ++ toString a.line ++ ")\n\n"

private def sanity (log : Log) (now : Stamp) : Result :=
  let chronological := Bartib.SanityOrder.chronological log.acts
  let overlaps := overlappingLines chronological
  let report := String.join (chronological.map fun a =>
    let negative := a.elapsed now < 0
    let overlap := overlaps.contains a.line
    (if negative then "Activity has negative duration\n" else "") ++
    (if overlap then "Activity started before another activity ended\n" else "") ++
    (if negative || overlap then sanityDetail a else ""))
  success (if report.isEmpty then "No unusual activities.\n" else report)

def argNotes (c : Cmd) (now : Stamp) : String :=
  let t := (timeArg c now).2
  if c.name == "continue" then t ++ (numberArg c).2 else t

def run (c : Cmd) (log : Log) (now : Stamp) : Result :=
  let (givenTime, warning) := timeArg c now
  let t := givenTime.getD now
  match c.name with
  | "start" => startAt log t ((c.opt "project").getD "") ((c.opt "description").getD "") warning
  | "stop" => mutate log (.closeAt t) warning
  | "cancel" => mutate log .cancel ""
  | "change" => mutate log (.change (c.opt "project") (c.opt "description") givenTime) warning
  | "continue" => continueAt c log t warning
  | "check" => checkLog log
  | "sanity" => sanity log now
  | _ => failure ("Error: Unknown command: " ++ c.name ++ "\n")

end Bartib.Actions
