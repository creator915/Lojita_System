import Ds.Types
import Ds.Info
import Ds.Dates
namespace Ds.Query
open Ds.Types Ds.Info Ds.Dates

structure Query where
  cmd : String := ""
  ids : List Int := []
  tags : List String := []
  neg : List String := []
  project : String := ""
  exclude : List String := []
  priority : String := ""
  date : String := ""
  dateFilter : String := ""
  template : Int := 0
  summary : String := ""
  note : String := ""
  ignore : Bool := false
  deriving Inhabited, Repr

def alias : String → String
  | "resolve" => "done"
  | "rm" => "remove"
  | "notes" => "note"
  | "show-next" => "next"
  | c => c

def int? (s : String) : Option Int := do
  let n ← (s.dropPrefix "+").toString.toInt?
  guard (n ≥ -9223372036854775808 && n < 9223372036854775808)
  return n

def parseDate (now s : String) (q : Query) : Except String Query := do
  if q.date != "" then throw "Query should only have one due date"
  let spec :: first :: more := s.splitOn ":" | throw ("Invalid due query format: " ++ s ++
    "\nExpected format: due:YYYY-MM-DD, due:MM-DD, due:DD, due:next-monday, due:today, etc.")
  let a := String.intercalate ":" (first :: more)
  let f := if spec == "due" then "" else (spec.drop 4).toString
  unless ["", "on", "in", "after", "before"].contains f do
    throw ("Invalid date filter format: " ++ f ++ "\nValid filters are: after, before, on, in")
  let date ← Dates.due now (if a == "overdue" then "today" else a)
  let date := if date == zeroTime then "" else date
  return {q with date, dateFilter := if a == "overdue" then "before" else f}

def parse (now : String) (args : List String) : Except String Query := do
  let main := args.takeWhile (· != "/")
  let note := String.intercalate " " (args.drop (main.length + 1))
  let cmd := main.find? fun s =>
    commands.contains s.toLower || s == "_completions"
  let words := match cmd with | none => main | some s => main.erase s
  let nums := words.takeWhile fun s => (int? s).isSome
  let mut q : Query := { cmd := alias ((cmd.getD "next").toLower), ids := nums.filterMap int?, note }
  let mut desc := []
  for token in words.drop nums.length do
    let t := token.toLower
    if t == "--" then q := {q with ignore := true}
    else if t.startsWith "-project:" then q := {q with exclude := q.exclude ++ [(t.drop 9).toString]}
    else if t.length > 1 && t.startsWith "-" then q := {q with neg := q.neg ++ [(t.drop 1).toString]}
    else if t.length > 1 && t.startsWith "+" then q := {q with tags := q.tags ++ [(t.drop 1).toString]}
    else if q.project == "" && t.startsWith "project:" then q := {q with project := (t.drop 8).toString}
    else if priorities.contains token && q.priority == "" then q := {q with priority := token}
    else if t.startsWith "template:" then
      q := {q with template := (int? (t.drop 9).toString).getD 0}
    else if t.startsWith "due:" || t.startsWith "due." then q ← parseDate now t q
    else desc := token :: desc
  return { q with summary := String.intercalate " " desc.reverse }

def Query.ops (q : Query) : Bool :=
  !q.tags.isEmpty || !q.neg.isEmpty || !q.exclude.isEmpty ||
    q.project != "" || q.date != "" || q.priority != "" || q.template != 0

def Query.describe (q : Query) : String :=
  String.intercalate " " <| q.ids.map toString ++ q.tags.map ("+" ++ ·) ++ q.neg.map ("-" ++ ·) ++
    (if q.project == "" then [] else ["project:" ++ q.project]) ++ q.exclude.map ("-project:" ++ ·) ++
    (if q.date == "" then [] else ["due" ++ (if q.dateFilter == "" then "" else "." ++ q.dateFilter) ++
      ":" ++ (q.date.take 10).toString]) ++
    (if q.priority == "" then [] else [q.priority]) ++
    (if q.template == 0 then [] else ["template:" ++ toString q.template]) ++
    (if q.summary == "" then [] else ["\"" ++ q.summary ++ "\""])

def Query.applies (q : Query) (t : Task) : Bool :=
  (q.ids.isEmpty || q.ids.contains (Int.ofNat t.id)) &&
  (q.project == "" || q.project == t.project) && !q.exclude.contains t.project &&
  (q.priority == "" || t.priority == q.priority) &&
  q.tags.all t.tags.contains && !q.neg.any t.tags.contains &&
  (q.summary == "" || t.summary.toLower.contains q.summary.toLower || t.notes.toLower.contains q.summary.toLower) &&
  (q.date == "" || (t.due != zeroTime &&
    match q.dateFilter with
    | "after" => instant t.due ≥ instant q.date
    | "before" => instant t.due ≤ instant q.date
    | _ => instant t.due == instant q.date))

def combine (q ctx : Query) : Except String Query := do
  if q.ignore then return q
  let pick := fun (a b : String) => if a == "" then b else a
  let conflict := fun (a b : String) => a != "" && b != "" && a != b
  if conflict q.project ctx.project then throw "Could not apply q2, project conflict"
  if q.priority != "" && ctx.priority != "" then throw "Could not apply q2, priority conflict"
  if conflict q.date ctx.date then throw "Could not apply q2, date filter conflict"
  return { q with
    tags := q.tags ++ ctx.tags
    neg := q.neg ++ ctx.neg
    project := pick q.project ctx.project
    priority := pick q.priority ctx.priority
    date := pick q.date ctx.date
    dateFilter := pick q.dateFilter ctx.dateFilter }

end Ds.Query
