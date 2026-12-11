import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ds.Types
import Ds.Info
import Ds.Host
import Ds.Dates
import Ds.Query
import Ds.Context
import Ds.Render
namespace Ds.Reports
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host Ds.Dates Ds.Query Ds.Context Ds.Render

def visible (t : Task) : Bool :=
  ["pending","active","paused","delegated","deferred"].contains t.status

def ordered (ts : List Task) : List Task :=
  ts.mergeSort fun a b => if a.priority == b.priority then instant a.created ≤ instant b.created else a.priority < b.priority

def projectNames (ts : List Task) :=
  ((ts.map (·.project)).filter (· != "")).eraseDups.mergeSort

def tags (ts : List Task) := (ts.flatMap (·.tags)).eraseDups

def lines (ss : List String) := String.join (ss.map (· ++ "\n"))

def completions (c : Config) (ctx : Query) (ts : List Task) : Output :=
  let words := c.args.drop 2
  let head := words.getLast?.getD ""
  let cmds := if words.any (fun s => commands.contains s && s != "help") then [] else commands
  let ps := projectNames ts |>.flatMap fun s => ["project:" ++ s, "-project:" ++ s]
  let tg := tags (ts.filter fun t => visible t && ctx.applies t)
  let candidates := cmds ++ priorities ++ ps ++ tg.flatMap (fun s => ["+" ++ s, "-" ++ s])
  { out := lines (candidates.filter fun s => s.startsWith head && !words.contains s) }

structure Project where
  name : String
  count : Nat
  resolvedCount : Nat
  active : Bool
  created : String
  resolved : String
  priority : String

def group (ts : List Task) (name : String) : Project :=
  let xs := ts.filter (·.project == name)
  let unresolved := xs.filter (·.status != "resolved")
  { name, count := xs.length
    resolvedCount := xs.length - unresolved.length
    active := xs.any (·.status == "active")
    created := xs.foldl (fun t a => if instant a.created < instant t then a.created else t) "9999-12-31T23:59:59Z"
    resolved := xs.foldl (fun t a => if instant a.resolved > instant t then a.resolved else t) zeroTime
    priority := unresolved.foldl (fun p a => min p a.priority) "P3" }

def projectJson (p : Project) : String :=
  "  {\n    \"name\": " ++ quoted p.name ++
  ",\n    \"taskCount\": " ++ toString p.count ++
  ",\n    \"resolvedCount\": " ++ toString p.resolvedCount ++
  ",\n    \"active\": " ++ toString p.active ++
  ",\n    \"created\": " ++ quoted p.created ++
  ",\n    \"resolved\": " ++ quoted p.resolved ++
  ",\n    \"priority\": " ++ quoted p.priority ++ "\n  }"

def projects (c : Config) (ts : List Task) : Output :=
  let ps := (projectNames ts).map (group ts)
  if c.tty then
    let rows := (ps.filter fun p => p.count > p.resolvedCount).map fun p =>
      let progress := toString p.resolvedCount ++ "/" ++ toString p.count
      ({cells := [p.name, progress, prettyDay p.created], fg := fgColor p.priority p.active} : Row)
    {out := table c.cols ["Name","Progress","Created"] rows}
  else
    {out := if ps.isEmpty then "[]" else "[\n" ++ String.intercalate ",\n" (ps.map projectJson) ++ "\n]"}

def weekNum (s : String) : Nat :=
  let n := Dates.absolute s / 86400
  let thu := n - n % 7 + 3
  let year := ((Dates.fromAbsolute (thu * 86400)).take 4).toString
  let jan := Dates.absolute (year ++ "-01-01") / 86400
  (thu - jan) / 7 + 1

def resolved (d : Display) (tasks : List Task) : String := Id.run do
  let mut out := ""
  let mut wk := 0
  let mut rows := []
  for t in tasks do
    let w := weekNum t.resolved
    if wk != w then
      if !rows.isEmpty then out := out ++ taskTable d rows.reverse true
      wk := w
      rows := []
      out := out ++ "\n\n> Week " ++ toString w ++ ", starting " ++ prettyDay t.resolved ++ "\n\n"
    rows := t :: rows
  if !rows.isEmpty then out := out ++ taskTable d rows.reverse true
  return out ++ toString tasks.length ++ " tasks.\n"

def report (c : Config) (q ctx : Query) (now : String) (ts : List Task) : Output := Id.run do
  if q.cmd == "_completions" then return completions c ctx ts
  if q.cmd == "show-projects" then return projects c ts
  let d : Display := {
    cmd := q.cmd, now, width := c.cols, height := c.rows, tty := c.tty
    context := if q.ignore then "" else contextLine c ctx }
  if q.cmd == "show-unorganised" then
    return render d ts (ordered (ts.filter fun t => visible t && t.project.isEmpty && t.tags.isEmpty))
  let filterQ := if q.cmd == "next" && !q.ids.isEmpty then .ok q else combine q ctx
  match filterQ with
  | .error e => return fail e
  | .ok f =>
    let subset := ts.filter f.applies
    if q.cmd == "show-resolved" then
      let rs := (subset.filter (·.status == "resolved")).mergeSort fun a b => instant a.resolved ≤ instant b.resolved
      let rs := rs.drop (rs.length - 1000)
      return { out := if c.realTTY then resolved d rs else json rs }
    if q.cmd == "show-tags" then return {out := lines (tags (subset.filter visible))}
    let pred := fun (t : Task) => match q.cmd with
      | "show-templates" => t.status == "template"
      | "show-active" => t.status == "active"
      | "show-paused" => t.status == "paused"
      | _ => visible t
    return render d ts (ordered (subset.filter pred))

end Ds.Reports
