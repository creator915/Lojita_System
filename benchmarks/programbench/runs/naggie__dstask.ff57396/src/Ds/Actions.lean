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
import Ds.Repo
import Ds.Dates
import Ds.Yaml
import Ds.Query
import Ds.Context
import Ds.Store
import Ds.Render
import Ds.Reports
namespace Ds.Actions
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host Ds.Repo Ds.Dates Ds.Yaml Ds.Query Ds.Context Ds.Store Ds.Render Ds.Reports

def lookupId (ts : List Task) (id : Int) := ts.find? (fun t => Int.ofNat t.id == id)
def missing (id : Int) := fail ("no open task with ID " ++ toString id ++ " exists")
def label (t : Task) := toString t.id ++ ": " ++ t.summary

def allowed (src dst : String) : Bool :=
  src == dst || match dst with
    | "paused" => src == "active"
    | "active" => ["pending","paused"].contains src
    | "resolved" => ["pending","active","paused"].contains src
    | "template" => src == "pending"
    | _ => false

def commit (c : Config) (msg : String) : Job Output := letI := jobMonad; do
  printOut ("\n" ++ msg ++ "\n\x1b[38;5;245m")
  let objPath := joinPath c.repo ".git/objects"
  let .ok contents ← run (.ls objPath) | return fail ("error: failed to run git commit: open " ++ objPath ++ ": no such file or directory")
  let addCode ← git c.repo ["add","-A"]
  if addCode != 0 then return fail ("error: failed to add changes: exit status " ++ toString addCode)
  -- A newly initialized repository has only pack/ and info/ under objects/.
  -- Once it has objects, distinguish an unchanged tree from a failed commit.
  if contents.length > 2 then
    if (← git c.repo ["diff-index","--quiet","HEAD","--"]) == 0 then
      printOut "No changes detected\n\x1b[0m"
      return {}
  let code ← git c.repo ["commit","-m",msg]
  if code != 0 then return fail ("error: failed to commit changes: exit status " ++ toString code)
  printOut "\x1b[0m"
  return {}

def save (c : Config) (ts : List Task) (old : Option Task) (t : Task)
    (msg : String) (remove := false) : Job Output := letI := jobMonad; do
  for d in statuses do
    let path := c.repo ++ "/" ++ d
    let r ← mkdir path
    match r with
    | .ok _ | .err .EEXIST => pure ()
    | _ => return fail ("Failed to create directory " ++ path)
  unless remove do
    let .ok _ ← run (.write (taskPath c.repo t) (b (Yaml.encode t)))
      | return fail "Failed to write task"
  if let some before := old then
    if remove || before.status != t.status then
      let .ok _ ← unlink (taskPath c.repo before) | return fail "Failed to remove task"
  let remaining := ts.filter (·.uuid != t.uuid)
  cache c.repo (if remove then remaining else t :: remaining)
  return ← commit c msg

def updateAttrs (t : Task) (q : Query) : Task :=
  let project := if q.project != "" then q.project else if q.exclude.contains t.project then "" else t.project
  let tags := ((t.tags.filter fun s => !q.neg.contains s) ++ q.tags).eraseDups.mergeSort
  {t with
    project, tags, tagsNull := false
    priority := if q.priority != "" then q.priority else t.priority
    due := if q.date != "" then q.date else t.due
    notes := if t.notes.isEmpty then q.note else t.notes ++ "\n" ++ q.note}

def create (c : Config) (q ctx : Query) (ts : List Task) : Job Output := letI := jobMonad; do
  if (q.cmd == "template" || q.template < 0) && q.summary.isEmpty then return {}
  if q.cmd == "add" && ["before","after"].contains q.dateFilter then
    return fail "cannot use date filter with add command"
  if !q.ignore && ["add","log"].contains q.cmd then printOut (contextLine c ctx)
  let cq := combine q ctx
  if let .error e := cq then return fail e
  let .ok f := cq | return {}
  let mut original : Task := {}
  if q.cmd == "add" && q.template > 0 then
    let some base := lookupId ts q.template | return missing q.template
    original := base
  let status := match q.cmd with
    | "start" => "active"
    | "template" => "template"
    | "log" => "resolved"
    | _ => "pending"
  let uuid ← uuid4
  if uuid.length != 36 then return fail "Failed to create UUID"
  let summary := if f.summary == "" then original.summary else f.summary
  let moment ← clock
  let resolved := if status == "resolved" then nowStr moment else zeroTime
  let created := nowStr (← clock)
  let base := updateAttrs original f
  let t := { base with
    id := if status == "resolved" then 0 else freeId ts
    uuid, summary, status, resolved, created
    notes := if status == "resolved" then "" else base.notes }
  let msg := match q.cmd with
    | "log" => "Logged " ++ t.summary
    | "start" => "Added and started " ++ label t
    | "template" => "Created Template " ++ label t
    | _ => "Added " ++ label t
  let result ← save c ts none t msg
  if result.code == 0 && original.id != 0 && original.status != "template" then
    printOut "\nYou've copied an open task!\nTo learn more about creating templates enter 'dstask help template'\n\n"
  return result

def confirm (msg : String) : Job Bool := letI := jobMonad; do
  printErr (msg ++ " [y/n] ")
  let .ok data ← call (.observe (.stream 0 4096 none)) hIo | return false
  let answer := ((str data.data.toList).splitOn "\n").headD ""
  return ["y","yes"].contains answer.trimAscii.toString.toLower

def editor (c : Config) (t : Task) (note : Bool) : Job (Except String Task) := letI := jobMonad; do
  let argv := ((getenv c.env "EDITOR").splitOn " ").filter (· != "")
  let prog :: args := argv | return .error "Failed to run $EDITOR"
  let program := if prog.contains "/" then prog else "/usr/bin/" ++ prog
  let tmp := c.repo ++ "/.git/dstask/" ++ t.uuid ++ (if note then ".md" else ".yml")
  let data := if note then t.notes else Yaml.encode t
  let .ok _ ← run (.write tmp (b data)) | return .error "Failed to run $EDITOR"
  let rc ← spawn program (args ++ [tmp])
  let contents ← run (.read tmp)
  let _ ← unlink tmp
  if rc != 0 then return .error "Failed to run $EDITOR"
  let .ok out := contents | return .error "Failed to read task"
  if note then return .ok {t with notes := str out}
  let .ok edited := Yaml.parse t.uuid t.status (str out) | return .error "Failed to parse task"
  return .ok {edited with id := t.id}

def visit (t : Task) : Job Output := letI := jobMonad; do
  let parts := ((t.summary ++ "\n" ++ t.notes).map fun ch =>
    if ch.isWhitespace || "()<>[]\"".toList.contains ch then ' ' else ch).splitOn " "
  let urls := parts.filter (fun x => x.startsWith "https://" || x.startsWith "http://")
  if urls.isEmpty then return fail ("no URLs found in task " ++ toString t.id)
  for url in urls do
    let rc ← spawn "/usr/bin/xdg-open" [url]
    if rc != 0 then return fail "Failed to open browser"
  return {}

def alter (c : Config) (q : Query) (ts : List Task) (t : Task) : Job Output := letI := jobMonad; do
  if q.cmd == "open" then return ← visit t
  if q.cmd == "note" && !c.tty then
    printOut t.notes
    return {}
  let status := match q.cmd with
    | "start" => "active"
    | "stop" => "paused"
    | "done" => "resolved"
    | "template" => "template"
    | _ => t.status
  unless allowed t.status status do
    return fail ("invalid state transition: " ++ t.status ++ " -> " ++ status)
  let mut newTask := {t with status}
  if q.cmd == "modify" then newTask := updateAttrs t q
  if ["done","start","stop","note"].contains q.cmd && !q.summary.isEmpty then
    newTask := {newTask with notes := if t.notes.isEmpty then q.summary else t.notes ++ "\n" ++ q.summary}
  if q.cmd == "done" then newTask := {newTask with resolved := nowStr (← clock)}
  if q.cmd == "edit" || (q.cmd == "note" && q.summary == "") then
    match ← editor c t (q.cmd == "note") with
    | .ok e => newTask := e
    | .error e => return fail e
  let desc := label newTask
  let msg := match q.cmd with
    | "start" => "Started " ++ desc
    | "stop" => "Stopped " ++ desc
    | "done" => "Resolved " ++ desc
    | "template" => "Changed " ++ desc ++ " to Template"
    | "edit" => "Edited " ++ desc
    | "note" => "Edit note " ++ desc
    | "remove" => "Removed: " ++ desc ++ (if q.summary.isEmpty then "" else "\n\n" ++ q.summary)
    | _ => "Modified " ++ desc
  let result ← save c ts (some t) newTask msg (q.cmd == "remove")
  if q.cmd == "start" && result.code == 0 then printOut (notes newTask)
  return result

def dispatch (c : Config) (q ctx : Query) (ts : List Task) : Job Output := letI := jobMonad; do
  if ["add","log"].contains q.cmd || (q.ids.isEmpty && ["template","start"].contains q.cmd) then
    return ← create c q ctx ts
  let mut ids := q.ids
  if q.cmd == "modify" && ids.isEmpty then
    let targets := ts.filter fun t => visible t && (q.ignore || ctx.applies t)
    ids := targets.map (fun t => Int.ofNat t.id)
    if c.tty then
      let prompt := "no IDs specified. Apply to all " ++ toString ids.length ++ " tasks in current ctx?"
      if !(← confirm prompt) then return fail "Aborted."
  if q.cmd == "remove" then
    for id in ids do
      let some t := lookupId ts id | return missing id
      printOut (label t ++ "\n")
    if c.tty then
      let prompt := "\nThe above " ++ toString ids.length ++ " task(s) will be deleted without checking subtasks. Continue?"
      if !(← confirm prompt) then return fail "Aborted."
  for id in ids do
    let some t := lookupId ts id | return missing id
    let res ← alter c q ts t
    if res.code != 0 then return res
  return {}

end Ds.Actions
