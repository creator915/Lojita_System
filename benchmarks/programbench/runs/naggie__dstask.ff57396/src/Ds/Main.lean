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
import Ds.Actions
namespace Ds.Main
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host Ds.Repo Ds.Dates Ds.Yaml Ds.Query Ds.Context Ds.Store Ds.Render Ds.Reports

def validate (q : Query) : Option String := Id.run do
  let noIds := q.ids.isEmpty
  let cmd := q.cmd
  if cmd == "add" && q.summary == "" && q.template == 0 then
    return some "task description or template required"
  if cmd == "log" && q.summary == "" then return some "task description required"
  if cmd == "start" && q.template != 0 then return some "templates not yet supported for start command"
  if cmd == "start" && noIds && q.summary == "" then
    return some "nothing to do -- specify an ID or describe a task"
  if cmd == "modify" && !q.ops then return some "no operations specified"
  if cmd == "next" && !noIds && q.ops then return some "operators not valid when addressing task by ID"
  if (q.ops || !noIds) && cmd == "show-unorganised" then return some "query/context not used for show-unorganised"
  if (q.ops || !noIds) && cmd == "show-projects" then return some "query/context not supported for show-projects"
  if ["open","note","remove"].contains cmd && noIds then return some "no ID(s) specified"
  if ["edit","note","stop","done","open","remove"].contains cmd then
    if q.ops then return some "operators not valid in this context"
    if noIds then return some "no ID(s) specified"
  return none

def process (c : Config) : Job Output := letI := jobMonad; do
  let now := nowStr (← clock)
  let parsed := Query.parse now c.args
  if let .error err := parsed then return fail err
  let .ok q := parsed | return {}
  if let some out := information q.cmd c.args then return out
  if let some err ← setup c.repo then return err
  let state ← readState c
  if let .error e := state then return fail e
  let envCtx := overrideCtx c
  if q.cmd == "context" && c.args.length > 1 && envCtx != "" then
    return fail "setting context not allowed while DSTASK_CONTEXT is set"
  let envArgs := ((envCtx.map (fun ch => if ch.isWhitespace then ' ' else ch)).splitOn " ").filter (· != "")
  let active := if envCtx != "" then Query.parse now envArgs else state
  if let .error e := active then return fail e
  let .ok ctx := active | return {}
  if q.cmd == "context" then return ← contextCmd c q ctx
  if ["git","undo","sync"].contains q.cmd then return ← gitCmd c q.cmd
  if let some err := validate q then return fail err
  let ts ← Store.load c.repo (q.cmd == "show-resolved" || q.cmd == "show-projects")
  if ["add","start","stop","done","remove","open","log","template","note","edit","modify"].contains q.cmd then
    return ← Actions.dispatch c q ctx ts
  return Reports.report c q ctx now ts

def app := launch (config.bind fun c => (process c).bind emit)

end Ds.Main
