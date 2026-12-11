import Cheat.Types
import Cheat.Args
import Cheat.Static
import Cheat.Pager
import Cheat.Query
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.Commands
open LojitaCtx.Posix Cheat.Types Cheat.Args

inductive Command where
  | configPath | directories | edit | listSheets | tags | update | search | remove | view | usage
  deriving DecidableEq

def choose (p : Parsed) : Command :=
  let o := p.opts
  if o.conf then .configPath
  else if o.dirs then .directories
  else if p.set.contains "edit" then .edit
  else if o.list || o.brief then .listSheets
  else if o.tags then .tags
  else if o.update then .update
  else if p.set.contains "search" then .search
  else if p.set.contains "rm" then .remove
  else if !o.args.isEmpty then .view
  else if o.tag != "" then .listSheets else .usage

def directories (paths : List PathSpec) : Reply :=
  okMsg (Query.table (String.join (paths.map fun p => p.name ++ ":\t" ++ p.path ++ "\n")))
def basicNameError (s : String) : Option Reply :=
  let base := ((s.splitOn "/").filter (· != "")).getLastD ""
  let message := if s.isEmpty then "cannot be empty"
    else if s.contains ".." then "cannot contain '..'"
    else if s.startsWith "/" then "cannot be an absolute path"
    else if s.startsWith "~" then "cannot start with '~'"
    else if base.startsWith "." then "cannot start with '.' (hidden files are not supported)" else ""
  if message == "" then none else some (failMsg ("invalid cheatsheet name: cheatsheet name " ++ message))

structure Services where
  scan : List PathSpec → Act (Except Reply (List Sheet))
  modify : Env → Config → Opts → List Sheet → Act Reply
  render : Config → Opts → List Sheet → Act Reply

def run (svc : Services) (env : Env) (p : Parsed) (cfg : Config) : Act Reply := do
  let o := p.opts
  let paths := if p.set.contains "path" then cfg.paths.filter (fun x => x.name == o.path) else cfg.paths
  if paths.isEmpty && p.set.contains "path" then
    return failMsg ("invalid option --path: cheatpath does not exist: " ++ o.path)
  let cmd := choose p
  match cmd with
  | .configPath => return okMsg (cfg.file ++ "\n")
  | .directories => return ← Pager.send env cfg.pager (directories paths)
  | .usage => return okMsg Static.help
  | .update => return ← svc.modify env cfg {o with edit := "", rm := ""} []
  | _ => pure ()
  if cmd == .edit || cmd == .remove then
    if let some r := basicNameError (if cmd == .edit then o.edit else o.rm) then return r
  match ← svc.scan paths with
  | .error r => return r
  | .ok loaded =>
    let sheets := if o.tag.isEmpty && p.set.contains "tag" && cmd != .tags then [] else loaded
    if cmd == .edit || cmd == .remove then return ← svc.modify env cfg o sheets
    let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
    let colors := o.colorize || (cfg.colorize && match tty with | .ok x => x | _ => false)
    let effective := {o with
      colorize := colors
      list := cmd == .listSheets
      search := if cmd == .search && o.search == "" then "(?:)" else o.search}
    let r ← svc.render {cfg with colorize := colors} effective sheets
    Pager.send env cfg.pager r

end Cheat.Commands
