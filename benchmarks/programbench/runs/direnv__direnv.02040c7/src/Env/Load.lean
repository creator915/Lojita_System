import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Dump
import Env.Rc
import Env.Script
import Env.Proc
namespace Env.Load
open LojitaCtx.Posix Env.Types
open Env.Config

open Env.Dump Env.Rc

structure Outcome where
  vars : Vars
  error : Option String := none
  shellVars : Vars := []

def shellKeys := ["PWD","OLDPWD","SHLVL","_","PS1","DIRENV_IN_ENVRC","BASHOPTS","SHELLOPTS"]

def resetShell (base env : Vars) :=
  setVars env (shellKeys.map (fun k => (k,lookup base k)))

def load (c : Context) (base : Vars) (rc : RC) : Sys Outcome := do
  let mut ws := rc.watches
  let mut vars := base
  let mut err := none
  let mut shell := []
  if rc.allowed == 1 then
    err := some (rc.path ++ " is blocked. Run `direnv allow` to approve its content")
  else if rc.allowed == 0 then
    if (← Proc.resolve base c.cwd c.bash).isNone then
      err := some ("fork/exec " ++ c.bash ++ ": no such file or directory")
    else
      let shlvl := toString (((getv base "SHLVL").toNat?.getD 0)+1)
      let sh : Vars := [("SHLVL",shlvl),("_",c.self),("PWD",c.cwd),("DIRENV_IN_ENVRC","1")]
      let initial := put (setVars base (changes sh)) "DIRENV_WATCHES" (watches ws)
      let frame ← Script.runFile c rc initial
      let code := frame.stop.getD 0
      if code != 0 then err := some ("exit status " ++ toString code)
      else
        shell := if rc.path.endsWith "/.env" then sh else ("OLDPWD",parent rc.path)::sh
        ws := frame.ws
        vars := resetShell base frame.env
  vars := put vars "DIRENV_FILE" rc.path
  vars := put vars "DIRENV_DIR" ("-" ++ parent rc.path)
  vars := put vars "DIRENV_WATCHES" (watches ws)
  vars := put vars "DIRENV_DIFF" (delta base vars)
  return ⟨vars,err,shell⟩

def logDiff (c : Context) (ch : Changes) : Sys Unit := do
  if c.hideDiff then return ()
  let mods := ch.filterMap fun (k,v) =>
    if k.startsWith "DIRENV_" then none
    else some ((if v.isNone then "-" else if (lookup c.env k).isSome then "~" else "+") ++ k)
  if !mods.isEmpty then logMsg c ("export " ++ String.intercalate " " mods.mergeSort)

def unload (env : Vars) := ["DIRENV_FILE","DIRENV_DIR","DIRENV_DIFF","DIRENV_WATCHES"].foldl unset env

def exportShell (c : Context) (sh : String) : Sys UInt32 := do
  if !shells.contains sh then return ← fail (badShell sh)
  let prev ← loaded c
  let next ← found c c.cwd
  if next.isNone && prev.isNone then return 0
  if let some old := prev then
    if next.map RC.path == some old.path && !old.watches.isEmpty && !(← stale old.watches) then return 0
  match restore c.env with
  | .error e => fail ("Revert() failed: " ++ e)
  | .ok base =>
    let mut out : Outcome := {vars := base}
    if let some rc := next then
      out ← load c base rc
    else
      logMsg c "unloading"
      out := {out with vars := unload base}
    let ch := difference c.env out.vars
    logDiff {c with env := base} (difference base out.vars)
    if !ch.isEmpty then emit 1 (← renderSys sh ch)
    if let some e := out.error then return ← fail e
    return 0

def exec (c : Context) (args : List String) : Sys UInt32 := do
  let path :: rest := args | fail "missing DIR and COMMAND arguments"
  match ← stat path with
  | .err e => fail ("stat " ++ path ++ ": " ++ errMsg e)
  | .ok st =>
    let dir := absPath c.cwd path
    let argv := if st.kind = .directory then rest else
      (if path.startsWith "./" then (path.drop 2).toString else path) :: rest
    if argv.isEmpty then return ← fail "missing COMMAND argument"
    match restore c.env with
    | .error e => fail e
    | .ok base =>
      let some rc ← found c dir | Proc.execute c.cwd (unload base) argv
      let out ← load c base rc
      if let some e := out.error then return ← fail e
      Proc.execute c.cwd (setVars out.vars (changes out.shellVars)) argv
  | _ => return 1

end Env.Load
