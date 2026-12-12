import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Codec
import Env.Quote
import Env.Dotenv
import Env.Zlib
import Env.Dump
import Env.Rc
import Env.Messages
import Env.Proc
import Env.Words
import Env.Script
import Env.Load
import Env.Fetch
namespace Env.Main
open LojitaCtx.Posix Env.Types
open Env.Config

def runLog (c : Context) (args : List String) : Sys UInt32 := do
  let [f,x] := args | fail "invalid arguments"
  if f != "--status" && f != "--error" then return ← fail ("invalid log-type '" ++ f ++ "'")
  logMsg c x (f == "--error")
  return 0

def run (c : Context) (args : List String) : Sys UInt32 := do
  let cmd := args.headD "help"
  let rest := args.drop 1
  let x := rest.headD ""
  let target := fun (a : List String) => match a with
    | sh :: more => shellName sh :: more
    | [] => []
  match cmd with
  | "version" | "--version" =>
    if rest.isEmpty then return ← success "2.37.1\n"
    match versionError x with
    | some e => fail e
    | none => return 0
  | "help" | "--help" => success (Messages.help (!rest.isEmpty))
  | "hook" =>
    match Messages.hook c.self (shellName x) with
    | .ok s => success s
    | .error e => fail e
  | "stdlib" => success Messages.stdlib
  | "dotenv" => Dump.dotenv c (target rest)
  | "dump" => Dump.dump c (target rest)
  | "apply_dump" => Dump.applyDump c rest
  | "show_dump" => Dump.showDump rest
  | "watch" | "watch-list" | "watch-dir" | "watch-print" | "current" => Dump.watchCmd c cmd (if cmd == "current" then rest else target rest)
  | "log" | "status" | "allow" | "permit" | "grant" | "block" | "deny" | "revoke" | "disallow"
  | "prune" | "reload" | "check-required" | "exec" | "export" | "edit" | "fetchurl" =>
    match ← loadConfig c with
    | .error e => fail e
    | .ok cfg =>
      match cmd with
      | "fetchurl" => Fetch.fetch cfg rest
      | "exec" => Load.exec cfg rest
      | "export" => Load.exportShell cfg (shellName x)
      | "edit" => Proc.edit cfg rest
      | "log" => runLog cfg rest
      | "status" => Rc.status cfg rest
      | "prune" => Rc.prune cfg
      | "reload" => Rc.reload cfg
      | "check-required" => Rc.checkRequired (target rest)
      | _ => Rc.permission cfg rest (["allow","permit","grant"].contains cmd)
  | _ => fail ("command \"" ++ c.self ++ " " ++ cmd ++ "\" not found")

def start : Sys UInt32 := do
  let .ok a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return 1
  let .ok e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return 1
  let .ok d ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return 1
  let .ok s ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv | return 1
  let env : Vars := List.map (fun (k,v) => (str k,str v)) e
  run (defaultCtx env (str d) (str s)) (List.map str a)

def app := PosixMachine.ofFree start
end Env.Main
