import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Solar.Types
import Solar.Ast
import Solar.Cli
import Solar.Abi
import Solar.Render
import Solar.Load
import Solar.Debug
import Solar.Validate
import Solar.Sema
namespace Solar.Main
open Solar.Types Solar.Load LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def plural (n : Nat) (s : String) := toString n ++ s ++ (if n == 1 then "" else "s")

def diagnostics (o : Options) (ds : List Diag) : Output := Id.run do
  let mut err := ""
  let mut errors := 0
  let mut warnings := 0
  for d in ds do
    if d.level.startsWith "warning" then
      if o.noWarnings then continue
      warnings := warnings + 1
    if d.level.startsWith "error" then errors := errors + 1
    err := err ++ Solar.Render.render o d
  if errors > 0 then
    let e := if errors == 0 then "" else "aborting due to " ++ plural errors " previous error"
    let w := if warnings == 0 then "" else plural warnings " warning" ++ " emitted"
    let msg := e ++ (if errors > 0 && warnings > 0 then "; " else "") ++ w
    err := err ++ Solar.Render.render o {msg,level:=if errors > 0 then "error" else "warning"}
  return {code:=if errors > 0 then 1 else 0,err}

structure Result where
  output : Output
  file : Option (String × String) := none

def compile (o : Options) (p : Project) : Result := Id.run do
  let d := diagnostics o p.diags
  if d.code != 0 || p.yul then
    let showAst := o.unstable.contains "dump=ast" && !p.units.isEmpty
    return {output:={d with out:=if showAst then Solar.Debug.noAst p.units else ""}}
  let (dbg,notes) := Solar.Debug.debug o p.units
  let w := Solar.Abi.build p.units
  let sema := Solar.Sema.analyze o w p.units
  let ds := diagnostics o (notes ++ sema)
  let dbg := if ds.code != 0 && o.unstable.any (·.startsWith "dump=hir") && !(Solar.Validate.validate o p.units).isEmpty then {dbg with out:=""} else dbg
  let result := {dbg with code:=ds.code,err:=d.err ++ dbg.err ++ ds.err}
  if result.code != 0 || o.stop != "" || !(o.abi || o.hashes) then return {output:=result}
  let data := Solar.Abi.emit o w
  if let some dir := o.outDir then return {output:=result,file:=some (join dir "combined.json",data)}
  return {output:={result with out:=result.out ++ data}}

def printResult (r : Output) :=
  (writeAll hIo {fd:=1,remaining:=bytes r.out}).bind fun _ =>
    (writeAll hIo {fd:=2,remaining:=bytes r.err}).map fun _ => r.code

def save (o : Options) (r : Result) :=
  PosixMachine.doneOr <| match r.file with
    | none => .inl r.output
    | some (path,data) => .inr <| (FsLib.writeFileTrunc hIo hFs (bytes path) (bytes data)).map fun
      | .ok _ => r.output
      | .err e =>
        let d := diagnostics o [{msg:="failed to write to output: " ++ osMsg e}]
        {d with err:=r.output.err ++ d.err}
      | _ => {code:=1}

def options (args : List String) : Except Output Options := do
  let o ← Solar.Cli.parse args
  for path in o.inputs do
    if path.contains '=' && (remap path).pre.isEmpty then
      throw {code:=2,err:="error: invalid remapping " ++ quote path ++ ": empty prefix\n\nUsage: solar [OPTIONS] [INPUT]...\n\nFor more information, try '--help'.\n"}
  return o

def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def autoColor : FreeSys CoreCaps Bool := do
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let enabled := match tty with | .ok b => b | _ => false
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return enabled
  let getVar := fun key => ((env.lookup (bytes key)).map decode).getD ""
  if getVar "NO_COLOR" != "" then return false
  if !["","0"].contains (getVar "CLICOLOR_FORCE") then return true
  return enabled && getVar "TERM" != "dumb" && getVar "CLICOLOR" != "0"

def cli : FreeSys CoreCaps (Except Output Options) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .error {code:=1}
  let useColor ← autoColor
  let parsed := options (args.map decode)
  if !useColor then return parsed
  match parsed with
  | .ok o => return .ok (if o.color == "auto" then {o with color:="always"} else o)
  | .error r =>
    if r.code == 1 then return .error r
    return .error {r with out:=Solar.Cli.terminal r.out,err:=Solar.Cli.terminal r.err}

def app :=
  ((PosixMachine.ofFree cli).bind fun a =>
    PosixMachine.doneOr <| match a with
      | .error r => .inl r
      | .ok o => .inr <| (readProject o).bind fun p => save o (compile o p)
  ).bind printResult

end Solar.Main
