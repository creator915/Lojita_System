import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
import LJ.Ops
import LJ.Eval
import LJ.SystemIO
import LJ.Tables
import LJ.Runner
import LJ.Inspect
import LJ.Env
import LJ.Setup
import LJ.Buffer
import LJ.Dump
import LJ.Load
import LJ.Library
namespace LJ.Main
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops LJ.Eval LJ.SystemIO LJ.Setup LJ.Load LJ.Library

def report (fault : Fault) (interactive := false) : M Unit := do
  match fault with
  | .error v bt =>
    let msg ← if v.ty == "number" || v.ty == "string" then showV v else pure "(error object is not a string)"
    let label := if interactive then "" else "/workspace/executable: "
    writeStr 2 (label ++ msg ++ (if bt.isEmpty then "" else "\n" ++ bt) ++ "\n")
  | _ => throw fault

def runChunk (chunk : Except String V) (args : Vs := []) : M Unit := do
  match chunk with
  | .error e => throw (Fault.error (.str e) "")
  | .ok f =>
    let _ ← applyFn f args ""
    return

def evalInit (s : String) : M Unit := do
  if s.startsWith "@" then runChunk (← readChunk (.str (s.drop 1).toString))
  else runChunk (← compileChunk "=LUA_INIT" s)

def extension (name : String) (vs : Vs) : M Unit := do
  try
    let j ← glob "jit"
    let mut fn ← field j name
    if fn.ty != "function" then
      let mod ← requireLib applyFn ("jit." ++ name)
      fn ← access applyFn mod (.str "start")
    if fn == .nil then throw (Fault.error (.str LJ.Options.unknownCommand) "")
    let _ ← applyFn fn vs "?"
  catch e =>
    match e with
    | .error v _ =>
      let msg := if (asStr v).startsWith "module '" then V.str LJ.Options.unknownCommand else v
      throw (Fault.error msg "")
    | _ => throw e

def perform (o : LJ.Options.Opts) (args : List String) : M Unit := do
  for (kind,cmd) in o.actions do
    match kind with
    | "e" => runChunk (← compileChunk "=(command line)" cmd)
    | "l" =>
      let _ ← requireLib applyFn cmd
    | "b" =>
      let tail := (args.drop o.index).map V.str
      extension "bcsave" (if cmd == "" then tail else .str ("-" ++ cmd)::tail)
    | _ =>
      if let some msg ← jitControl kind cmd then
        if kind != "j" || msg != LJ.Options.unknownCommand then throw (Fault.error (.str msg) "")
        let name := (cmd.takeWhile (· != '=')).toString
        let opts := (cmd.drop (name.length+1)).toString
        let words := if opts.isEmpty then [] else opts.splitOn ","
        extension name (words.map fun t => if t.isEmpty then V.nil else .str t)

def repl : M Unit := do
  let flags := LJ.Options.status (← get).jit
  let names := (flags.drop 1).map fun v => asStr v
  let mode := if (arg flags).truth then "ON" else "OFF"
  writeStr 1 ("JIT: " ++ mode ++ " " ++ String.intercalate " " names ++ "\n")
  let mut lines : Option String := none
  for _ in [:0x7fffffffffffffff] do
    let prompt ← glob (if lines.isSome then "_PROMPT2" else "_PROMPT")
    writeStr 1 (asStr prompt (if lines.isSome then ">> " else "> "))
    let some line ← lineStdin | break
    let src := match lines with
      | some old => old ++ "\n" ++ line
      | none => if line.startsWith "=" then "return " ++ (line.drop 1).toString else line
    lines := none
    match ← compileChunk "=stdin" src with
    | .error msg =>
      if msg.endsWith "'<eof>'" then lines := some src
      else writeStr 2 (msg ++ "\n")
    | .ok f =>
      try
        let vs ← applyFn f [] ""
        if !vs.isEmpty then
          let _ ← applyFn (← glob "print") vs "print"
      catch e => report e true
  writeStr 1 "\n"

def startup (opts : LJ.Options.Opts) (args : List String) : M Unit := do
  let env ← LJ.Runner.environment
  modify fun s => {s with environ := env}
  setup args opts.index opts.ignoreEnv
  if !opts.ignoreEnv then
    if let some init := env.lookup "LUA_INIT" then evalInit init
  if opts.ver then writeStr 1 LJ.Options.version
  perform opts args
  if opts.actions.any (·.1 == "b") then return
  if let some script := args[opts.index]? then
    let chunk ← readChunk (if opts.stdin then .nil else .str script)
    let a ← glob "arg"
    let t := tableOf (← get) a
    runChunk chunk (t.data.toList.take t.len)
  if opts.interactive then repl
  else if opts.index >= args.length && !opts.ver && !(opts.actions.any (·.1 == "e")) then
    if ← LJ.Runner.istty then
      writeStr 1 LJ.Options.version
      repl
    else
      try runChunk (← readChunk .nil)
      catch e => report e

def boot : M Vs := do
  let args ← LJ.Runner.argv
  let some opts := LJ.Options.parse args |
    writeStr 2 LJ.Options.usage
    return [.nat 1]
  try
    startup opts args
    return []
  catch e =>
    report e
    return [.nat 1]

def app := LJ.Runner.machine applyFn boot

end LJ.Main
