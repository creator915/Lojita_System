import Argc.Types
import Argc.Wrap
import Argc.Display
import Argc.EvalBase
import Argc.EvalScan
import Argc.EvalBind
namespace Argc.Eval
open Argc.Types Argc.EvalBase Argc.EvalBind

private def help (s : Script) (c : Cmd) (e : Env) := displayMessage 0 (match termWidth? e with
  | some w => Argc.Wrap.helpTextAt s c w
  | none => Argc.Display.helpText s c)

private def render (s : Script) (argv : List String) (fn : String) (cmdVars : List String)
    (frames : List Frame) (envExports : List String) (b : Bindings) (internal : Bool) : String := Id.run do
  let argsVar := "argc__args=" ++ arrayOf (argv.map quote)
  let vars := b.vars ++ [argsVar] ++ cmdVars ++ ["argc__positionals=" ++ arrayOf b.positionalWords]
  let loader := (s.root.getMeta "dotenv").toList.map fun value =>
    dotenvSource ++ quote (if value.isEmpty then ".env" else value)
  let needs := (frames.flatMap fun f => (f.cmd.getMeta "require-tools").toList.flatMap
    (fun value => if value.isEmpty then [] else value.splitOn ",")).eraseDups
  let tools := if needs.isEmpty || internal then [] else [requireToolsSource ++ wordsOf (needs.map quote) ++ "\n"]
  let before := if s.functions.contains "_argc_before" then ["_argc_before"] else []
  let invoke := if fn.isEmpty then [] else [wordsOf (quote fn :: b.positionalWords)]
  let after := if !invoke.isEmpty && s.functions.contains "_argc_after" then ["_argc_after"] else []
  let data := base64 (String.intercalate ";" (vars ++ before ++ after) ++ ";")
  let lines := ["export ARGC_VARS=" ++ data] ++ loader ++ envExports ++ vars ++ tools ++ before ++ invoke ++ after ++ (if internal then ["exit"] else [])
  return String.intercalate "\n" lines ++ "\n"

private def evalMatched (s : Script) (argv : List String) (env : Env) (m : Matched) : String := Id.run do
  let c := m.last.cmd
  let frames := m.frames ++ [m.last]
  for f in frames do
    if let some sp := f.specials.head? then
      match sp with
      | .help => return help s c env
      | .version => return displayMessage 0 (commandName s c ++ " " ++ (c.getMeta "version").getD "0.0.0")
      | .unknown key => return errMessage (unexpected key)
    if let .error msg := validateOpts f env then return errMessage msg
  if let "help" :: rest := m.pos then
    if let key :: _ := rest then
      if let some d := findChild s c key then return help s d env
      return errMessage (invalidValue key "`<command>`" (childNames s c))
    return help s c env
  if !(s.children c).isEmpty then
    if c.fn.isEmpty && m.pos.isEmpty && m.last.uses.isEmpty then return help s c env
    if c.fn.isEmpty || (c.args.isEmpty && !m.pos.isEmpty) then
      let msg := m.pos.head?.elim "one was not provided" (fun w => "'" ++ w ++ "' is not one of them")
      return errMessage ("`" ++ commandName s c ++ "` requires a subcommand but " ++ msg ++
        "\n  [subcommands: " ++ String.intercalate ", " (childNames s c) ++ "]")
  match bindArgs c m.pos m.separator env (bindOpts frames env) with
  | .error msg => return errMessage msg
  | .ok b =>
    match exportEnvs c env with
    | .error msg => return errMessage msg
    | .ok envExports =>
      let fnVar := if c.fn.isEmpty then [] else ["argc__fn=" ++ quote c.fn]
      return render s (scriptName s.file :: argv) c.fn fnVar frames envExports b false

/-- Completion/choice functions receive partial matches (including incomplete options)
    rather than running normal CLI validation. Dispatch is limited to script functions. -/
private def evalInternal (s : Script) (fn : String) (argv : List String) (env : Env) : String := Id.run do
  if fn.isEmpty || (!s.functions.contains fn && !(s.root.fn == fn || s.cmds.any (fun c => c.fn == fn))) then
    return errMessage ("unknown script function `" ++ fn ++ "`")
  let m := Argc.EvalScan.scan s (argv.drop 1)
  let c := m.last.cmd
  let frames := m.frames ++ [m.last]
  let args := if argv.isEmpty then ["prog"] else argv
  let cmdFn := if c.path.isEmpty then "" else if c.fn.isEmpty then String.intercalate "::" c.path
    else (c.fn.dropSuffix "::main").toString
  let vars := ["argc__cmd_arg_index=" ++ toString m.cmdIndex] ++
    (if cmdFn.isEmpty then [] else ["argc__cmd_fn=" ++ quote cmdFn]) ++
    (m.separator.toList.map fun n => "argc__dash=" ++ toString n) ++
    (m.lastOpt.toList.map fun name => "argc__option=" ++ name)
  match bindArgs c m.pos m.separator env (bindOpts frames env) false, exportEnvs c env false with
  | .ok b, .ok ex => return render s args fn vars frames ex b true
  | .error msg, _ | _, .error msg => return errMessage msg

/-- Output of --argc-eval for an already parsed script. argv excludes its path. -/
def evaluate (s : Script) (argv : List String) (env : Env) : String :=
  match argv with
  | "___internal___" :: fn :: rest => evalInternal s fn rest env
  | _ => evalMatched s argv env (Argc.EvalScan.scan s argv)

end Argc.Eval
