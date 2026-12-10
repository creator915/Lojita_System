import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import RunKit.Types
import RunKit.Cli
import RunKit.Detect
import RunKit.Host
import RunKit.Runner
import RunKit.Repl
import RunKit.Input
namespace RunKit.Main
open LojitaCtx.Posix RunKit.Host RunKit.Types

private def invocation : Round Action := do
  let .ok argv ← (FreeSys.call (PolyOp.getAttr .args).toSys hEnv : Round (Ret (List Bytes)))
    | return .message 1 "" "Error: unable to read arguments\n"
  let args := argv.map asText
  let parse := fun f => RunKit.Cli.parse args f RunKit.Detect.canonical RunKit.Detect.operandHint
  let act := parse (fun _ => false)
  -- Only inspect the filesystem if the parse can change at an existing path.
  if let .run {source := .code s, ..} := act then
    let possible := parse (fun name => name == s)
    if let .run {source := .file f, ..} := possible then
      if ← existsPath f then return possible
  return act

private def runRequest (req : RunKit.Types.Request) :=
  (liftR (do
    let dirs ← searchPath
    let tty ← match req.source with | .stdin => isTerminal | _ => pure false
    return (dirs, tty))).bind fun (dirs, tty) =>
    route <| if tty then
      let startNative := fun p => RunKit.Runner.drive dirs 0 "" p
      let evalLine := fun l s => RunKit.Runner.execute dirs l (.code s) {text := s}
      let detect := if req.noDetect then fun _ => "python" else RunKit.Detect.detect
      .inr (RunKit.Repl.repl req.lang RunKit.Detect.canonical detect startNative evalLine)
    else .inl (RunKit.Runner.request dirs req RunKit.Detect.detect RunKit.Detect.extensionLang)

def app :=
  (liftR invocation).bind fun a => route <| match a with
  | .message status out err => .inl (message status out err)
  | .run req => .inr (runRequest req)

end RunKit.Main
