import Fine.Cli
import Fine.Help
import Fine.Types
import Fine.Script
import Fine.Support
import Fine.Planner
import Fine.Engine
import Fine.Report
import Fine.Payload
import Fine.Worker
import Fine.Syntax
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Fine.Main
open Fine.Types Fine.Script Fine.Support LojitaCtx.Posix

def interpreters : Fine.Payload.Interpreters where
  split := Fine.Syntax.words
  evalScript := Fine.Worker.evalScript
  evalArgv := Fine.Worker.evalArgv

def ops : Fine.Engine.Ops where
  launch := Fine.Payload.launch interpreters
  calibrate := Fine.Payload.calibrate interpreters
  header := Fine.Report.header
  timing := Fine.Report.timing
  warnings := Fine.Report.warnings
  summary := Fine.Report.summary
  exportData := Fine.Report.exportData

inductive State where
  | boot
  | command (pid : Nat) (cursor : Fine.Worker.Cursor)
  | bench (p : Plan) (env : Env) (s : Fine.Engine.State)
  | output (code : UInt32) (jobs : List Out)
  | drain

def emit (e : CliExit) : State := .output e.code [.display 1 e.stdout, .display 2 e.stderr]

private def fromPure {α : Type} (x : Except String α) : ExceptT String F α := ExceptT.mk (pure x)

-- Match the CLI's observable validation order, including when an empty
-- export file is first created and which later errors leave it in place.
def readPlan (r : Raw) : ExceptT String F Plan := do
  let p ← fromPure (Fine.Planner.settings r)
  if p.shell != "none" && p.shell != "default" then
    let _ ← fromPure (Fine.Payload.interpreterArgs interpreters p.shell)
  let p ← fromPure (Fine.Planner.failures r p)
  let missing ← liftM (checkInput ((r.get? "input").getD "null"))
  if let some msg := missing then throw msg
  let p ← fromPure (Fine.Planner.commands r p)
  let _ ← ExceptT.mk (preflightExports (Fine.Engine.orderedExports p))
  fromPure (Fine.Planner.hooks r p)

def boot : F State := do
  let av ← args
  let env ← environ
  if Fine.Worker.isWorker env then
    match av with
    | ["--internal-command", script] =>
      match ← Fine.Worker.start env script with
      | .ok (pid, cursor) => return .command pid cursor
      | .error e => return emit { code := 2, stderr := e }
    | "--internal-file" :: path :: xs =>
      let some script ← Fine.Worker.scriptFile path | return emit {code := 126, stderr := "sh: cannot read " ++ path ++ "\n"}
      match ← Fine.Worker.start env script (Fine.Worker.positional path xs) with
      | .ok (pid, cursor) => return .command pid cursor
      | .error e => return emit { code := 2, stderr := e }
    | ["--internal-message", msg] => return emit { code := 0, stdout := msg }
    | ["--internal-drain"] => return .drain
    | _ => pure ()
  match Fine.Cli.parse av with
  | .error e =>
    if e.code == 0 && e.stdout.startsWith "A command-line" then
      let cols := ((env.lookup "COLUMNS").bind String.toNat?).getD 80
      return emit { e with stdout := Fine.Help.atColumns cols }
    return emit e
  | .ok raw =>
    match ← (readPlan raw).run with
    | .error msg => return emit { code := 1, stderr := msg }
    | .ok plan =>
      let plan ← (do
        if plan.style != "auto" then return plan
        let hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
        let isTerm ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
        match isTerm with
        | .ok true => return {plan with style := if (env.lookup "NO_COLOR").isSome then "nocolor" else "full"}
        | _ => return plan : F Plan)
      return .bench plan env (Fine.Engine.run ops plan env).init

def app : PosixMachine CoreCaps State UInt32 :=
  { init := .boot
    step := fun
      | .boot => return .inl (← boot)
      | .command pid cursor => do
        match ← Fine.Worker.resume pid cursor with
        | .inl next => return .inl (.command pid next)
        | .inr s => return .inl (emit (Fine.Worker.status s))
      | .drain => do
        match ← Fine.Worker.drain.step () with
        | .inl _ => return .inl .drain
        | .inr c => return .inr c
      | .output code [] => return .inr code
      | .output code (j::js) => do
        match ← advance j js with
        | .ok todo => return .inl (.output code todo)
        | .error _ => return .inr 1
      | .bench p e s => do
        match ← (Fine.Engine.run ops p e).step s with
        | .inr n => return .inr n
        | .inl next => return .inl (.bench p e next) }

end Fine.Main
