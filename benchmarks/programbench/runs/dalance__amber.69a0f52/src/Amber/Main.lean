import Amber.Types
import Amber.Platform
import Amber.Term
import Amber.Inputs
import Amber.Cli
import Amber.Walk
import Amber.Literal
import Amber.ParseRe
import Amber.Engine
import Amber.Preview
import Amber.Edit
import Amber.Statistics
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Amber.Main
open LojitaCtx.Posix Amber.Types Amber.Platform

def matcher (o : Opts) (key rep : Bytes) : Edit.Matcher :=
  if o.regex then
    match (String.fromUTF8? key.toByteArray).bind Amber.ParseRe.parse with
    | some pat => Amber.Engine.matches pat rep
    | none => fun _ => []
  else Amber.Literal.matches o key rep

private def complete (t : Term.Info) (o : Opts) (start found : Nat)
    (walk : WalkResult) (r : Edit.Outcome) : F UInt32 := do
  match r with
  | .quit => Term.finish t 0
  | .failed => return 1
  | .done issues intervals =>
    let mut notes := walk.notes ++ issues
    if o.statistics then
      let stop ← clockNs
      notes := notes ++ [(false, Statistics.format o start found stop intervals)]
    if !(← Term.tell o t notes) then return 1
    Term.finish t 0

def replace (o : Opts) (t : Term.Info) (key rep : Bytes) :=
  let matchFile := matcher o key rep
  let present : Edit.Presenter := fun path data hit first =>
    Preview.showHit o t.name path data hit first (Term.color t)
  thenM (PosixMachine.ofFree clockNs) fun start =>
    thenM (Walk.find o) fun walk =>
      thenM (PosixMachine.ofFree clockNs) fun found =>
        thenM (Edit.run o t walk.paths matchFile present) fun r =>
          PosixMachine.ofFree (complete t o start found walk r)

private def fromWords (o : Opts) (t : Term.Info) :=
  thenM (PosixMachine.ofFree (Inputs.words o)) fun
    | .error msg => choose <| .inl <| PosixMachine.ofFree (A := UInt32) do
        if !(← Term.tell o t [(true, msg)]) then return 1
        Term.finish t 1
    | .ok (key,rep) => choose (.inr (replace o t key rep))

def app :=
  thenM (PosixMachine.ofFree argsEnv) fun (args, env) =>
    thenM (Cli.parse args env) fun
      | .stop rc out err => choose <| .inl <| PosixMachine.ofFree (A := UInt32) do
          say 1 out
          say 2 err
          return rc
      | .run o => choose <| .inr <|
        thenM (PosixMachine.ofFree (Term.lookup env)) fun
          | none => choose (.inl (PosixMachine.ofFree (pure (1 : UInt32))))
          | some t => choose (.inr (fromWords o t))

end Amber.Main
