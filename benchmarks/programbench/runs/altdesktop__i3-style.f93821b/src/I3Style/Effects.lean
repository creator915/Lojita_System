import I3Style.Platform
import I3Style.Validator
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace I3Style.Effects

open I3Style.Platform I3Style.Validator LojitaCtx.Posix

/-- The application's entire interaction surface. Configuration transforms and
option parsing do not have access to these operations. -/
inductive Op where
  | arguments
  | environment
  | locate (env : Env)
  | read (path : String)
  | write (path contents : String)
  | stage (dir contents : String)
  | discardStage (path : String)
  | command (env : Env) (cmd : Command)
  | emit (fd : Fd) (text : String)

def Reply : Op → Type
  | .arguments => List String
  | .environment => Env
  | .locate _ => Option String
  | .read _ | .stage .. => Result String
  | .write .. | .command .. | .discardStage .. | .emit .. => Result Unit

inductive Script (A : Type) where
  | done (a : A)
  | ask (op : Op) (next : Reply op → Script A)

def Script.bind {A B : Type} (script : Script A) (f : A → Script B) : Script B :=
  match script with
  | .done x => f x
  | .ask op next => .ask op fun reply => (next reply).bind f

def call (op : Op) : Script (Reply op) := .ask op .done

/-- All file writes on a script path must follow a successful config check.
This quantifies over every reply, not just replies from a particular host. -/
def writesChecked {A : Type} (checked : Bool) : Script A → Prop
  | .done _ => True
  | .ask (.write _ _) next =>
    checked = true ∧ ∀ reply, writesChecked checked (next reply)
  | .ask (.command _ (.check _)) next =>
    ∀ reply, writesChecked reply.isOk (next reply)
  | .ask _ next => ∀ reply, writesChecked checked (next reply)

structure Device (α : Type) where
  S : Type
  machine : Machine S α

def device : (op : Op) → Device (Reply op)
  | .arguments => ⟨_, PosixMachine.ofFree args⟩
  | .environment => ⟨_, PosixMachine.ofFree getEnv⟩
  | .locate env => ⟨_, PosixMachine.ofFree (firstFile (configs env))⟩
  | .read p => ⟨_, readText p⟩
  | .write p data => ⟨_, writeText p data⟩
  | .stage dir data => ⟨_, Validator.stage dir data⟩
  | .discardStage path => ⟨_, PosixMachine.ofFree (unlink path)⟩
  | .command env c => ⟨_, Validator.run env c⟩
  | .emit fd s => ⟨_, Platform.emit fd s⟩

inductive State (α : Type) where
  | ready (script : Script α)
  | active (op : Op) (next : Reply op → Script α)
      (machine : Machine (device op).S (Reply op)) (cursor : (device op).S)

def interpret {α : Type} (p : Script α) : Machine (State α) α :=
  ⟨.ready p, fun
    | .ready (.done result) => pure (.inr result)
    | .ready (.ask op k) =>
      let m := (device op).machine
      pure (.inl (.active op k m m.init))
    | .active op k m s => do
      match ← m.step s with
      | .inl s' => return .inl (.active op k m s')
      | .inr r => return .inl (.ready (k r))⟩

end I3Style.Effects
