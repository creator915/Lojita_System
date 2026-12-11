import Hush.Async
import Hush.Lex
import Hush.Parse
import Hush.Format
import Hush.Bridge
import Hush.Driver
import Hush.Engine
import Hush.Runtime
import Hush.Types
import Hush.Cli
import Hush.Builtins
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Hush.Main
open Hush.Types Hush.Engine Hush.Runtime LojitaCtx.Posix

def language : Driver.Language := ⟨Lex.lex,Parse.parse,Format.ast,Format.analyze⟩
def services : Services := {
  builtin := Bridge.runBuiltin
  iterNext := Builtins.next
  joinJob := Bridge.joinJob
  command := Bridge.runCommand
  loadModule := Driver.readModule language
}

def normal := Cli.appWith (Driver.run language services)

def app : PosixMachine CoreCaps (Option (Cli.Phase (Option MachineState))) UInt32 :=
  ⟨none, fun
    | none => do
      if ← Async.isWorker then return .inr (← Async.worker)
      return .inl (some normal.init)
    | some state => do
      match ← normal.step state with
      | .inl next => return .inl (some next)
      | .inr code => return .inr code⟩

end Hush.Main
