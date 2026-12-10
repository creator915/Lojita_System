import Argc.Actions
import Argc.ScriptCLI
import Argc.CompleteCLI
import Argc.Build
import Argc.Eval
import Argc.Callback
import Argc.Compgen
import Argc.Display
import Argc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Argc.Main

open Argc.Actions Argc.ScriptCLI LojitaCtx.Posix

def backends : Backend where
  evaluate := Argc.Eval.evaluate
  exportText := Argc.Display.exportText
  build := Argc.Build.buildFor
  compgen := fun cfg => Argc.CompleteCLI.run (Argc.Callback.complete cfg) cfg

def app := (PosixMachine.ofFree initConfig).bind fun cfg => engine (run backends cfg)

end Argc.Main
