import Melody.Types
import Melody.Console
import Melody.Cli
import Melody.Completions
import Melody.Action
import Melody.Repl
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Melody.Driver

open Melody.Types LojitaCtx.Posix

def app (compile : String → Except String String) (test : String → String → Except String Bool) :=
  (PosixMachine.ofFree Console.args).bind fun av =>
    match Cli.parse Completions.forShell av with
    | .finish msg =>
      Console.choose (.inl ((PosixMachine.ofFree (Console.decorate av msg)).bind Action.reply))
    | .run opts =>
      Console.choose <| .inr <| Console.choose <|
        if opts.repl then .inl (Repl.app compile opts.noColor)
        else .inr (Action.run compile test opts)

end Melody.Driver
