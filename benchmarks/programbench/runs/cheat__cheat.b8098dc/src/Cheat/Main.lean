import Cheat.Types
import Cheat.Cli
import Cheat.Args
import Cheat.ConfigIO
import Cheat.Scan
import Cheat.Modify
import Cheat.Render
import Cheat.Color
import Cheat.Complete
import Cheat.Commands
import LojitaCtx.Posix.Program
namespace Cheat.Main
open LojitaCtx.Posix Cheat.Types

def services : Commands.Services where
  scan := Scan.load
  modify := Modify.run
  render := fun cfg o sheets =>
    pure (Render.reply cfg o sheets fun s body =>
      if cfg.colorize then Color.highlight cfg s.syntaxName body else body)

def configured (i : Cli.Inputs) (p : Args.Parsed) : Act Reply := do
  match ← ConfigIO.load i.env i.cwd with
  | .error reply => return reply
  | .ok conf => Commands.run services i.env p conf

def complete (i : Cli.Inputs) (args : List String) : Act Reply := do
  if !Complete.needsConfig args then return Complete.run args i.env none []
  match ← ConfigIO.loadMode false i.env i.cwd with
  | .error _ => return Complete.run args i.env none []
  | .ok cfg =>
    if Complete.needsSheets args then
      match ← Scan.load cfg.paths with
      | .ok sheets => return Complete.run args i.env (some cfg) sheets
      | .error _ => return Complete.run args i.env (some cfg) []
    else return Complete.run args i.env (some cfg) []

def app := PosixMachine.ofFree (A := UInt32) do
  let i ← Cli.getInputs
  let reply ← match Cli.findCompletion [] i.args with
    | some args => complete i args
    | none => Cli.parseDispatch i ConfigIO.initOutput configured
  Cli.flush reply

end Cheat.Main
