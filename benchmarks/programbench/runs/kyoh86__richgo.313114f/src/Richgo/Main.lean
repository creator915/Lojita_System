import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Richgo.Types
import Richgo.Cli
import Richgo.Stream
import Richgo.Command
import Richgo.Theme
namespace Richgo.Main
open LojitaCtx.Posix Richgo.Types Richgo.Cli

def run (i : Invocation) :=
  (Richgo.Theme.load i).bind fun theme => Richgo.Command.run i (Richgo.Theme.render theme)

def app := (PosixMachine.ofFree Invocation.inspect).bind run

end Richgo.Main
