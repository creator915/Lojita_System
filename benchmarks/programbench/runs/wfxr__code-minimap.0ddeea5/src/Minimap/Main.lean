import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Minimap.Numbers
import Minimap.Cli
import Minimap.Driver
namespace Minimap.Main
open LojitaCtx.Posix

def app : PosixMachine CoreCaps Minimap.Driver.Phase UInt32 :=
  Minimap.Driver.run (Minimap.Cli.parse Minimap.Numbers.parseScale)

end Minimap.Main
