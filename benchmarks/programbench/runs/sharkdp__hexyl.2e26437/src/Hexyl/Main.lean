import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Hexyl.Cli
import Hexyl.Driver
import Hexyl.Runtime
namespace Hexyl.Main

open LojitaCtx.Posix

def app : PosixMachine CoreCaps Hexyl.Runtime.State UInt32 :=
  Hexyl.Runtime.machine (Hexyl.Driver.interface Hexyl.Cli.parse)

end Hexyl.Main
