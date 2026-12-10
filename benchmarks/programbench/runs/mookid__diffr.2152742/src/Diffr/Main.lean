import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Diffr.Driver
import Diffr.Common
import Diffr.Projection
namespace Diffr.Main
open LojitaCtx.Posix

def app : PosixMachine CoreCaps Driver.State UInt32 :=
  Driver.run Common.sequence Projection.mask

end Diffr.Main
