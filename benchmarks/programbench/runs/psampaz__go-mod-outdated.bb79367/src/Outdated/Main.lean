import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Outdated.Types
import Outdated.Driver
import Outdated.JsonRead
import Outdated.Time
import Outdated.Zone
import Outdated.Cli
import Outdated.Render
namespace Outdated.Main
open LojitaCtx.Posix

def app : PosixMachine CoreCaps Outdated.Driver.Phase UInt32 :=
  Outdated.Driver.machine Outdated.Cli.parse Outdated.JsonRead.feed Outdated.Time.parseWire
    Outdated.Render.render Outdated.Time.logStamp Outdated.Zone.offsetAt

end Outdated.Main
