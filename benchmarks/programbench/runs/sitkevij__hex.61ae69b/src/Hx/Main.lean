import Hx.Types
import Hx.Stream
import Hx.Cli
import Hx.Arrays
import Hx.Dump
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace Hx.Main
open LojitaCtx.Posix

def app : PosixMachine CoreCaps Stream.Step UInt32 :=
  Stream.machine {
    parse := Cli.parseWithInput
    row := Dump.row
    footer := Dump.footer
    arrayStart := Arrays.header
    arrayBlock := Arrays.renderBlock
    arrayEnd := Arrays.trailer
  }

end Hx.Main
