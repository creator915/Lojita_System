import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import Xz.Types
import Xz.Codecs
import Xz.Rules
import Xz.Display
import Xz.Listing
import Xz.Runtime
namespace Xz.Main
open Xz.Types

def api : Runtime.Api := {
  codec := Codecs.codec
  infoText := fun c ram cpu => Display.infoText c Rules.cmd ⟨ram,cpu⟩
  before := fun c ram cpu => Display.verboseHeader c Rules.cmd ⟨ram,cpu⟩
  terminal := Display.ttyFinal
  after := fun c name _ _ input output =>
    if c.mode == "compress" then Display.verboseFile c name output input else Display.verboseFile c name input output
}
def app : LojitaCtx.Posix.PosixMachine LojitaCtx.Posix.CoreCaps Runtime.State UInt32 := Runtime.machine api

end Xz.Main
