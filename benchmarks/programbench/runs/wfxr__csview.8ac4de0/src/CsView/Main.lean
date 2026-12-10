import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import CsView.Types
import CsView.Cli
import CsView.Csv
import CsView.Render
import CsView.Pager
import CsView.Runtime
namespace CsView.Main

abbrev Stream := Csv.Decoder × Render.Stream

def advance : Runtime.ChunkStep Stream := fun cfg (decoder, table) bytes eof =>
  let (next, batch) := Csv.feed cfg.delimiter decoder bytes eof
  let (layout, text) := Render.feed cfg table batch eof
  ((next, layout), text, batch.error)

def app : LojitaCtx.Posix.PosixMachine LojitaCtx.Posix.CoreCaps (Runtime.State Stream) UInt32 :=
  Runtime.machine Cli.parse (Csv.start, Render.start) advance ⟨Pager.openOutput, Pager.finishOutput⟩

end CsView.Main
