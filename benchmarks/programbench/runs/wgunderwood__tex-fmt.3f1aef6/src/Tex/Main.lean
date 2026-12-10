import LojitaCtx.Posix.Program
import Tex.Dispatch
import Tex.Types
import Tex.Cli
import Tex.Config
import Tex.Paths
import Tex.Layout
import Tex.Wrap
namespace Tex.Main

/-- The CLI interpreter connects the discovered filesystem inputs to the pure
    formatting transducer, then applies the selected check/print/rewrite mode. -/
def app :=
  Tex.Dispatch.program Tex.Cli.parse Tex.Config.apply Tex.Paths.resolve Tex.Paths.valid
    Tex.Cli.showOptions (Tex.Layout.formatWith Tex.Wrap.step Tex.Wrap.proseCuts)

end Tex.Main
