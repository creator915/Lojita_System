import Dupl.Types
import Dupl.Cli
import Dupl.Posix
import Dupl.Driver
import Dupl.Analyze
import Dupl.Match
import Dupl.Render
namespace Dupl.Main

def app := Dupl.Driver.run Dupl.Analyze.tree (fun options files =>
  Dupl.Render.format files (Dupl.Match.groups files options.threshold) options.html options.plumbing)

end Dupl.Main
