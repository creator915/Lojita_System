import Zox.Runtime
import Zox.Cli
import Zox.Glob
import Zox.Shell
import Zox.Interactive
namespace Zox.Main

def app := Zox.Runtime.launch Zox.Cli.parse Zox.Shell.run Zox.Glob.compile Zox.Interactive.dispatch

end Zox.Main
