import Spin.Driver
import Spin.Highlight
import Spin.Cli
import Spin.Theme
namespace Spin.Main

def app := Spin.Driver.serve Spin.Cli.parse Spin.Theme.apply Spin.Highlight.line

end Spin.Main
