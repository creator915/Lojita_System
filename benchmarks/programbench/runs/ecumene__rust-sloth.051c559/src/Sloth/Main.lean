import Sloth.CLI
import Sloth.Model
import Sloth.Raster
import Sloth.Terminal
import Sloth.Driver
namespace Sloth.Main

/-- Parse argv, load model and material files, then drive a terminal or image render. -/
def app := Sloth.Driver.program Sloth.CLI.parse Sloth.Model.load Sloth.Raster.renderAt Sloth.Terminal.run

end Sloth.Main
