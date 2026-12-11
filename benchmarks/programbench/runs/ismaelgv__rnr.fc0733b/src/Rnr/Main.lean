import Rnr.Driver
import Rnr.Cli
import Rnr.Regex
import Rnr.Ascii
namespace Rnr.Main

def app := Rnr.Driver.launch Rnr.Cli.parse Rnr.Regex.prepare Rnr.Ascii.convert

end Rnr.Main
