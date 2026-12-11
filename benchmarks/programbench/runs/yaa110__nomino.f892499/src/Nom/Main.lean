import Nom.Types
import Nom.CLI
import Nom.Format
import Nom.Maps
import Nom.Table
import Nom.Terminfo
import Nom.Regex
import Nom.Driver
namespace Nom.Main
def grammar : Nom.Driver.Grammar where
  parseArgs := Nom.CLI.parseWithDir
  matcher := fun pat => (Nom.Regex.compile pat).map Nom.Regex.captures
  formatter := fun s => (Nom.Format.compile s).map Nom.Format.render
  naturalLE := Nom.Format.natLE
  readMap := Nom.Maps.parse
  showMap := Nom.Maps.encode
  table := fun ink => Nom.Table.styled ink.cyan ink.magenta ink.reset

def app := Nom.Driver.program grammar

end Nom.Main
