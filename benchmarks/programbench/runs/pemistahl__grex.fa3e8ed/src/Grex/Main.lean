import Grex.Types
import Grex.Cli
import Grex.Generate
import Grex.Stream
namespace Grex.Main

def app := Grex.Stream.run Grex.Cli.parse Grex.Generate.generate

end Grex.Main
