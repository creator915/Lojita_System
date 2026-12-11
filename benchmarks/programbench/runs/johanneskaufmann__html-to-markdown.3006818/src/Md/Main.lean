import Md.Types
import Md.Html
import Md.Document
import Md.Cli
namespace Md.Main

def convert : Md.Types.Convert :=
  fun options input => Md.Document.render options (Md.Html.parse input)

def app := Md.Cli.run convert

end Md.Main
