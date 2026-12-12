import Quill.Driver
import Quill.Convert
import Quill.Metadata
namespace Quill.Main

def app := Quill.Driver.run Quill.Metadata.defaults Quill.Convert.convert

end Quill.Main
