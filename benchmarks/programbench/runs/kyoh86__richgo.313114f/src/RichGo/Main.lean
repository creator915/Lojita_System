import RichGo.Driver
import RichGo.Stream
namespace RichGo.Main

def app := RichGo.Driver.application (fun cfg _ => .ok cfg) (fun _ => .ok RichGo.Stream.echoLine)

end RichGo.Main
