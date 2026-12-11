import Yq.Driver
import Yq.Launch
import Yq.Pipeline
namespace Yq.Main

def app := Driver.machine (Launch.run Pipeline.work)

end Yq.Main
