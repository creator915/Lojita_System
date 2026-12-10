import Eva.Types
import Eva.Eval
import Eva.Shell
import Eva.Terminal
namespace Eva.Main

def app := Shell.appWith Eval.evaluate Terminal.session

end Eva.Main
