import Fblog.App
import Fblog.Filter
import Fblog.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Fblog.Main

def app : LojitaCtx.Posix.PosixMachine LojitaCtx.Posix.CoreCaps Fblog.Runtime.Phase UInt32 :=
  Fblog.App.program Fblog.Filter.applyFilter

end Fblog.Main
