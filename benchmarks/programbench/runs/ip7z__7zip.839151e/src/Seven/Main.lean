import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Seven.Types
import Seven.Cli
import Seven.Fs
import Seven.Console
import Seven.Digests
import Seven.Codecs
import Seven.Bench
import Seven.Read
import Seven.Update
namespace Seven.Main
open LojitaCtx.Posix Seven.Types Seven.Fs Seven.Cli

def run (o : Options) : M UInt32 := do
  if fileCmd o.cmd then return ← Seven.Update.run Seven.Codecs.codecs o
  if readCmd o.cmd then return ← Seven.Read.run Seven.Codecs.codecs o
  if o.cmd == "b" then return ← Seven.Bench.run o
  if o.cmd == "h" then return ← Seven.Digests.run o
  return ← Seven.Console.fatal o 2 (sysError notImpl)
def app := PosixMachine.ofFree (Seven.Console.main run)

end Seven.Main
