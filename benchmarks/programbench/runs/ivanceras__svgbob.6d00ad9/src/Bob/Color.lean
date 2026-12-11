import Bob.Streams
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Bob.Color
open LojitaCtx.Posix Bob.Streams

def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def enabled : FreeSys CoreCaps Bool := do
  let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty | return false
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return true
  return !(env.any fun (k,v) => str k == "TERM" && str v == "dumb")

end Bob.Color
