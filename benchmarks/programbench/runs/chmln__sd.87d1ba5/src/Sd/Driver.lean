import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Sd.Driver
open LojitaCtx.Posix

def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

-- Keep the selected machine (including its specialized step function) in the
-- driver state. This compiles the pattern once, rather than once per I/O round.
def launch {S : Type} (select : List Bytes → PosixMachine CoreCaps S UInt32) :
    PosixMachine CoreCaps (Option (PosixMachine CoreCaps S UInt32)) UInt32 :=
  ⟨none, fun
    | none => do
      match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
      | .ok args => return .inl (some (select args))
      | _ => return .inr 1
    | some m => do
      match ← m.step m.init with
      | .inr code => return .inr code
      | .inl next => return .inl (some {m with init := next})⟩

end Sd.Driver
