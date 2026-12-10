import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Eva.Console
open LojitaCtx.Posix

def hIo : .fdIoCap ∈ CoreCaps := .head _

def waitReady {S A : Type} (state : S) (fd mask : Nat) (onError : A) :
    FreeSys CoreCaps (S ⊕ A) := do
  match ← FreeSys.call (PolyOp.await (.poll [{fd, events := mask}] none false)).toSys hIo with
  | .ok _ | .err .EINTR | .wouldBlock _ => return .inl state
  | .err _ => return .inr onError

-- A nonzero whole part has no finite positional expansion in radix one.
-- The reference emits no digits or completion in this case. Represent that
-- observation by an interruptible wait, not a busy integer-conversion loop.
def pending {S : Type} (state : S) : FreeSys CoreCaps (S ⊕ UInt32) := do
  match ← FreeSys.call (PolyOp.await (.poll [] none false)).toSys hIo with
  | .ok _ | .wouldBlock _ => return .inl state
  | .err .EINTR => return .inr 130
  | .err _ => return .inr 1

def complete (code : Option UInt32) : PosixMachine CoreCaps Unit UInt32 :=
  ⟨(), fun _ => match code with | some n => pure (.inr n) | none => pending ()⟩

end Eva.Console
