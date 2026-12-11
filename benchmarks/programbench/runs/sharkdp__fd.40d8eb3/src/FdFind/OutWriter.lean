import FdFind.Types
import LojitaCtx.Io.Buf
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
namespace FdFind.OutWriter

open FdFind.Types LojitaCtx.Io LojitaCtx.Posix

def writer (fd : Fd) (b : Bytes) : WriteProgress := .ready { fd, remaining := b }

/-- Resume at the exact unwritten suffix on both short writes and a transiently
    non-writable stdout/stderr. A completed zero-byte write on nonempty data is an error. -/
def pump (w : WriteProgress) : FreeSys CoreCaps (WriteProgress ⊕ Ret Unit) :=
  match writeStep hIo w with
  | .ask op h cont => do
    let reply ← FreeSys.call op h
    return .inl (cont reply)
  | .done (.wouldBlock _, left) | .done (.err .EAGAIN, left) => do
    match ← FreeSys.call (PolyOp.await (.poll [{fd := left.fd, events := 4}] none false)).toSys hIo with
    | .err .EINTR | .wouldBlock _ => return .inl w
    | .ok _ => return .inl (.ready left)
    | .err e => return .inr (.err e)
  | .done (r, _) => return .inr r

end FdFind.OutWriter
