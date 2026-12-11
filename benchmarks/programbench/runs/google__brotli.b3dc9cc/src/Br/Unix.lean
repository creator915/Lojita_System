import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Br.Unix
open LojitaCtx.Posix

abbrev Sys := FreeSys CoreCaps

def hIo   : .fdIoCap ∈ CoreCaps := .head _
def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty  : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hTime : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv  : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList

def osError : Errno → String
  | .ENOENT => "No such file or directory"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EACCES => "Permission denied"
  | .EEXIST => "File exists"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EMFILE => "Too many open files"
  | .ENOSPC => "No space left on device"
  | .ESPIPE => "Illegal seek"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ENAMETOOLONG => "File name too long"
  | .ELOOP => "Too many levels of symbolic links"
  | .EPERM => "Operation not permitted"
  | .ENXIO => "No such device or address"
  | e => "Error " ++ toString e.code

def ofRet {α} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

def getArgs : Sys (List String) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return []
  return args.map fun s => String.fromUTF8! s.toByteArray

def invokedAs : Sys String := do
  let .ok arg ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv | return "executable"
  let path := String.fromUTF8? arg.toByteArray
  return ((path.getD "executable").splitOn "/").getLast?.getD "executable"

def openIn (s : String) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b s) {cloexec := true} 0)).toSys hFs

def openOut (s : String) (force : Bool) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b s)
    {access := .writeOnly, create := true, excl := !force, trunc := force, cloexec := true} 0o600)).toSys hFs

def closeFd (fd : Fd) : Sys (Ret Unit) := FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
def closeFile (path : Option String) (fd : Fd) : Sys (Ret Unit) :=
  if path.isSome then closeFd fd else pure (.ok ())
def statFd (fd : Fd) : Sys (Ret StatObs) := FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
def readChunk (fd : Fd) : Sys (Ret ByteArray) := FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
def writeChunk (fd : Fd) (bs : ByteArray) : Sys (Ret Nat) := FreeSys.call (PolyOp.mutate (.stream fd bs none)).toSys hIo
def isTty (fd : Fd) : Sys Bool := do
  let .ok v ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty | return false
  return v
def clockNs : Sys Nat := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hTime | return 0
  return ns
def unlink (s : String) : Sys (Ret Unit) := FreeSys.call (PolyOp.mutate (.graph (.unlink none (b s) false))).toSys hFs
def cleanFile (path : Option String) : Sys Unit := do
  let some s := path | return ()
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b s) false))).toSys hFs | return ()
  if st.kind == .regular || st.kind == .symlink then
    let _ ← unlink s
    return ()
def copyAttrs (outPath : String) (st : StatObs) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none (b outPath)) (st.mode % 512))).toSys (by change Cap.fsPathCap ∈ CoreCaps; exact hFs)
  let _ ← FreeSys.call (PolyOp.setAttr
    (.utimes none (some (b outPath)) (.ns st.atimeNs) (.ns st.mtimeNs) true)).toSys hFs
  return ()

private def putAux (fd : Fd) (bs : ByteArray) : Nat → Nat → Sys Unit
  | 0, _ => pure ()
  | k+1, off => do
    if off >= bs.size then return ()
    match ← writeChunk fd (bs.extract off bs.size) with
    | .ok n => if n == 0 then return () else putAux fd bs k (off+n)
    | .err .EINTR => putAux fd bs k off
    | _ => return ()

def put (fd : Fd) (s : String) : Sys Unit := putAux fd s.toUTF8 (s.utf8ByteSize+8) 0
def err (s : String) : Sys Unit := put 2 (s ++ "\n")

end Br.Unix

