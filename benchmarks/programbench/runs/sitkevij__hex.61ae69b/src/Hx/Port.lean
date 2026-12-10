import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Hx.Port
open LojitaCtx.Posix

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

structure Host where
  prog : String
  args : List String
  noColor : Bool
  colorTerminal : Bool

def launchInfo : FreeSys CoreCaps Host := do
  let r0 ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let prog := match r0 with
    | .ok b => ((String.fromUTF8? b.toByteArray).getD "executable").splitOn "/" |>.getLastD "executable"
    | _ => "executable"
  let ra ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let args := match ra with
    | .ok bs => bs.map (fun b => (String.fromUTF8? b.toByteArray).getD "�")
    | _ => []
  let re ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let noColor := match re with
    | .ok es => es.any (fun kv => kv.1 == bytes "NO_COLOR")
    | _ => false
  let rt ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let tty := match rt with | .ok v => v | _ => false
  return ⟨prog, args, noColor, tty⟩

structure Source where
  fd : Fd
  owned : Bool

def openInput (path : Option String) : FreeSys CoreCaps (Ret Source) := do
  match path with
  | none => return .ok ⟨0, false⟩
  | some p =>
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes p) {cloexec := true} 0)).toSys hFs
    return r.map (fun fd => ⟨fd, true⟩)

def closeInput (s : Source) : FreeSys CoreCaps Unit := do
  if s.owned then
    let _ ← FreeSys.call (PolyOp.release (.fd s.fd)).toSys hIo
    return ()
  else return ()

def readChunk (s : Source) (n : Nat) : FreeSys CoreCaps (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream s.fd n none)).toSys hIo

def writeChunk (fd : Fd) (b : ByteArray) : FreeSys CoreCaps (Ret Nat) :=
  FreeSys.call (PolyOp.mutate (.stream fd b none)).toSys hIo

def errName : Errno → String
  | .EPERM => "Operation not permitted"
  | .ENOENT => "No such file or directory"
  | .ESRCH => "No such process"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | .ENXIO => "No such device or address"
  | .EBADF => "Bad file descriptor"
  | .ECHILD => "No child processes"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EACCES => "Permission denied"
  | .EEXIST => "File exists"
  | .EXDEV => "Invalid cross-device link"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EMFILE => "Too many open files"
  | .ENOTTY => "Inappropriate ioctl for device"
  | .ENOSPC => "No space left on device"
  | .ESPIPE => "Illegal seek"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ERANGE => "Numerical result out of range"
  | .ENAMETOOLONG => "File name too long"
  | .ENOSYS => "Function not implemented"
  | .ENOTEMPTY => "Directory not empty"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENOTSOCK => "Socket operation on non-socket"
  | .EOPNOTSUPP => "Operation not supported"
  | .EADDRINUSE => "Address already in use"
  | .EISCONN => "Transport endpoint is already connected"
  | .ENOTCONN => "Transport endpoint is not connected"
  | .ETIMEDOUT => "Connection timed out"
  | .ECONNREFUSED => "Connection refused"
  | .other n => "Unknown error " ++ toString n

def diagnostic (e : Errno) : String :=
  "error: " ++ errName e ++ " (os error " ++ toString e.code ++ ")\n"

def precisionError : FreeSys CoreCaps String := do
  let r ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let pid := match r with | .ok s => " (" ++ toString s.pid ++ ")" | _ => ""
  return "\nthread 'main'" ++ pid ++ " panicked at src/function_output.rs:71:32:\nFormatting argument out of range\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

end Hx.Port
