import Hush.Raw
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Hush.CmdFS
open LojitaCtx.Posix

abbrev Act := FreeSys CoreCaps
abbrev SysR (α : Type) := Act (Except Errno α)
abbrev Env := List (Bytes × Bytes)

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def procCap : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes := Hush.Raw.encode
def decode (bs : ByteArray) := Hush.Raw.decode bs.data.toList

def envVal (env : Env) (key : String) : Option String :=
  (env.lookup (bytes key)).map (fun v => decode v.toByteArray)

def putEnv (env : Env) (key value : String) : Env :=
  (bytes key, bytes value) :: env.filter (fun p => p.1 != bytes key)

-- Finite trees cannot retry an infinite sequence of interruptions.
def syscall {α : Type} (action : Act (Ret α)) (retries : Nat := 32) : Act (Except Errno α) := do
  match ← action with
  | .ok v => return .ok v
  | .err .EINTR =>
    match retries with
    | 0 => return .error .EINTR
    | n+1 => syscall action n
  | .err e => return .error e
  | .wouldBlock _ => return .error .EAGAIN

def getEnv : Act (Except Errno Env) := syscall (FreeSys.call (PolyOp.getAttr .environ).toSys envCap)

def openFd (path : String) (flags : OpenFlags) (mode : Nat := 0) : Act (Except Errno Fd) :=
  if path.contains '\x00' then pure (.error .EINVAL)
  else syscall (FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {flags with cloexec := true} mode)).toSys fsCap)

def closeFd (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap
  pure ()

def statPath (path : String) (follow : Bool := true) : Act (Except Errno StatObs) :=
  if path.contains '\x00' then pure (.error .EINVAL)
  else syscall (α := StatObs) (FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) follow))).toSys fsCap)

def accessPath (path : String) (mode : Nat) : Act (Except Errno Unit) :=
  syscall (FreeSys.call (PolyOp.getAttr (.access none (bytes path) mode true)).toSys fsCap)

def chdir (path : String) : Act (Except Errno Unit) :=
  if path.contains '\x00' then pure (.error .EINVAL)
  else syscall (FreeSys.call (PolyOp.setAttr (.chdir (.path (bytes path)))).toSys fsCap)

def pipeFds : Act (Except Errno (Fd × Fd)) := syscall (FreeSys.call (PolyOp.acquire (.pipe false true)).toSys ioCap)

-- Use separate, immediately unlinked files for the two captures. Neither child's
-- stream can fill a pipe while the parent waits for a different stream or child.
private def createSpool : Nat → Act (Except Errno Fd)
  | 0 => pure (.error .EEXIST)
  | n+1 => do
    let .ok salt ← syscall (α := ByteArray) (FreeSys.call (PolyOp.observe (.entropy 16)).toSys clockCap)
      | return .error .EIO
    let path := "/tmp/.hush-" ++ String.intercalate "-" (salt.data.toList.map (fun b => toString b.toNat))
    match ← openFd path {access := .readWrite, create := true, excl := true, nofollow := true} 0o600 with
    | .error .EEXIST => createSpool n
    | .error e => return .error e
    | .ok fd =>
      match ← syscall (FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes path) false))).toSys fsCap) with
      | .ok _ => return .ok fd
      | .error e => closeFd fd; return .error e

def spool := createSpool 16

private def writeLoop (fd : Fd) (data : ByteArray) (off : Nat) (budget : Nat) : Act (Except Errno Unit) := do
  if off >= data.size then return .ok ()
  match budget with
  | 0 => return .error .EIO
  | k+1 =>
    let chunk := data.extract off (min data.size (off + 65536))
    match ← syscall (α := Nat) (FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys ioCap) with
    | .error e => return .error e
    | .ok n =>
      if n == 0 || n > chunk.size then return .error .EIO
      writeLoop fd data (off+n) k

def writeData (fd : Fd) (data : ByteArray) : Act (Except Errno Unit) := writeLoop fd data 0 data.size

def hereFile (s : String) : Act (Except Errno Fd) := do
  match ← spool with
  | .error e => return .error e
  | .ok fd =>
    match ← writeData fd (bytes s).toByteArray with
    | .ok () =>
      match ← syscall (FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys ioCap) with
      | .ok _ => return .ok fd
      | .error e => closeFd fd; return .error e
    | .error e => closeFd fd; return .error e

private def readLoop (fd size off : Nat) (acc : ByteArray) (budget : Nat) : Act (Except Errno String) := do
  if off >= size then return .ok (decode acc)
  match budget with
  | 0 => return .error .EIO
  | k+1 =>
    let count := min 65536 (size - off)
    match ← syscall (α := ByteArray) (FreeSys.call (PolyOp.observe (.stream fd count (some off))).toSys ioCap) with
    | .error e => return .error e
    | .ok bs =>
      if bs.size == 0 then return .ok (decode acc)
      if bs.size > count then return .error .EIO
      readLoop fd size (off + bs.size) (acc ++ bs) k

def readSpool (fd : Fd) : Act (Except Errno String) := do
  match ← syscall (α := StatObs) (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap) with
  | .ok st => readLoop fd st.size 0 ByteArray.empty st.size
  | .error e => return .error e

private def dirLoop (fd : Fd) (acc : List String) : Nat → Act (Except Errno (List String))
  | 0 => pure (.error .ERANGE)
  | n+1 => do
    match ← syscall (α := List DirEntry) (FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys fsCap) with
    | .error e => return .error e
    | .ok [] => return .ok acc.reverse
    | .ok ents =>
      let acc := ents.foldl (fun a e => if e.name == [46] || e.name == [46,46] then a
        else (decode e.name.toByteArray) :: a) acc
      dirLoop fd acc n

def dirNames (path : String) : Act (Except Errno (List String)) := do
  match ← openFd path {directory := true} with
  | .error e => return .error e
  | .ok fd =>
    let result ← dirLoop fd [] 65536
    closeFd fd
    return result

def errorText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .EEXIST => "File exists"
    | .EBADF => "Bad file descriptor"
    | .EINVAL => "Invalid argument"
    | .EIO => "Input/output error"
    | .EPIPE => "Broken pipe"
    | .EINTR => "Interrupted system call"
    | .EAGAIN => "Resource temporarily unavailable"
    | .ENOSPC => "No space left on device"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EROFS => "Read-only file system"
    | .EMFILE => "Too many open files"
    | .other 8 => "Exec format error"
    | _ => "OS error"
  msg ++ " (os error " ++ toString e.code ++ ")"

end Hush.CmdFS

