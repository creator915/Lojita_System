import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace I3Style.Platform

open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD "�"

abbrev Free := FreeSys CoreCaps
abbrev Machine := PosixMachine CoreCaps
abbrev Result := Except String

def osError (e : Errno) : String :=
  let desc := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EEXIST => "File exists"
    | .EINVAL => "Invalid argument"
    | .EINTR => "Interrupted system call"
    | .EPIPE => "Broken pipe"
    | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system"
    | .EIO => "Input/output error"
    | .EBADF => "Bad file descriptor"
    | .ECHILD => "No child processes"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EMFILE => "Too many open files"
    | .EAGAIN => "Resource temporarily unavailable"
    | .other 8 => "Exec format error"
    | _ => "System error"
  desc ++ " (os error " ++ toString e.code ++ ")"

def asResult {α : Type} : Ret α → Result α
  | .ok a => .ok a
  | .err e => .error (osError e)
  | .wouldBlock _ => .error (osError .EAGAIN)

def close (fd : Fd) : Free Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def join (dir path : String) : String :=
  if dir.isEmpty then path
  else if dir.endsWith "/" then dir ++ path else dir ++ "/" ++ path

def args : Free (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs => return xs.map str
  | _ => return []

def executableName : Free String := do
  match ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv with
  | .ok raw => return (((str raw).splitOn "/").getLast?.filter (!·.isEmpty)).getD "executable"
  | _ => return "executable"

structure Env where
  home : Option String := none
  xdgHome : Option String := none
  xdgDirs : List String := []
  path : List String := ["/bin", "/usr/bin"]
  tmp : String := "/tmp"
  deriving Inhabited

def getEnv : Free Env := do
  match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with
  | .ok fields =>
    let get := fun k => (fields.lookup (b k)).map str
    let nonempty := fun (key : String) => (get key).filter (!·.isEmpty)
    return {
      home := nonempty "HOME"
      xdgHome := nonempty "XDG_CONFIG_HOME"
      xdgDirs := ((nonempty "XDG_CONFIG_DIRS").getD "/etc/xdg").splitOn ":"
      path := ((get "PATH").getD "/bin:/usr/bin").splitOn ":"
      tmp := (nonempty "TMPDIR").getD "/tmp"
    }
  | _ => return {}

def regular (path : String) : Free Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs with
  | .ok st => return st.kind == .regular
  | _ => return false

def firstFile : List String → Free (Option String)
  | [] => pure none
  | p :: ps => do if ← regular p then return some p else firstFile ps

def configs (env : Env) : List String :=
  let xdg := env.xdgHome.orElse (fun _ => env.home.map (join · ".config"))
  (xdg.map (join · "i3/config")).toList ++ (env.home.map (join · ".i3/config")).toList ++
    ((env.xdgDirs.filter (!·.isEmpty)).map (join · "i3/config")) ++ ["/etc/i3/config"]

def readText (path : String) :=
  (FsLib.readFileAll hIo hFs (b path)).map fun r => do
    let bs ← asResult r
    match String.fromUTF8? bs.toByteArray with
    | some s => return s
    | none => .error "stream did not contain valid UTF-8"

def writeText (path data : String) :=
  (FsLib.writeFileTrunc hIo hFs (b path) (b data)).map asResult

def emit (fd : Fd) (s : String) :=
  (writeAll hIo {fd, remaining := b s}).map fun r => asResult r.1

def unlink (path : String) : Free (Result Unit) := do
  return asResult (← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b path) false))).toSys hFs)

end I3Style.Platform
