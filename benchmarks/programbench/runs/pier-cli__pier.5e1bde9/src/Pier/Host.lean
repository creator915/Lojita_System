import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Pier.Types
namespace Pier.Host
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Pier.Types

abbrev Env := List (String × String)
abbrev Sys := FreeSys CoreCaps

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

def emit (fd : Fd) (s : String) :=
  writeAll hIo { fd, remaining := b s }

def finish (r : Report) :=
  (emit 1 r.out).andThen ((emit 2 r.err).map fun _ => r.code)

def inputs : Sys (List String × Env × String) := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([], [], "")
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (argv.map str, [], "")
  let env := env.map (fun (k,v) => (str k, str v))
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let term := if let .ok true := tty then (env.lookup "TERM").getD "" else ""
  return (argv.map str, env, if term == "dumb" then "" else term)

def osText (e : Errno) : String :=
  match e with
  | .ENOENT => "No such file or directory"
  | .EIO => "Input/output error"
  | .EPERM => "Operation not permitted"
  | .EACCES => "Permission denied"
  | .EROFS => "Read-only file system"
  | .ENOSPC => "No space left on device"
  | .ENAMETOOLONG => "File name too long"
  | .ELOOP => "Too many levels of symbolic links"
  | .EEXIST => "File exists"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EPIPE => "Broken pipe"
  | .EBADF => "Bad file descriptor"
  | .ENXIO => "No such device or address"
  | .EINTR => "Interrupted system call"
  | _ => "Unknown error " ++ toString e.code

def osError (e : Errno) : String :=
  osText e ++ " (os error " ++ toString e.code ++ ")"

def joinPath (dir file : String) : String :=
  if file.startsWith "/" || dir == "" then file
  else if dir.endsWith "/" then dir ++ file else dir ++ "/" ++ file

def stat (path : String) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs

def existsAt (path : String) : Sys Bool := do
  match ← stat path with
  | .ok _ => return true
  | _ => return false

def close (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def unlink (path : String) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b path) false))).toSys hFs
  return ()

def openPath (path : String) (flags : OpenFlags) (mode := 0o666) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b path) {flags with cloexec := true} mode)).toSys hFs

def tmpFile (dir : String) : Sys (Option (String × Fd)) := do
  let .ok entropy ← FreeSys.call (PolyOp.observe (.entropy 12)).toSys hClock | return none
  let token := entropy.data.foldl (fun x d => x * 256 + d.toNat) 0
  let path := joinPath dir (".pier-" ++ toString token)
  let .ok fd ← openPath path {access := .readWrite, create := true, excl := true} 0o600 | return none
  return some (path, fd)

def resolve (env : Env) (exe : String) : Sys (Ret String) := do
  let paths := ((env.lookup "PATH").getD "/bin:/usr/bin").splitOn ":"
  let mut reason : Errno := .ENOENT
  if exe == "" then return .err reason
  for dir in (if exe.contains '/' then [""] else paths) do
    let path := joinPath dir exe
    match ← stat path with
    | .ok st =>
      if st.kind == .directory || (st.mode &&& 0o111) == 0 then reason := .EACCES
      else return .ok path
    | .err .EACCES => reason := .EACCES
    | _ => pure ()
  return .err reason

def spawn (env : Env) (exe : String) (args : List String)
    (stdin stdout stderr : Fd) : Sys (Ret Fd) := do
  let file ← resolve env exe
  match file with
  | .ok path =>
    let spec : SpawnSpec := {
      program := b path, argv := (exe :: args).map b
      envOverride := some (env.map fun (k,v) => (b k, b v))
      fdMap := [(stdin,0), (stdout,1), (stderr,2)]
      newProcessGroup := false
    }
    FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  | .err e => return .err e
  | _ => return .err .EAGAIN

def reap (fd : Fd) : Sys Nat := do
  let result ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
  close fd
  match result with
  | .ok (some {status := .exited n, ..}) => return n
  | .ok (some {status := .signaled sig, ..}) => return 128 + sig
  | _ => return 1

end Pier.Host
