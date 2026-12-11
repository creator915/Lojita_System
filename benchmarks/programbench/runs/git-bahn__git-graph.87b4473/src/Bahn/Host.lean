import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Bahn.Types
namespace Bahn.Host
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Bahn.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (x : Bytes) : String := (String.fromUTF8? x.toByteArray).getD ""

def join (dir f : String) : String := dir ++ (if dir.endsWith "/" then "" else "/") ++ f
def osErr (e : Errno) : String :=
  (match e with
   | .ENOENT => "No such file or directory"
   | .ENOTDIR => "Not a directory"
   | .EISDIR => "Is a directory"
   | .EEXIST => "File exists"
   | .EROFS => "Read-only file system"
   | .EACCES => "Permission denied"
   | .ENAMETOOLONG => "File name too long"
   | .ELOOP => "Too many levels of symbolic links"
   | _ => "Input/output error") ++ " (os error " ++ toString e.code ++ ")"

def stat (path : String) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs

def mkdirs (dir : String) : FreeSys CoreCaps (Option Errno) := do
  let mut path := if dir.startsWith "/" then "/" else "."
  for name in dir.splitOn "/" do
    if name.isEmpty then continue
    path := join path name
    let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b path) 0o777))).toSys hFs
    match r with
    | .err .EEXIST | .ok _ => pure ()
    | .err e => return some e
    | _ => return some .EIO
  return none

structure Startup where
  args : List String
  dir : String
  cols : Option Nat
  color : Bool
  now : Int
  deriving Inhabited

def start : FreeSys CoreCaps Startup := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tt ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let tm : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let env := match ev with | .ok xs => xs | _ => []
  let get := fun s => str ((env.lookup (b s)).getD [])
  let xdg := get "XDG_CONFIG_HOME"
  let home := get "HOME"
  let base := if xdg.startsWith "/" then xdg else join home ".config"
  let cols := match tt with | .ok w => some w.cols | _ => none
  return {
    args := match ar with | .ok xs => xs.map str | _ => []
    dir := join base "git-graph/models"
    cols
    color := cols.isSome
    now := match tm with | .ok ns => Int.ofNat (ns / 1000000000) | _ => 0
  }

def emit (o : Output) :=
  (writeAll hIo {fd := 1, remaining := b o.out}).bind fun _ =>
    (writeAll hIo {fd := 2, remaining := b o.err}).map fun _ => o.code

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

-- Git is used for object decoding and revision enumeration only. Arguments
-- are distinct argv fields and no external diff driver or pager is requested.
def spawn (path : String) (skip : Bool) (args : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (r,w) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo | return none
  let .ok nul ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null")
      {access := .readWrite, cloexec := true} 0)).toSys hFs
    | close r
      close w
      return none
  let argv := ["/usr/bin/git", "--no-pager", "--no-replace-objects", "-c", "core.hooksPath=/dev/null",
    "-c", "color.ui=false", "-c", "log.showSignature=false"] ++
    (if skip then ["-c", "safe.directory=*"] else []) ++ ["-C",path] ++ args
  let spec : SpawnSpec := {
    program := b "/usr/bin/git", argv := argv.map b
    envOverride := some [(b "LC_ALL", b "C"), (b "GIT_CONFIG_NOSYSTEM",b "1"),
      (b "GIT_OPTIONAL_LOCKS",b "0"), (b "GIT_TERMINAL_PROMPT",b "0")]
    fdMap := [(nul,0),(w,1),(nul,2)] }
  let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  close nul
  close w
  match ch with
  | .ok pid => return some (pid,r)
  | _ => close r; return none

def git (path : String) (skip : Bool) (args : List String) :=
  (PosixMachine.ofFree (spawn path skip args)).bind fun
  | none => PosixMachine.doneOr (.inl (none : Option String))
  | some (pid,r) => PosixMachine.doneOr <| .inr <|
    (readAll hIo {fd := r, chunkSize := 65536}).bind fun (result,_) =>
      PosixMachine.ofFree (A := Option String) do
        close r
        let child ← FreeSys.call (PolyOp.observe (.childReap pid false)).toSys hProc
        close pid
        match child, result with
        | .ok (some {status := .exited 0, ..}), .ok bs => return some (str bs)
        | _, _ => return none

def loadFile (path : String) :=
  (FsLib.readFileAll hIo hFs (b path)).map fun r => Ret.map str r

def writeFile (path data : String) :=
  FsLib.writeFileTrunc hIo hFs (b path) (b data) 0o666

end Bahn.Host
