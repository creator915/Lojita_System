import FdFind.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace FdFind.OutProc

open FdFind.Types LojitaCtx.Posix

abbrev Act (α : Type) := FreeSys CoreCaps α

def closeFd (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def candidates (rt : RunEnv) (prog : String) : List String :=
  if prog.contains '/' then [prog] else
    (((rt.var "PATH").getD "/bin:/usr/bin").splitOn ":").map (fun dir => joinPath dir prog)

private def findProgram (why : Errno) : List String → Act (Except Errno String)
  | [] => return .error why
  | path :: rest => do
    let p := bytes path
    match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs with
    | .ok st =>
      if st.kind != .regular then return ← findProgram .EACCES rest
      match ← FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs with
      | .ok _ => return .ok path
      | .err .EINTR => return .error .EINTR
      | _ => return ← findProgram .EACCES rest
    | .err .EINTR => return .error .EINTR
    | .err .EACCES => return ← findProgram .EACCES rest
    | _ => return ← findProgram why rest

structure PipeRead where
  fd : Option Fd := none
  rev : List ByteArray := []
  deriving Inhabited

structure Child where
  handle : Fd
  out : PipeRead := {}
  err : PipeRead := {}
  deriving Inhabited

private def errOfRet : Ret α → Errno
  | .err e => e
  | .wouldBlock _ => .EAGAIN
  | .ok _ => .EIO

private def spawnAt (path : String) (argv : List String) (maps : List (Fd × Fd)) : Act (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.spawnChild {
    program := bytes path, argv := argv.map bytes, fdMap := maps, newProcessGroup := false
  })).toSys hProc

/-- In the parallel executor the child writes blocking pipes and the parent drains
    both streams. All intermediate descriptors are closed on every setup failure. -/
private def captured (path : String) (argv : List String) : Act (Except Errno Child) := do
  let nullRes ← FreeSys.call
    (PolyOp.acquire (.openFile none (bytes "/dev/null") {cloexec := true} 0)).toSys hFs
  let .ok nfd := nullRes | return .error (errOfRet nullRes)
  let outRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let .ok (ro, wo) := outRes | do
    closeFd nfd
    return .error (errOfRet outRes)
  let errRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  let .ok (re, we) := errRes | do
    closeFd nfd
    closeFd wo
    closeFd ro
    return .error (errOfRet errRes)
  let r ← spawnAt path argv [(nfd,0),(wo,1),(we,2)]
  closeFd we
  closeFd wo
  closeFd nfd
  match r with
  | .ok fd => return .ok ⟨fd, ⟨some ro,[]⟩, ⟨some re,[]⟩⟩
  | _ =>
    closeFd re
    closeFd ro
    return .error (errOfRet r)

def start (rt : RunEnv) (details capture : Bool) (argv : List String) : Act (Except Errno Child) := do
  let prog := argv.headD ""
  if prog.isEmpty then return .error .ENOENT
  let paths := if details then ["/usr/bin/ls", "/bin/ls"] else candidates rt prog
  match ← findProgram .ENOENT paths with
  | .error e => return .error e
  | .ok path =>
    if capture then return ← captured path argv
    let res ← spawnAt path argv [(0,0),(1,1),(2,2)]
    match res with
    | .ok h => return .ok {handle := h}
    | _ => return .error (errOfRet res)

def startError (name : String) (err : Errno) : String :=
  match err with
  | .ENOENT | .ENOTDIR => "[fd error]: Command not found: " ++ name ++ "\n"
  | .EACCES => "[fd error]: Problem while executing command: Permission denied (os error 13)\n"
  | _ => "[fd error]: Could not execute command '" ++ name ++ "' (os error " ++ toString err.code ++ ")\n"

end FdFind.OutProc
