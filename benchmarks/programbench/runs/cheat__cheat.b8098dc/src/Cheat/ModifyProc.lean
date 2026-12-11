import Cheat.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.ModifyProc
open Cheat.Types LojitaCtx.Posix

def close (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

private def waitRound (fd : Fd) : PosixMachine CoreCaps Unit (Ret ExitStatus) :=
  ⟨(), fun _ => do
    match ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc with
    | .ok (some c) => return .inr (.ok c.status)
    | .err .EINTR | .ok none => return .inl ()
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

private def finish (fd : Fd) : Act (Ret ExitStatus) := do
  let r ← runRet (waitRound fd)
  close fd
  return r

private def runInherited (program : String) (argv : List String) : Act (Ret ExitStatus) := do
  let spec : SpawnSpec := {
    program := bytes program, argv := argv.map bytes
    fdMap := [(0, 0), (1, 1), (2, 2)], newProcessGroup := false
  }
  match ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc with
  | .ok child => finish child
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

-- Drain the whole pipe (so the child can finish) but keep only a bounded prefix.
private def drain (fd : Fd) (limit : Nat) : PosixMachine CoreCaps (Nat × Bytes) (Ret Bytes) :=
  ⟨(limit, []), fun (left, rev) => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 8192 none)).toSys hIo with
    | .ok chunk =>
      if chunk.size == 0 then return .inr (.ok rev.reverse)
      if left == 0 then return .inl (0, rev)
      let used := (chunk.data.toList.take left).reverseAux rev
      return .inl (left - chunk.size, used)
    | .err .EINTR => return .inl (left, rev)
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

-- Redirect a child's stdout to a caller-owned descriptor without staging the
-- contents in memory. Used for a local Git bundle (not a transport command).
def toFd (program dir : String) (argv : List String) (env : Env) (outFd : Fd) :
    Act (Ret ExitStatus) := do
  let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
    {access := .readWrite, cloexec := true} 0)).toSys hFs
  match nullRes with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok nullFd =>
    let spec : SpawnSpec := {
      program := bytes program, argv := argv.map bytes, cwd := some (bytes dir)
      envOverride := some (env.map (fun (k, v) => (bytes k, bytes v)))
      fdMap := [(nullFd, 0), (outFd, 1), (nullFd, 2)]
    }
    let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    close nullFd
    match r with
    | .ok child => finish child
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w

-- Fixed plumbing for a noninteractive command. stdout is bounded, stderr and
-- stdin go to /dev/null; every acquired descriptor is released on failure too.
private def captureWith (includeStderr : Bool) (program dir : String) (argv : List String) (env : Env) (limit : Nat := 65536) :
    Act (Ret (ExitStatus × String)) := do
  match ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok (rd, wr) =>
    let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
      {access := .readWrite, cloexec := true} 0)).toSys hFs
    let .ok nullFd := nullRes | do
      close rd
      close wr
      return .err .EIO
    let spec : SpawnSpec := {
      program := bytes program, argv := argv.map bytes, cwd := some (bytes dir)
      envOverride := some (env.map (fun (k, v) => (bytes k, bytes v)))
      fdMap := [(nullFd, 0), (wr, 1), ((if includeStderr then wr else nullFd), 2)]
    }
    let childRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    close wr
    close nullFd
    match childRes with
    | .err e => close rd; return .err e
    | .wouldBlock w => close rd; return .wouldBlock w
    | .ok child =>
      let data ← runRet (drain rd limit)
      close rd
      let status ← finish child
      match data with
      | .ok bs => return status.map (fun s => (s, str bs))
      | .err e => return .err e
      | .wouldBlock w => return .wouldBlock w

def capture (program dir : String) (argv : List String) (env : Env) (limit : Nat := 65536) :=
  captureWith false program dir argv env limit

def captureBoth (program dir : String) (argv : List String) (env : Env) (limit : Nat := 65536) :=
  captureWith true program dir argv env limit

def editorWords := commandWords

def editorSetting (env : Env) (cfg : Config) : String :=
  ([envVal env "VISUAL", envVal env "EDITOR", cfg.editor].find? (!·.isEmpty)).getD ""

private def checkProgram (path : String) : Act (Ret Unit) := do
  match ← statPath path with
  | .ok st =>
    if st.kind != .regular then return .err .EACCES
    FreeSys.call (PolyOp.getAttr (.access none (bytes path) 1 true)).toSys hFs
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private def locate (name : String) : List String → Act (Option String)
  | [] => pure none
  | dir :: rest => do
    let candidate := joinPath dir name
    if dir.startsWith "/" then
      if let .ok () ← checkProgram candidate then return some candidate
    locate name rest

private def forkError (program : String) (e : Errno) :=
  "fork/exec " ++ program ++ ": " ++ errText e

private def exitError : ExitStatus → String
  | .exited n => "exit status " ++ toString n
  | .signaled 1 => "signal: hangup"
  | .signaled 2 => "signal: interrupt"
  | .signaled 9 => "signal: killed"
  | .signaled 15 => "signal: terminated"
  | .signaled n => "signal: " ++ toString n

def launchEditor (env : Env) (cfg : Config) (target : String) : Act Reply := do
  let name :: options := editorWords (editorSetting env cfg)
    | return failMsg "failed to load config: no editor set"
  let bad := fun msg => failMsg ("failed to edit cheatsheet: " ++ msg)
  let mut executable := name
  if name.contains '/' then
    match ← checkProgram name with
    | .err e => return bad (forkError name e)
    | .wouldBlock _ => return bad (forkError name .EIO)
    | .ok _ => pure ()
  else
    let found ← locate name ((envVal env "PATH").splitOn ":")
    let some prog := found
      | return bad ("exec: " ++ reprStr name ++ ": executable file not found in $PATH")
    executable := prog
  let fileArg := if target.startsWith "-" then "./" ++ target else target
  match ← runInherited executable (name :: options ++ [fileArg]) with
  | .ok (.exited 0) => return {}
  | .ok s => return bad (exitError s)
  | .err e => return bad (forkError executable e)
  | .wouldBlock _ => return bad (forkError executable .EIO)

end Cheat.ModifyProc
