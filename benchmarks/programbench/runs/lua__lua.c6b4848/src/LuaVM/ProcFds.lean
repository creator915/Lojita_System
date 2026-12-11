import LuaVM.Types
import LuaVM.ProcCmd
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace LuaVM.ProcFds
open LuaVM.Types LuaVM.ProcCmd LojitaCtx.Posix

abbrev F := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def attempt {α : Type} (action : F (Ret α)) : Nat → F (Except Errno α)
  | 0 => pure (.error .EINTR)
  | fuel+1 => do
    match ← action with
    | .ok a => return .ok a
    | .err .EINTR => attempt action fuel
    | .err e => return .error e
    | .wouldBlock _ => return .error .EAGAIN

def release (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def releaseAll : List Fd → F Unit
  | [] => pure ()
  | fd :: more => do release fd; releaseAll more

-- Keep sources distinct from all child destinations, even if the parent had
-- holes among 0,1,2. close(2) is deliberately never retried by number.
private def aboveStdio (fd : Fd) : F (Except Errno Fd) := do
  if fd >= 3 then return .ok fd
  let result ← attempt (FreeSys.call (PolyOp.acquire (.dupFrom fd 3 true)).toSys hIo) 8
  release fd
  return result

private def opened (path : String) (fl : OpenFlags) (mode : Nat) : F (Except Errno Fd) :=
  attempt (FreeSys.call (PolyOp.acquire (.openFile none (textBytes path) fl mode)).toSys hFs) 8

private def spool : Nat → F (Except Errno Fd)
  | 0 => pure (.error .EEXIST)
  | n+1 => do
    let random ← attempt (FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClock) 8
    match random with
    | .error e => return .error e
    | .ok bytes =>
      if bytes.size != 16 then return .error .EIO
      let tag := String.intercalate "-" (bytes.data.toList.map (fun b => toString b.toNat))
      let name := "/tmp/.luavm-" ++ tag
      let fd ← opened name {access := .readWrite, create := true, excl := true,
                             nofollow := true, cloexec := true} 0o600
      match fd with
      | .error .EEXIST => spool n
      | .error e => return .error e
      | .ok f =>
        let u ← attempt (FreeSys.call (PolyOp.mutate (.graph (.unlink none (textBytes name) false))).toSys hFs) 16
        match u with
        | .ok _ => aboveStdio f
        | .error e => release f; return .error e

private def endpoint (target : Nat) (append : Bool) (path : String) : F (Except Errno Fd) := do
  let input := target == 0
  let fl : OpenFlags := {
    access := if input then .readOnly else .writeOnly
    create := !input && path != "/dev/null"
    append := append
    nonblock := true
    nofollow := true
    cloexec := true }
  match ← opened path fl 0o666 with
  | .error e => return .error e
  | .ok fd =>
    if path != "/dev/null" then
      match ← attempt (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo) 8 with
      | .error e => release fd; return .error e
      | .ok st =>
        if st.kind != .regular then release fd; return .error .EINVAL
      if !input && !append then
        match ← attempt (FreeSys.call (PolyOp.setAttr (.truncate fd 0)).toSys hFs) 8 with
        | .error e => release fd; return .error e
        | .ok _ => pure ()
    aboveStdio fd

structure Ports where
  inBase : Fd
  outCap : Fd
  errCap : Fd
  input : Fd
  output : Fd
  error : Fd
  extras : List Fd := []

def Ports.dropAfterSpawn (p : Ports) := p.inBase :: p.extras
def Ports.all (p : Ports) := p.outCap :: p.errCap :: p.dropAfterSpawn

private def overlay (p : Ports) : List Redir → F (Except Errno Ports)
  | [] => pure (.ok p)
  | .copy fd src :: rs =>
    let source := if src == 1 then p.output else p.error
    overlay (if fd == 1 then {p with output := source} else {p with error := source}) rs
  | .file fd append path :: rs => do
    match ← endpoint fd append path with
    | .error e => releaseAll p.all; return .error e
    | .ok f =>
      let p := {p with extras := f :: p.extras}
      overlay (if fd == 0 then {p with input := f} else if fd == 1 then {p with output := f}
               else {p with error := f}) rs

def prepare (p : Plan) (haveInput : Bool) : F (Except Errno Ports) := do
  match ← (if haveInput then spool 8 else endpoint 0 false "/dev/null") with
  | .error e => return .error e
  | .ok i =>
    match ← spool 8 with
    | .error e => release i; return .error e
    | .ok o =>
      match ← spool 8 with
      | .error e => releaseAll [o,i]; return .error e
      | .ok e => overlay {inBase := i, outCap := o, errCap := e, input := i, output := o, error := e} p.redirects

private def spawnList (argv : List Bytes) (fds : List (Fd × Fd)) (last : Errno) :
    List String → F (Except Errno Fd)
  | [] => pure (.error last)
  | bin :: bins => do
    -- Do not inherit loader hooks or environment-based command wrappers.
    let spec : SpawnSpec := {
      program := textBytes bin, argv, fdMap := fds,
      envOverride := some [(textBytes "LC_ALL",textBytes "C"),(textBytes "PATH",textBytes "/usr/bin:/bin")],
      newProcessGroup := true}
    match ← attempt (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc) 8 with
    | .error .ENOENT | .error .ENOTDIR => spawnList argv fds last bins
    | .error .EACCES => spawnList argv fds .EACCES bins
    | r => return r

def spawn (p : Plan) (ports : Ports) : F (Except Errno Fd) :=
  spawnList (p.argv.map textBytes) [(ports.input,0),(ports.output,1),(ports.error,2)] .ENOENT p.candidates

end LuaVM.ProcFds
