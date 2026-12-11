import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Hush.Types
import Hush.CmdFS
import Hush.CmdWords
import Hush.CmdPlan
import Hush.Command
import Hush.CmdWire
namespace Hush.Async
open LojitaCtx.Posix Hush.Types Hush.CmdFS Hush.CmdWords Hush.Command Hush.CmdWire

private def marker := bytes "hush:internal:command-worker"

def isWorker : FreeSys CoreCaps Bool := do
  match ← syscall (α := Bytes) (FreeSys.call (PolyOp.getAttr .argv0).toSys envCap) with
  | .ok arg0 => return arg0 == marker
  | .error _ => return false

-- Sources are CLOEXEC and strictly above *both* child destinations. This
-- works even for identity dup2 on a CLOEXEC fd, a swap of 3/4, or closed stdio.
private def highSpool : Act (Except Errno Fd) := do
  match ← spool with
  | .error e => return .error e
  | .ok fd =>
    if fd > 4 then return .ok fd
    let r ← syscall (FreeSys.call (PolyOp.acquire (.dupFrom fd 5 true)).toSys ioCap)
    closeFd fd
    return r

private def launch (req : Fd) (payload : ByteArray) (envOverride : Option Env) : Act (Except Errno (Fd × Fd)) := do
  match ← writeData req payload with
  | .error e => return .error e
  | .ok () =>
    match ← highSpool with
    | .error e => return .error e
    | .ok reply =>
      let spec : SpawnSpec := {
        program := bytes "/proc/self/exe", argv := [marker], envOverride,
        fdMap := [(0,0),(1,1),(2,2),(req,3),(reply,4)], newProcessGroup := true }
      match ← syscall (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap) with
      | .ok child => return .ok (child,reply)
      | .error e => closeFd reply; return .error e

-- Snapshots the pure resolver, not the glob results, cwd changes, redirections
-- or exit statuses. Nothing in this path runs a stage, waits or reads a reply.
def start (cmd : Node) (resolve : Resolver) (file : String) (envOverride : Option Env) :
    FreeSys CoreCaps (Except String (Fd × Fd)) := do
  if (envOverride.getD []).any (fun (k,v) => k.contains 0 || k.contains 61 || v.contains 0) then
    return .error "invalid async command environment"
  match encodeRequest cmd resolve file with
  | .error msg => return .error msg
  | .ok payload =>
    match ← highSpool with
    | .error e => return .error (errorText e)
    | .ok req =>
      let r ← launch req payload envOverride
      closeFd req
      match r with
      | .ok h => return .ok h
      | .error e => return .error (errorText e)

-- Use stat + pread, independent of the inherited open-file-description offset.
-- A short but nonempty read is progress. Premature EOF is a transport failure.
private def spoolSize (fd : Fd) : Act (Except String Nat) := do
  match ← syscall (α := StatObs) (FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap) with
  | .error e => return .error (errorText e)
  | .ok st =>
    if st.kind != .regular || st.nlink != 0 then return .error "expected unlinked regular spool"
    if st.size > maxFrame then return .error "oversized spool"
    return .ok st.size

private def readBytes (fd size off : Nat) (acc : ByteArray) (budget : Nat) :
    Act (Except String ByteArray) := do
  if off == size then return .ok acc
  match budget with
  | 0 => return .error "spool read made no progress"
  | k+1 =>
    let count := min (size - off) 65536
    match ← syscall (α := ByteArray) (FreeSys.call (PolyOp.observe (.stream fd count (some off))).toSys ioCap) with
    | .error e => return .error (errorText e)
    | .ok bs =>
      if bs.size == 0 || bs.size > count then return .error "unexpected spool read length"
      readBytes fd size (off + bs.size) (acc ++ bs) k

private def readFrame {α : Type} (fd : Fd) (parse : ByteArray → Option α) : Act (Except String α) := do
  match ← spoolSize fd with
  | .error e => return .error e
  | .ok size =>
    match ← readBytes fd size 0 ByteArray.empty size with
    | .error e => return .error e
    | .ok b =>
      match parse b with
      | none => return .error "malformed frame"
      | some v => return .ok v

private def fault (detail : String) (code : Nat := 125) : CmdResult :=
  let message := "async command worker: " ++ detail
  {status := code, message, failures := [⟨code, message, {}, false⟩]}

private def publish (r : CmdResult) : Act UInt32 := do
  let (code, payload) := match encodeResult r with
    | .ok b => (r.status % 256, Except.ok b)
    | .error e => (125, encodeResult (fault e))
  match payload with
  | .error _ => return 125
  | .ok b =>
    match ← writeData 4 b with
    | .ok () => return UInt32.ofNat code
    | .error _ => return 125

private def serve : Act UInt32 := do
  let .ok 0 ← spoolSize 4 | closeFd 3; return 125
  -- fd 3 is closed before any command runs; fd 4 must not reach exec'd stages.
  let .ok () ← syscall (FreeSys.call (PolyOp.setAttr (.cloexec 4 true)).toSys ioCap)
    | closeFd 3; return 125
  let req ← readFrame 3 decodeRequest
  closeFd 3
  match req with
  | .error e => publish (fault e)
  | .ok r =>
    let cmd := Node.mk r.cmd.tag "{" r.cmd.pos r.cmd.kids
    publish (← runChecked cmd r.resolve r.file)

def worker : FreeSys CoreCaps UInt32 := do
  let code ← serve
  closeFd 4
  return code

private def reap (child : Fd) : Act (Except Errno ExitStatus) := do
  match ← syscall (α := Option ChildReap) (FreeSys.call (PolyOp.observe (.childReap child false)).toSys procCap) with
  | .ok (some c) => return .ok c.status
  | .ok none => return .error .EIO
  | .error e => return .error e

private def terminate (child : Fd) : Act Unit := do
  let _ ← syscall (FreeSys.call (PolyOp.mutate (.signalChild child 9 true)).toSys procCap)
  let _ ← reap child
  pure ()

private def release (handle : Fd × Fd) : Act Unit := do
  closeFd handle.1
  closeFd handle.2

-- Both join and abort consume the pair. Store/remove it once at the language
-- level; a consumed numeric fd may later identify an entirely different job.
def abort (handle : Fd × Fd) : FreeSys CoreCaps Unit := do
  terminate handle.1
  release handle

def join (handle : Fd × Fd) : FreeSys CoreCaps CmdResult := do
  let exit ← reap handle.1
  let r ← match exit with
    | .error e => do
      if e != .ECHILD then terminate handle.1
      pure (fault (errorText e))
    | .ok (.signaled s) => pure (fault ("terminated by signal " ++ toString s) (128 + s))
    | .ok (.exited code) => do
      match ← readFrame handle.2 decodeResult with
      | .error e => pure (fault ("exit " ++ toString code ++ ": " ++ e) (if code == 0 then 125 else code))
      | .ok result =>
        if result.status % 256 == code then pure result
        else pure (fault "reply status does not match worker exit")
  release handle
  return r

end Hush.Async
