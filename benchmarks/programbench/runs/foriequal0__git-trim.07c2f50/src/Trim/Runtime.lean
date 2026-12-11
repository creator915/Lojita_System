import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import Trim.Types
import Trim.Flow
namespace Trim.Runtime
open LojitaCtx.Posix LojitaCtx.Io Trim.Types Trim.Flow

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def fromBytes (s : Bytes) := (String.fromUTF8? s.toByteArray).getD ""

def closeFd (f : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys hIo
  return ()

structure Child where
  pidFd : Fd
  outFd : Fd
  errFd : Fd
  out : ByteArray := ByteArray.empty
  err : ByteArray := ByteArray.empty
  outDone : Bool := false
  errDone : Bool := false

-- The parent holds the two read ends and the lifecycle fd. No shell or
-- command line evaluation; all user-derived Git names are distinct argv entries.
def spawnGit (args : List String) : FreeSys CoreCaps (Option Child) := do
  let .ok (o, wo) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return none
  let .ok (e, we) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | closeFd o
      closeFd wo
      return none
  let .ok input ← FreeSys.call
    (PolyOp.acquire (.openFile none (b "/dev/null") { cloexec := true } 0)).toSys hFs
    | closeFd o
      closeFd wo
      closeFd e
      closeFd we
      return none
  let spec : SpawnSpec := {
    program := b "/usr/bin/git"
    argv := (["git", "--no-pager", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false"] ++ args).map b
    fdMap := [(input, 0), (wo, 1), (we, 2)]
  }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd input
  closeFd wo
  closeFd we
  match r with
  | .ok pidFd => return some { pidFd, outFd := o, errFd := e }
  | _ =>
    closeFd o
    closeFd e
    return none

def drainFd (fd : Fd) (buf : ByteArray) : FreeSys CoreCaps (ByteArray × Bool) := do
  match ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo with
  | .ok chunk => return (buf.append chunk, chunk.size == 0)
  | .err .EINTR | .wouldBlock _ => return (buf, false)
  | _ => return (buf, true)

-- Drain both channels concurrently, including the final bytes on POLLHUP.
def drain (c : Child) : FreeSys CoreCaps (Child ⊕ Result) := do
  if c.outDone && c.errDone then
    let status ← FreeSys.call (PolyOp.observe (.childReap c.pidFd false)).toSys hProc
    match status with
    | .err .EINTR => return .inl c
    | _ => pure ()
    closeFd c.outFd
    closeFd c.errFd
    closeFd c.pidFd
    let rc := match status with
      | .ok (some { status := .exited n, .. }) => UInt32.ofNat n
      | _ => 1
    return .inr { code := rc, out := (String.fromUTF8? c.out).getD "", err := (String.fromUTF8? c.err).getD "" }
  let fds := (if c.outDone then [] else [c.outFd]) ++ (if c.errDone then [] else [c.errFd])
  let events ← FreeSys.call (PolyOp.await (.poll (fds.map fun f => {fd := f, events := 1}) none false)).toSys hIo
  match events with
  | .ok mask =>
    let mut acc := c
    for (f, m) in fds.zip mask do
      if m != 0 then
        if f == c.outFd then
          let (out, outDone) ← drainFd f c.out
          acc := {acc with out, outDone}
        else
          let (err, errDone) ← drainFd f c.err
          acc := {acc with err, errDone}
    return .inl acc
  | .err .EINTR | .wouldBlock _ => return .inl c
  | _ =>
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild c.pidFd 9 true)).toSys hProc
    return .inl {c with outDone := true, errDone := true}

abbrev Answer := Result → Script UInt32
inductive Phase where
  | run (p : Script UInt32)
  | collect (c : Child) (k : Answer)
  | write (w : WriteProgress) (k : Answer)

def prompt : FreeSys CoreCaps Result := do
  let .ok attrs ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
    | return {code := 1}
  let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now {attrs with echo := false, icanon := false})).toSys hTty
  let r ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now attrs)).toSys hTty
  match r with
  | .ok bs => return {out := (String.fromUTF8? bs).getD ""}
  | _ => return {code := 1}

def finite (q : Trim.Flow.Request) : FreeSys CoreCaps Result := do
  match q with
  | .color =>
    let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      | return {code := 1}
    let get := fun k => fromBytes ((env.lookup (b k)).getD [])
    if get "NO_COLOR" != "" then return {code := 1}
    if get "CLICOLOR_FORCE" != "" && get "CLICOLOR_FORCE" != "0" then return {}
    if get "TERM" == "dumb" || get "CLICOLOR" == "0" then return {code := 1}
    let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
      | return {code := 1}
    return {}
  | .localConfig =>
    -- Read a bounded diagnostic preview only after Git rejected this repository.
    let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b ".git/config")
        {cloexec := true, nonblock := true, nofollow := true} 0)).toSys hFs
      | return {code := 1}
    let reply ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
    closeFd fd
    match reply with
    | .ok bs => return {out := (String.fromUTF8? bs).getD ""}
    | _ => return {code := 1}
  | .cwd =>
    let .ok path ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
      | return {code := 1}
    return {out := fromBytes path}
  | .terminal =>
    let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
      | return {code := 1}
    let .ok sz ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
      | return {}
    return {out := toString sz.cols}
  | .prompt => prompt
  | .pid =>
    let .ok info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
      | return {code := 1}
    return {out := toString info.pid}
  | .statAge file =>
    let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b file) true))).toSys hFs
      | return {code := 1}
    let .ok now ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
      | return {code := 1}
    return {out := toString ((Nat.sub now st.mtimeNs) / 1000000000)}
  | _ => return {code := 1}

def step (phase : Phase) : FreeSys CoreCaps (Phase ⊕ UInt32) := do
  match phase with
  | .run (.done n) => return .inr n
  | .run (.ask q k) =>
    match q with
    | .git args =>
      match ← spawnGit args with
      | some child => return .inl (.collect child k)
      | none => return .inl (.run (k {code := 1}))
    | .emit fd msg =>
      return .inl (.write (.ready {fd, remaining := b msg}) k)
    | _ => return .inl (.run (k (← finite q)))
  | .collect c k =>
    match ← drain c with
    | .inl next => return .inl (.collect next k)
    | .inr r => return .inl (.run (k r))
  | .write w k =>
    match writeStep hIo w with
    | .done _ => return .inl (.run (k {}))
    | .ask op h f =>
      let reply ← FreeSys.call op h
      return .inl (.write (f reply) k)

def arguments : FreeSys CoreCaps (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok args => return args.map fromBytes
  | _ => return []

def machine (prog : List String → Script UInt32) :=
  (PosixMachine.ofFree arguments).bind fun args =>
    ({ init := Phase.run (prog args), step } : PosixMachine CoreCaps Phase UInt32)

end Trim.Runtime
