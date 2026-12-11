import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaSys.Frontend.Protocol
import LojitaSys.Frontend.Store
import LojitaSys.Frontend.Backend
import LojitaSys.Frontend.Assets
namespace LojitaSys.Frontend.Server

open LojitaCtx.Posix LojitaSys.Frontend.Protocol LojitaSys.Frontend.Store LojitaSys.Frontend.Backend

def listener (port : Nat) : X Fd := do
  let fd ← need "socket" (FreeSys.call (PolyOp.acquire (.socket .inet .stream true true)).toSys hNet)
  let r ← liftM ((do
    need "SO_REUSEADDR" (FreeSys.call (PolyOp.setAttr (.sockOptBool fd 2 true)).toSys hNet)
    need "bind loopback" (FreeSys.call (PolyOp.setAttr (.sockBind fd (.loopback port))).toSys hNet)
    need "listen" (FreeSys.call (PolyOp.setAttr (.sockListen fd 64)).toSys hNet) : X Unit).run)
  if let .error e := r then
    liftM (close fd)
    throw e
  return fd

inductive Phase
  | recv (buffer : Bytes)
  | send (remaining : Bytes)

structure Client where
  fd : Fd
  phase : Phase
  deadline : Nat

def Client.interest (c : Client) : PollReq :=
  ⟨c.fd, match c.phase with | .recv _ => 1 | .send _ => 4⟩

def dispatch (page : Bytes) (cfg : Config) (root : Fd) (jobs : Jobs) (req : Protocol.Request) : Act (Reply × Jobs) := do
  match route req.method req.target with
  | .error c => return (fail c (if c == 400 then "Invalid thread or source path." else reason c),jobs)
  | .ok .page => return (⟨200,"text/html; charset=utf-8",page⟩,jobs)
  | .ok target =>
    match ← (handle cfg root jobs target req.body).run with
    | .ok v => return v
    | .error (c,m) => return (fail c m,jobs)

private def again {α : Type} : Ret α → Bool
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => true
  | _ => false

-- One bounded read OR write per ready client per turn. No peer can park the accept loop.
def advance (page : Bytes) (cfg : Config) (root : Fd) (jobs : Jobs) (now : Nat) (c : Client) :
    Act (Option Client × Jobs) := do
  match c.phase with
  | .recv buf =>
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream c.fd 8192 none)).toSys hIo
    match r with
    | .ok ba =>
      if ba.size == 0 then return (none,jobs)
      let buf := buf ++ ba.data.toList
      match parseHttpRequest cfg.port buf with
      | .more => return (some { c with phase := .recv buf },jobs)
      | .error code =>
        return (some { c with phase := .send (fail code (reason code)).wire },jobs)
      | .ready req =>
        let (resp,next) ← dispatch page cfg root jobs req
        return (some ⟨c.fd,.send resp.wire,now+15000⟩,next)
    | other => return (if again other then some c else none,jobs)
  | .send bs =>
    let chunk := (bs.take 32768).toByteArray
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream c.fd chunk none)).toSys hIo
    match r with
    | .ok n =>
      if n == 0 || n > chunk.size then return (none,jobs)
      let rest := bs.drop n
      if rest.isEmpty then return (none,jobs)
      return (some { c with phase := .send rest },jobs)
    | other => return (if again other then some c else none,jobs)

inductive LoopState
  | serving (clients : List Client) (jobs : Jobs)
  | draining (jobs : Jobs) (exitCode : UInt32)

def shutdown (lfd : Fd) (clients : List Client) (jobs : Jobs) (rc : UInt32) : Act LoopState := do
  close lfd
  for c in clients do close c.fd
  for j in jobs do let _ ← (killGroup j).run
  return .draining jobs rc

def pidInterests (js : Jobs) : List PollReq := js.map (fun j => ⟨j.child,1⟩)

def tick (page : Bytes) (cfg : Config) (root lfd : Fd) (clients : List Client) (jobs : Jobs) : Act LoopState := do
  let watch : List PollReq := { fd := lfd, events := if clients.length < 48 then 1 else 0 } ::
    (clients.map Client.interest ++ pidInterests jobs)
  let polled : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll watch (some 500) true)).toSys hIo
  let signals : Ret Nat ← FreeSys.call (PolyOp.observe .signals).toSys hClock
  if let .ok mask := signals then
    if mask &&& 13 != 0 then return ← shutdown lfd clients jobs 0
  let jobs ← collect jobs
  let masks ← match polled with
    | .ok ms => pure ms
    | .err .EINTR | .wouldBlock _ => pure []
    | .err _ => return ← shutdown lfd clients jobs 1
  let now := (← nowNs)/1000000
  let mut keep : List Client := []
  let mut active := jobs
  let mut ms := masks.drop 1
  for c in clients do
    let ready := ms.headD 0
    ms := ms.drop 1
    if now >= c.deadline then close c.fd
    else if ready != 0 then
      let (next,js) ← advance page cfg root active now c
      active := js
      match next with
      | some cl => keep := cl :: keep
      | none => close c.fd
    else keep := c :: keep
  if masks.headD 0 &&& 1 != 0 && keep.length < 48 then
    let r : Ret Fd ← FreeSys.call (PolyOp.acquire (.accept lfd true true)).toSys hNet
    if let .ok fd := r then keep := ⟨fd,.recv [],now+10000⟩ :: keep
  return .serving keep.reverse active

def servePage (page : Bytes) (cfg : Config) (root lfd : Fd) : PosixMachine CoreCaps LoopState UInt32 where
  init := .serving [] []
  step := fun
    | .serving cs js => do return .inl (← tick page cfg root lfd cs js)
    | .draining js rc => do
      let live ← collect js
      if live.isEmpty then
        close root
        return .inr rc
      for j in live do let _ ← (killGroup j).run
      let _ ← FreeSys.call (PolyOp.await (.poll (pidInterests live) (some 100) true)).toSys hIo
      return .inl (.draining live rc)

def serve := servePage Assets.pageBytes

end LojitaSys.Frontend.Server
