import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Rich.Stream

open LojitaCtx.Posix LojitaCtx.Io

abbrev Edit (S : Type) := Nat → S → Bytes → S × Bytes
abbrev Calls := FreeSys CoreCaps

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

structure Channel (S : Type) where
  input : Option Fd
  user : S
  tailRev : Bytes := []

-- Called on a delimiter, or once at successful end of stream. The tail
-- stays reversed across reads, so a long fragmented line is never rescanned.
def logical : Bytes → Bytes
  | 13 :: rest => rest.reverse
  | rev => rev.reverse

def ingest {S : Type} (edit : Edit S) (dst : Fd) (ch : Channel S) (chunk : Bytes) :
    Channel S × Bytes := go chunk ch.user ch.tailRev []
where
  go : Bytes → S → Bytes → List Bytes → Channel S × Bytes
    | [], s, rev, outs => (⟨ch.input, s, rev⟩, outs.reverse.flatten)
    | b :: bs, s, rev, outs =>
      if b == 10 then
        let (s', line) := edit dst s (logical rev)
        go bs s' [] (line :: outs)
      else go bs s (b :: rev) outs

inductive After (S : Type) where
  | raw
  | commit (out err : Channel S)
  | failed

inductive Phase (S : Type) where
  | start (program : Bytes) (args : List Bytes) (filterTest : Bool) (initial : S)
  | drain (child : Option Fd) (out err : Channel S) (writes : List BufWriter)
  | reap (child : Fd) (after : After S)
  | flush (writes : List BufWriter)
  | done (rc : UInt32)

def closeFd (fd : Fd) : Calls Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def newPipe : Calls (Ret (Fd × Fd)) :=
  FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo

def spawnGo (program : Bytes) (args : List Bytes) (out err : Fd) : Calls (Ret Fd) :=
  let spec : SpawnSpec := {
    program := program
    argv := "go".toUTF8.data.toList :: args
    fdMap := [(0, 0), (out, 1), (err, 2)]
    newProcessGroup := false
  }
  FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc

def prepare {S : Type} (program : Bytes) (args : List Bytes) (filterTest : Bool) (initial : S) :
    Calls (Phase S) := do
  if !filterTest then
    let .ok fd ← spawnGo program args 1 2 | return .done 1
    return .reap fd .raw
  let .ok (ro, wo) ← newPipe | return .done 1
  let .ok (re, we) ← newPipe | do
    closeFd ro
    closeFd wo
    return .done 1
  let child ← spawnGo program args wo we
  closeFd wo
  closeFd we
  match child with
  | .ok fd => return .drain (some fd) ⟨some ro, initial, []⟩ ⟨some re, initial, []⟩ []
  | _ =>
    closeFd ro
    closeFd re
    return .done 1

def poll (fds : List Fd) (events : Nat) : Calls (Ret (List Nat)) :=
  FreeSys.call (PolyOp.await (.poll (fds.map fun fd => ⟨fd, events⟩) none false)).toSys hIo

-- One read per ready channel per round, including HUP (drain data before EOF).
-- Only the child's pipes are owned. Standalone filtering borrows fd 0.
def readReady {S : Type} (edit : Edit S) (owned : Bool) (ready : List Fd) (dst : Fd)
    (c : Channel S) : Calls (Option (Channel S × Bytes)) := do
  let some fd := c.input | return some (c, [])
  if !ready.contains fd then return some (c, [])
  match ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo with
  | .ok ba =>
    if ba.isEmpty then
      if owned then closeFd fd
      return some ({c with input := none}, [])
    return some (ingest edit dst c ba.data.toList)
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return some (c, [])
  | .err _ => return none

def batch (stdout stderr : Bytes) : List BufWriter :=
  (if stdout.isEmpty then [] else [{ fd := 1, remaining := stdout }]) ++
  (if stderr.isEmpty then [] else [{ fd := 2, remaining := stderr }])

def finish {S : Type} (edit : Edit S) (out err : Channel S) : Phase S :=
  .flush (batch (edit 1 out.user (logical out.tailRev)).2 (edit 2 err.user (logical err.tailRev)).2)

-- BufWriter tracks short writes and retries EINTR. If the inherited sink is
-- nonblocking, wait for it to become writable before retrying the same suffix.
def writeSome (w : BufWriter) (ws : List BufWriter) : Calls (Option (List BufWriter)) := do
  let r ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
  match w.receive r with
  | .ready next => return some (if next.remaining.isEmpty then ws else next :: ws)
  | .stopped (.wouldBlock _, _) | .stopped (.err .EAGAIN, _) =>
    match ← poll [w.fd] 4 with
    | .ok _ | .wouldBlock _ | .err .EINTR | .err .EAGAIN => return some (w :: ws)
    | .err _ => return none
  | .stopped _ => return none

def abortDrain {S : Type} (child : Option Fd) (out err : Channel S) : Calls (Phase S) := do
  let some fd := child | return .done 1
  for rd in out.input.toList ++ err.input.toList do closeFd rd
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild fd 9 false)).toSys hProc
  return .reap fd .failed

def drain {S : Type} (edit : Edit S) (child : Option Fd) (out err : Channel S) :
    Calls (Phase S) := do
  let fds := out.input.toList ++ err.input.toList
  if fds.isEmpty then
    match child with
    | none => return finish edit out err
    | some fd => return .reap fd (.commit out err)
  match ← poll fds 1 with
  | .ok masks =>
    if masks.length != fds.length then return ← abortDrain child out err
    let ready := (fds.zip masks).filterMap fun (fd, mask) => if mask != 0 then some fd else none
    let some (out', a) ← readReady edit child.isSome ready 1 out | abortDrain child out err
    let some (err', b) ← readReady edit child.isSome ready 2 err | abortDrain child out' err
    return .drain child out' err' (batch a b)
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .drain child out err []
  | .err _ => abortDrain child out err

def reap {S : Type} (edit : Edit S) (child : Fd) (after : After S) : Calls (Phase S) := do
  match ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc with
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ | .ok none => return .reap child after
  | .err _ =>
    closeFd child
    return .done 1
  | .ok (some info) =>
    closeFd child
    let rc := match info.status with
      | .exited n => n
      | .signaled sig => 128 + sig
    match after with
    | .failed => return .done 1
    | .commit out err => if rc == 0 then return finish edit out err else return .done (UInt32.ofNat rc)
    | .raw => return .done (UInt32.ofNat rc)

def step {S : Type} (edit : Edit S) : Phase S → Calls (Phase S ⊕ UInt32)
  | .start p args f init => Sum.inl <$> prepare p args f init
  | .drain child out err [] => Sum.inl <$> drain edit child out err
  | .drain child out err (w :: ws) => do
    let some rest ← writeSome w ws | return .inl (← abortDrain child out err)
    return .inl (.drain child out err rest)
  | .reap child after => Sum.inl <$> reap edit child after
  | .flush [] => return .inr 0
  | .flush (w :: ws) => do
    let some rest ← writeSome w ws | return .inr 1
    return .inl (.flush rest)
  | .done rc => return .inr rc

def runGo {S : Type} (program : Bytes) (args : List Bytes) (filterTest : Bool)
    (initial : S) (edit : Nat → S → Bytes → S × Bytes) : PosixMachine CoreCaps (Phase S) UInt32 :=
  ⟨.start program args filterTest initial, step edit⟩

def runFilter {S : Type} (initial : S) (edit : Nat → S → Bytes → S × Bytes) :
    PosixMachine CoreCaps (Phase S) UInt32 :=
  ⟨.drain none ⟨some 0, initial, []⟩ ⟨none, initial, []⟩ [], step edit⟩

end Rich.Stream
