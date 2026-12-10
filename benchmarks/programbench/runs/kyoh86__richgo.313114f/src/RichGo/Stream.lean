import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import RichGo.Types
import RichGo.Host
namespace RichGo.Stream
open LojitaCtx.Posix RichGo.Types RichGo.Host

abbrev Render := Kind → Bytes → Kind × Bytes

def echoLine : Render := fun k line => (k,line ++ [10])

-- The richgo line writer edits complete lines, and on Close edits the tail even
-- if it is empty. It strips a single CR before a line break.
def lineOfRev : Bytes → Bytes
  | 13 :: rest => rest.reverse
  | rev => rev.reverse

structure Channel where
  input : Fd
  dest : Fd
  owned : Bool
  render : Render
  last : Kind := .plain
  tailRev : Bytes := []

structure Batch where
  last : Kind
  tailRev : Bytes
  outRev : List Bytes := []

def batchByte (r : Render) (b : Batch) (ch : UInt8) : Batch :=
  if ch == 10 then
    let (last,out) := r b.last (lineOfRev b.tailRev)
    ⟨last,[],out :: b.outRev⟩
  else { b with tailRev := ch :: b.tailRev }

def Channel.consume (ch : Channel) (bs : Bytes) : Channel × Bytes :=
  let b := bs.foldl (batchByte ch.render) ⟨ch.last,ch.tailRev,[]⟩
  ({ch with last := b.last, tailRev := b.tailRev}, b.outRev.reverse.flatten)

def Channel.finish (ch : Channel) : Bytes := (ch.render ch.last (lineOfRev ch.tailRev)).2

structure Pump where
  channels : List Channel
  writes : List (Fd × Bytes) := []

def pushWrite (s : Pump) (fd : Fd) (bs : Bytes) : Pump :=
  if bs.isEmpty then s else {s with writes := (fd,bs) :: s.writes}

def getReady (channels : List Channel) (masks : List Nat) : Option (Channel × List Channel) :=
  match channels, masks with
  | c::cs, m::ms => if m != 0 then some (c,cs) else
      (getReady cs ms).map fun (q,more) => (q,c :: more)
  | _, _ => none

def closeFd (fd : Fd) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

def readOne (s : Pump) (ch : Channel) (rest : List Channel) : Action (Pump ⊕ Unit) := do
  let r ← FreeSys.call (PolyOp.observe (.stream ch.input 32768 none)).toSys hIo
  match r with
  | .ok buf =>
    if buf.size != 0 then
      let (next, data) := ch.consume buf.data.toList
      return .inl (pushWrite { s with channels := rest ++ [next] } ch.dest data)
    else
      if ch.owned then closeFd ch.input
      return .inl (pushWrite {s with channels := rest} ch.dest ch.finish)
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .inl s
  | .err _ =>
    if ch.owned then closeFd ch.input
    return .inl (pushWrite {s with channels := rest} ch.dest ch.finish)

def pumpStep (s : Pump) : Action (Pump ⊕ Unit) := do
  if let (fd,data)::more := s.writes then
    if data.isEmpty then return .inl {s with writes := more}
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd data.toByteArray none)).toSys hIo
    match r with
    | .ok 0 => return .inl {s with writes := more}
    | .ok n => return .inl (pushWrite {s with writes := more} fd (data.drop n))
    | .err .EINTR => return .inl s
    | .err .EAGAIN | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [⟨fd,4⟩] none false)).toSys hIo
      return .inl s
    | .err _ => return .inl {s with writes := more}
  if s.channels.isEmpty then return .inr ()
  let reqs := s.channels.map fun ch => (⟨ch.input,1⟩ : PollReq)
  match ← FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIo with
  | .ok masks =>
    match getReady s.channels masks with
    | some (ch,cs) => readOne s ch cs
    | none => return .inl s
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .inl s
  | .err _ =>
    for ch in s.channels do
      if ch.owned then closeFd ch.input
    return .inr ()

def pump (channels : List Channel) (writes : List (Fd × Bytes) := []) : Machine Pump Unit :=
  ⟨⟨channels,writes⟩, pumpStep⟩

end RichGo.Stream
