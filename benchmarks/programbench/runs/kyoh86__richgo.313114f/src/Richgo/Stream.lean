import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Richgo.Types
namespace Richgo.Stream
open LojitaCtx.Posix Richgo.Types

/-- Rendering does not own the line delimiter. Outputs for the two test streams
    are sent to their original descriptors. -/
abbrev Render := Fd → Bytes → Option Bytes

/-- Lines may cross any number of kernel reads. Keep the unfinished line
    backwards, so accumulating data across reads takes constant time per byte. -/
structure Frame where
  lineRev : Bytes := []
  recordsRev : List Bytes := []

def finishLine (render : Bytes → Option Bytes) (f : Frame) : Frame :=
  let rev := match f.lineRev with | 13 :: rest => rest | rest => rest
  match render rev.reverse with
  | none => { recordsRev := f.recordsRev }
  | some line => { recordsRev := (line ++ [10]) :: f.recordsRev }

def add (render : Bytes → Option Bytes) (f : Frame) (b : UInt8) : Frame :=
  if b == 10 then finishLine render f else { f with lineRev := b :: f.lineRev }

def feed (render : Bytes → Option Bytes) (f : Frame) (chunk : Bytes) : Frame :=
  chunk.foldl (add render) f

theorem feed_append (render : Bytes → Option Bytes) (f : Frame) (a b : Bytes) :
    feed render f (a ++ b) = feed render (feed render f a) b :=
  List.foldl_append

structure Channel where
  src : Option Fd
  dst : Fd
  closeSrc : Bool := false
  lineRev : Bytes := []

inductive State where
  | reading (channels : List Channel)
  | writing (channels : List Channel) (dst : Fd) (buf : ByteArray) (off : Nat)

private def closeIn (ch : Channel) : FreeSys CoreCaps Unit := do
  if ch.closeSrc then
    if let some fd := ch.src then
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def flush (chs : List Channel) (dst : Fd) (f : Frame) : State :=
  if f.recordsRev.isEmpty then .reading chs
  else .writing chs dst f.recordsRev.reverse.flatten.toByteArray 0

private def eof (render : Render) (ch : Channel) (rest : List Channel) :
    FreeSys CoreCaps (State ⊕ Bool) := do
  closeIn ch
  let batch := finishLine (render ch.dst) { lineRev := ch.lineRev }
  return .inl (flush rest ch.dst batch)

private def recv (render : Render) (ch : Channel) (rest : List Channel) :
    FreeSys CoreCaps (State ⊕ Bool) := do
  let some fd := ch.src | eof render ch rest
  match ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo with
  | .ok raw =>
    if raw.isEmpty then eof render ch rest
    else
      let batch := feed (render ch.dst) { lineRev := ch.lineRev } raw.data.toList
      let next := { ch with lineRev := batch.lineRev }
      return .inl (flush (rest ++ [next]) ch.dst batch)
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ =>
    return .inl (.reading (rest ++ [ch]))
  | .err _ => eof render ch rest

private def waitInput (render : Render) (chs : List Channel) :
    FreeSys CoreCaps (State ⊕ Bool) := do
  if chs.isEmpty then return .inr true
  -- A missing source models a closed, empty pipe (also emits one EOF record).
  if let some ch := chs.find? (fun c => c.src.isNone) then
    return ← eof render ch (chs.eraseP (fun c => c.src.isNone))
  let reqs : List PollReq := chs.map (fun c => ⟨c.src.getD 0, 1⟩)
  match ← FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIo with
  | .ok masks =>
    match (chs.zip masks).find? (fun p => p.2 != 0) with
    | some (ch,_) => recv render ch (chs.eraseP (fun c => c.src == ch.src))
    | none => return .inl (.reading chs)
  | .err .EINTR | .wouldBlock _ => return .inl (.reading chs)
  | .err _ =>
    chs.forM closeIn
    return .inr false

private def send (chs : List Channel) (dst : Fd) (buf : ByteArray) (off : Nat) :
    FreeSys CoreCaps (State ⊕ Bool) := do
  if off ≥ buf.size then return .inl (.reading chs)
  let part := if off == 0 && buf.size ≤ 65536 then buf else buf.extract off (off + 65536)
  match ← FreeSys.call (PolyOp.mutate (.stream dst part none)).toSys hIo with
  | .ok (n : Nat) =>
    if n == 0 then
      chs.forM closeIn
      return .inr false
    else if off + n ≥ buf.size then return .inl (.reading chs)
    else return .inl (.writing chs dst buf (off+n))
  | .err .EINTR => return .inl (.writing chs dst buf off)
  | .err .EAGAIN | .wouldBlock _ =>
    let _ ← FreeSys.call (PolyOp.await (.poll [⟨dst, 4⟩] none false)).toSys hIo
    return .inl (.writing chs dst buf off)
  | .err _ =>
    chs.forM closeIn
    return .inr false

def run (render : Render) (channels : List Channel) : PosixMachine CoreCaps State Bool :=
  ⟨.reading channels, fun
    | .reading chs => waitInput render chs
    | .writing chs dst buf off => send chs dst buf off⟩

end Richgo.Stream
