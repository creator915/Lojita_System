import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import Pig.Types
import Pig.Platform
namespace Pig.Pipe
open LojitaCtx.Posix Pig.Platform

structure Ops where
  head : ByteArray
  batch : Nat
  history : Nat
  seed : Nat
  update : Nat → ByteArray → Nat
  chunk : ByteArray → ByteArray → Bool → ByteArray
  tail : Nat → Nat → Nat → ByteArray
  deriving Inhabited

private def ioLimit : Nat := 65536

-- A short read adds a fragment in O(1), even if the caller shares the old
-- state. Only the encoder needs a contiguous array; allocate it once.
structure Pieces where
  rev : List ByteArray := []
  size : Nat := 0
  deriving Inhabited

private def Pieces.add (p : Pieces) (bs : ByteArray) : Pieces :=
  ⟨bs :: p.rev, p.size + bs.size⟩

private def Pieces.join (p : Pieces) : ByteArray :=
  match p.rev with
  | [] => ByteArray.empty
  | [bs] => bs
  | parts => parts.reverse.foldl (fun dst src => src.copySlice 0 dst dst.size src.size)
               (ByteArray.emptyWithCapacity p.size)

-- Keep just the suffix needed by the next invocation of chunk.
private def dictionary (limit : Nat) (old bs : ByteArray) : ByteArray :=
  if limit == 0 then ByteArray.empty
  else if limit == bs.size then bs
  else if limit < bs.size then bs.extract (bs.size - limit) bs.size
  else if old.size == 0 then bs
  else
    let n := min old.size (limit - bs.size)
    let dst := old.copySlice (old.size - n) (ByteArray.emptyWithCapacity (n + bs.size)) 0 n
    bs.copySlice 0 dst n bs.size

inductive After where
  | head
  | chunk (plain : ByteArray) (look : Option ByteArray)
  | tail
  deriving Inhabited

inductive Phase where
  | fill (p : Pieces)
  | write (bytes : ByteArray) (off window : Nat) (after : After)
  deriving Inhabited

structure State where
  ops : Ops
  src : Nat
  dst : Nat
  phase : Phase
  dict : ByteArray := ByteArray.empty
  check : Nat
  packed : Nat := 0
  unpacked : Nat := 0
  deriving Inhabited

abbrev Outcome := Except (Bool × Errno) Unit

def init (ops : Ops) (src dst : Nat) : State :=
  { ops, src, dst, phase := .write ops.head 0 ioLimit .head, check := ops.seed }

private def emit (s : State) (p : Pieces) (look : Option ByteArray) : State :=
  let plain := p.join
  let raw := s.ops.chunk s.dict plain look.isNone
  { s with phase := .write raw 0 ioLimit (.chunk plain look) }

-- Commit only after the entire pending write. Retries cannot re-encode,
-- advance the dictionary, or count a block twice.
private def written (s : State) (bytes : Nat) : After → Sum State Outcome
  | .head => .inl { s with phase := .fill {} }
  | .tail => .inr (.ok ())
  | .chunk plain look =>
    let check := s.ops.update s.check plain
    let packed := s.packed + bytes
    let unpacked := s.unpacked + plain.size
    match look with
    | some more =>
      .inl { s with check, packed, unpacked, dict := dictionary s.ops.history s.dict plain,
                    phase := .fill ⟨[more], more.size⟩ }
    | none =>
      .inl { s with check, packed, unpacked, dict := ByteArray.empty,
                    phase := .write (s.ops.tail check packed unpacked) 0 ioLimit .tail }

-- Bound the size of I/O slices. After a short transfer, ask for at most
-- twice what was transferred; a long run of tiny reads needn't retain
-- many oversized allocations, and partial writes needn't recopy long tails.
private def nextWindow (n : Nat) := min ioLimit (2 * n)

def step (s : State) : Sys (Sum State Outcome) := do
  match s.phase with
  | .fill p =>
    let batch := max 1 s.ops.batch
    let full := p.size >= batch
    let room := if full then batch else batch - p.size
    let window := match p.rev with | [] => ioLimit | b :: _ => nextWindow b.size
    let want := min room window
    match ← readFd s.src want with
    | .ok bs =>
      if bs.size > want then return .inr (.error (false, .EIO))
      if bs.size == 0 then return .inl (emit s p none)
      -- A positive lookahead starts the following batch; EOF instead makes
      -- even an exactly-full batch final (no extra empty final block).
      if full then return .inl (emit s p (some bs))
      return .inl { s with phase := .fill (p.add bs) }
    | .err .EINTR => return .inl s
    | .err e => return .inr (.error (false, e))
    | .wouldBlock _ => return .inr (.error (false, .EAGAIN))
  | .write bs off window after =>
    if off >= bs.size then return written s bs.size after
    let want := min window (bs.size - off)
    let slice := if want == bs.size then bs else bs.extract off (off + want)
    match ← writeFd s.dst slice with
    | .ok n =>
      if n == 0 || n > want then return .inr (.error (true, .EIO))
      if off + n == bs.size then return written s bs.size after
      return .inl { s with phase := .write bs (off + n) (nextWindow n) after }
    | .err .EINTR => return .inl s
    | .err e => return .inr (.error (true, e))
    | .wouldBlock _ => return .inr (.error (true, .EAGAIN))

def machine (ops : Ops) (src dst : Nat) : PosixMachine CoreCaps State Outcome :=
  ⟨init ops src dst, step⟩

end Pig.Pipe
