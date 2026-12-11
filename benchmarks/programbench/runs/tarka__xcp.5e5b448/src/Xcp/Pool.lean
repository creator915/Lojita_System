import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
import Xcp.Platform
import Xcp.Files
namespace Xcp.Pool
open LojitaCtx.Posix Xcp.Types Xcp.Platform Xcp.Files

-- Worker requests contain offsets only. Each worker re-enters this executable
-- with an input and output descriptor, never names to open or truncate.
def workerName := bytes "xcp:range"

def request (args : List Bytes) : Option Xcp.Files.Range := do
  let [a,b,n,s] := args.map str | none
  let pos ← a.toNat?
  let stop ← b.toNat?
  let chunk ← n.toNat?
  guard (pos < stop && chunk > 0 && chunk <= 1048576)
  return ⟨0, 1, pos, stop, chunk, s == "1"⟩

def workerStep (r : Xcp.Files.Range) : F (Xcp.Files.Range ⊕ UInt32) := do
  match ← rangeStep r with
  | .inl next => return .inl next
  | .inr (.ok _) => return .inr 0
  | .inr err => return .inr (UInt32.ofNat (fault err).code)

def route {S : Type} (main : PosixMachine CoreCaps S UInt32) :
    PosixMachine CoreCaps (Option (S ⊕ Xcp.Files.Range)) UInt32 :=
  ⟨none, fun
  | none => do
    let name : Bytes := value (← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap) []
    if name != workerName then return .inl (some (.inl main.init))
    let args := value (← FreeSys.call (PolyOp.getAttr .args).toSys envCap) []
    let some req := request args | return .inr 22
    let .ok src ← fstat 0 | return .inr 9
    let .ok dst ← fstat 1 | return .inr 9
    if src.kind != .regular || dst.kind != .regular || src.size < req.stop || dst.size < req.stop ||
      (src.ino == dst.ino && src.dev == dst.dev) then return .inr 22
    return .inl (some (.inr req))
  | some (.inl s) => do
    match ← main.step s with
    | .inl s' => return .inl (some (.inl s'))
    | .inr code => return .inr code
  | some (.inr r) => do
    match ← workerStep r with
    | .inl r' => return .inl (some (.inr r'))
    | .inr code => return .inr code⟩

def spawn (r : Xcp.Files.Range) : F (Option Fd) := do
  let spec : SpawnSpec := {
    program := bytes "/proc/self/exe"
    argv := [workerName, bytes (toString r.pos), bytes (toString r.stop),
      bytes (toString r.chunk), bytes (if r.sparse then "1" else "0")]
    fdMap := [(r.input, 0), (r.dest, 1)]
    newProcessGroup := false }
  return asOpt (← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap)

def reap (fd : Fd) : F (Ret Unit) := do
  let r ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys procCap
  close fd
  match r with
  | .ok (some {status := .exited 0, ..}) => return .ok ()
  | .ok (some {status := .exited code, ..}) => return .err (Errno.decode code)
  | .err e => return .err e
  | _ => return .err .EIO

-- Bound descriptor pressure. Tiny transfers stay inline to avoid process
-- creation costs. Every slot handles whole files or disjoint ranges.
def slots (o : Options) : Nat := max 1 (min o.workers 32)
def grain : Nat := 65536

structure Active where
  task : Transfer
  child : Fd

def drain (c : Context) (active : List Active) : F (Option (Job × Errno)) := do
  let mut err := none
  for entry in active.reverse do
    let status ← reap entry.child
    let completed ← finish c entry.task
    if err.isNone then
      if (asOpt status).isNone then err := some (entry.task.job, fault status)
      else if (asOpt completed).isNone then err := some (entry.task.job, fault completed)
  return err

-- Split from the high end. If spawning is unavailable, the remaining low
-- interval stays local and no holes are introduced in the partition.
def partition (o : Options) (r : Xcp.Files.Range) : F (Xcp.Files.Range × List Fd) := do
  let blocks := (r.stop + r.chunk - 1) / r.chunk
  let parallelism := min (slots o) (min blocks (r.stop / grain))
  if parallelism < 2 then return (r, [])
  let mut stop := r.stop
  let mut workers := []
  for i in [1:parallelism] do
    let pos := (blocks * (parallelism - i) / parallelism) * r.chunk
    let some fd ← spawn {r with pos, stop} | break
    workers := fd :: workers
    stop := pos
  return ({r with stop}, workers)

def joinBlocks (ids : List Fd) (status : Ret Unit) : F (Ret Unit) := do
  let mut result := status
  for id in ids do
    let res ← reap id
    if (asOpt result).isSome then result := res
  return result

end Xcp.Pool
