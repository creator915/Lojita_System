import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Lz.Types
import Lz.Platform
namespace Lz.Pool

open LojitaCtx.Posix Lz.Types Lz.Platform

def workerName : String := "lz4-internal-block-worker"

/-- Only the last group may end inside a frame block. -/
def groupSize (cfg : Config) : Nat :=
  if cfg.legacy then 8388608
  else 4194304

private def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def bitArg (flag : Bool) := if flag then "1" else "0"
private def parseBit : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

-- Only scalar settings and exact byte counts go in argv. The private socket
-- carries dictionary bytes followed by chunk bytes; no worker opens a path.
private def requestArgs (cfg : Config) (dlen clen : Nat) : List String :=
  [toString cfg.level, toString cfg.blockSize, bitArg cfg.blockCrc,
   bitArg cfg.legacy, bitArg cfg.favorDec, bitArg cfg.dict.isSome,
   toString dlen, toString clen]

private def parseRequest : List String → Option (Config × Nat × Nat)
  | [l, bsz, c, v, f, d, dn, cn] => do
    let level ← l.toInt?
    let blockSize ← bsz.toNat?
    let blockCrc ← parseBit c
    let legacy ← parseBit v
    let favorDec ← parseBit f
    let withDict ← parseBit d
    let dlen ← dn.toNat?
    let clen ← cn.toNat?
    let cfg : Config := {
      level := level
      blockSize := blockSize
      blockCrc := blockCrc
      legacy := legacy
      favorDec := favorDec
      independent := true
      dict := if withDict then some "" else none
    }
    guard (blockSize > 0 && clen > 0 && clen ≤ groupSize cfg)
    return (cfg, dlen, clen)
  | _ => none

/-- argv0 has already selected the internal worker. Reply on stdout only after
    a complete, correctly sized request, with exactly the bytes from piece. -/
def work (piece : Config → Buf → Buf → Buf) (args : List String) : Action UInt32 := letI := actionMonad; do
  let some (cfg, dlen, clen) := parseRequest args | return 1
  let .ok packet ← readFd 0 | return 1
  if packet.size != dlen + clen then return 1
  let dict := (packet.extract 0 dlen).data
  let chunk := (packet.extract dlen packet.size).data
  let .ok () ← writeFd 1 ⟨piece cfg dict chunk⟩ | return 1
  return 0

private structure Live where
  child : Fd
  sock : Fd

-- Blocking wait on a child handle, not a process name. If interrupted, wait
-- for pidfd readability and retry. Never interpret no status as a clean exit.
private def waitExit (child : Fd) : Nat → Action Bool
  | 0 => .done false
  | n+1 => letI := actionMonad; do
    match ← perform (.observe (.childReap child false)) hProc with
    | .ok (some status) => return status.status == .exited 0
    | .err .EINTR | .wouldBlock _ | .ok none =>
      let _ ← perform (.await (.poll [{ fd := child, events := 1 }] none false)) hIo
      waitExit child n
    | .err _ => return false

private def cancel (p : Live) : Action Unit := letI := actionMonad; do
  let _ ← perform (.mutate (.signalChild p.child 9 false)) hProc
  let _ ← close p.sock
  let _ ← waitExit p.child 32
  let _ ← close p.child
  return ()

private def cancelAll : List Live → Action Unit
  | [] => .done ()
  | p :: ps => letI := actionMonad; do
    cancel p
    cancelAll ps

private def sendRequest (fd : Fd) (dict chunk : ByteArray) : Action Bool := letI := actionMonad; do
  let .ok () ← writeFd fd dict | return false
  let .ok () ← writeFd fd chunk | return false
  -- The child's read-to-EOF may now finish, but its reply path stays open.
  let .ok () ← perform (.release (.sockHalf fd false true)) hNet | return false
  return true

private def start (cfg : Config) (dict chunk : ByteArray) : Action (Option Live) := letI := actionMonad; do
  let .ok (sock, peer) ← perform (.acquire (.socketPair false false true)) hNet | return none
  let spec : SpawnSpec := {
    program := b "/proc/self/exe"
    argv := (workerName :: requestArgs cfg dict.size chunk.size).map b
    fdMap := [(peer, 0), (peer, 1)]
  }
  let spawned ← perform (.acquire (.spawnChild spec)) hProc
  let closed ← close peer
  let .ok child := spawned | let _ ← close sock; return none
  let p := { child, sock : Live }
  let .ok () := closed | cancel p; return none
  if ← sendRequest sock dict chunk then return some p
  cancel p
  return none

private def finishOne (p : Live) : Action (Option ByteArray) := letI := actionMonad; do
  let .ok data ← readFd p.sock | cancel p; return none
  let sc ← close p.sock
  let okExit ← waitExit p.child 32
  let cc ← close p.child
  let .ok () := sc | return none
  let .ok () := cc | return none
  return if okExit then some data else none

-- ps is in source order. No bytes are committed to the caller on failure.
private def collect : List Live → List ByteArray → Action (Option (List ByteArray))
  | [], rev => .done (some rev)
  | p :: ps, rev => letI := actionMonad; do
    let some data ← finishOne p | cancelAll ps; return none
    collect ps (data :: rev)

private def joinReplies (rev : List ByteArray) : Buf :=
  let size := rev.foldl (fun n bs => n + bs.size) 0
  (rev.reverse.foldl ByteArray.append (ByteArray.emptyWithCapacity size)).data

-- Invariant: revLive consists of exactly the workers with complete requests
-- (SHUT_WR sent) and undrained replies. Each has its own socket, so launching
-- the next job never depends on an earlier worker having room to write.
private def schedule (cfg : Config) (dict src : ByteArray) (stride width : Nat) :
    Nat → Nat → List Live → List ByteArray → Action (Option Buf)
  | 0, _, revLive, revOut => letI := actionMonad; do
    let some out ← collect revLive.reverse revOut | return none
    return some (joinReplies out)
  | n+1, pos, revLive, revOut => letI := actionMonad; do
    let some p ← start cfg dict (src.extract pos (pos+stride)) | cancelAll revLive; return none
    let live := p :: revLive
    if live.length >= width then
      let some out ← collect live.reverse revOut | return none
      schedule cfg dict src stride width n (pos+stride) [] out
    else
      schedule cfg dict src stride width n (pos+stride) live revOut

/-- Encode only the independent block stream. none requests serial fallback;
    neither headers/trailers nor file descriptors for user files cross IPC. -/
def encode (cfg : Config) (workers : Nat) (dict src : Buf) : Action (Option Buf) :=
  let stride := groupSize cfg
  if !cfg.independent || cfg.blockSize == 0 || workers ≤ 1 || src.size ≤ stride then
    .done none
  else
    let groups := (src.size + stride - 1) / stride
    schedule cfg ⟨dict⟩ ⟨src⟩ stride (min 4 (min workers groups)) groups 0 [] []

end Lz.Pool

