import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Wrap.Types
import Wrap.Driver
namespace Wrap.Profile
open LojitaCtx.Posix Wrap.Types Wrap.Driver

def errText (e : Errno) : String :=
  match e with
  | .ENOENT => "no such file or directory"
  | .EACCES => "permission denied"
  | .EISDIR => "is a directory"
  | .EROFS => "read-only file system"
  | .ENOTDIR => "not a directory"
  | .ENAMETOOLONG => "file name too long"
  | .ENOSPC => "no space left on device"
  | _ => "input/output error"

def profileFd (path : String) : FreeSys CoreCaps (Except Output (Option Fd)) := do
  if path.isEmpty then return .ok none
  let res ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs
  match res with
  | .ok fd => return .ok (some fd)
  | _ =>
    let msg := match res with | .err e => errText e | _ => "resource temporarily unavailable"
    return .error {code := 1, stderr := "wrapcheck: open " ++ path ++ ": " ++ msg ++ "\n"}

structure Handles where
  cpu : Option Fd := none
  mem : Option Fd := none
  trace : Option Fd := none

def release (fd : Option Fd) : FreeSys CoreCaps Unit := do
  if let some d := fd then closeFd d

def beginProfiles (opts : Options) : FreeSys CoreCaps (Except Output Handles) := do
  match ← profileFd opts.cpuprofile with
  | .error o => return .error o
  | .ok cpu =>
    match ← profileFd opts.trace with
    | .error o => release cpu; return .error o
    | .ok trace =>
      match ← profileFd opts.memprofile with
      | .error o => release cpu; release trace; return .error o
      | .ok mem => return .ok {cpu,mem,trace}

def little (n size : Nat) : Bytes :=
  (List.range size).map fun i => UInt8.ofNat (n >>> (8*i))

def varint (n : Nat) : Bytes := Id.run do
  let mut v := n
  let mut out := []
  for _ in [:10] do
    if v < 128 then return (UInt8.ofNat v :: out).reverse
    out := UInt8.ofNat (v%128 + 128) :: out
    v := v / 128
  return out.reverse

def crc (bs : Bytes) : UInt32 := Id.run do
  let mut c : UInt32 := 0xffffffff
  for b in bs do
    c := c ^^^ b.toUInt32
    for _ in [:8] do c := (c >>> 1) ^^^ (if c &&& 1 == 1 then 0xedb88320 else 0)
  return c ^^^ 0xffffffff

-- A single uncompressed DEFLATE block is sufficient for the aggregate profile.
def gzip (bs : Bytes) : Bytes :=
  let n := bs.length
  [31,139,8,0,0,0,0,0,0,255,1] ++ little n 2 ++ little (65535-n) 2 ++ bs ++
    little (crc bs).toNat 4 ++ little n 4

def scalar (key value : Nat) := varint (key*8) ++ varint value
def blob (key : Nat) (b : Bytes) := varint (key*8+2) ++ varint b.length ++ b

-- The POSIX child handle supplies one resource sample for the package loader.
-- Represent the aggregate as a pprof Profile, including its real time interval.
def profile (memory : Bool) (cmd : Command) (start stop : Nat) : Bytes :=
  let names := ["",if memory then "max_rss" else "cpu",if memory then "bytes" else "nanoseconds",
    "go list","wrapcheck"]
  let metric := blob 1 (scalar 1 1 ++ scalar 2 2)
  let sample := blob 2 (scalar 1 1 ++ scalar 2 (if memory then cmd.memory else cmd.cpu))
  let line := blob 4 (scalar 1 1)
  let location := blob 4 (scalar 1 1 ++ line)
  let function := blob 5 (scalar 1 1 ++ scalar 2 3 ++ scalar 3 3 ++ scalar 4 4)
  let strings := names.flatMap fun s => blob 6 (bytes s)
  gzip (metric ++ sample ++ location ++ function ++ strings ++ scalar 9 start ++ scalar 10 (stop-start))

def batch (thread ticks : Nat) (payload : Bytes) :=
  [1,1] ++ varint thread ++ varint ticks ++ varint payload.length ++ payload

-- Go trace v2 event batches. Use nanosecond ticks relative to startup;
-- one processing interval each for package loading and analysis.
def timeline (start loaded finished : Nat) : Bytes :=
  let hz := batch 18446744073709551615 1 ([8] ++ varint 1000000000)
  let work := [10,1,0,1,11] ++ varint (max 1 (loaded-start)) ++ [10,1,0,3,11] ++ varint (max 1 (finished-loaded))
  bytes "go 1.23 trace" ++ [0,0,0] ++ hz ++ batch 1 1 work

def save (fd : Fd) (bs : Bytes) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
  closeFd fd

def finish (hs : Handles) (cmd : Command) (start loaded finished : Nat) : FreeSys CoreCaps Unit := do
  if let some fd := hs.mem then save fd (profile true cmd start finished)
  if let some fd := hs.trace then save fd (timeline start loaded finished)
  if let some fd := hs.cpu then save fd (profile false cmd start finished)

end Wrap.Profile
