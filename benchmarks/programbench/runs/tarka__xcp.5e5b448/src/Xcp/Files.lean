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
import Xcp.Progress
namespace Xcp.Files
open LojitaCtx.Posix Xcp.Types Xcp.Platform

structure Job where
  src : String
  dst : String
  tid : Nat
  deriving Inhabited

def Job.route (j : Job) : String := quoted j.src ++ " -> " ++ quoted j.dst

def reportCopy (c : Context) (j : Job) (problem : String) : F UInt32 := do
  if c.o.driver == "parblock" then
    logLine c "ERROR" ("Dispatcher: Error copying " ++ j.route ++ ".")
  else
    logLine c "ERROR" ("Error copying: " ++ j.route ++ "; aborting.")
  let msg := "Error during copy: " ++ problem
  logLine c "ERROR" ("Received error: " ++ msg)
  if c.width != 0 then emit 2 (Xcp.Progress.erase c.width)
  output (failure msg)

def numbered (base name : String) : Option Nat := do
  guard (name.startsWith base && name.endsWith "~")
  let fields := name.splitOn ".~"
  guard (!fields.tail.isEmpty)
  let n ← ((fields.getLast?.getD "").dropEnd 1).toString.toNat?
  guard (n <= 18446744073709551615)
  return n

def backupName (o : Options) (p : String) (entries : List DirEntry) : Option String :=
  let base := baseName p
  let versions := entries.filterMap (fun e => numbered base (str e.name))
  if o.backup == "numbered" || (o.backup == "auto" && !versions.isEmpty) then
    some (p ++ ".~" ++ toString (versions.foldl max 0 + 1) ++ "~")
  else none

structure Transfer where
  job : Job
  input : Fd
  dest : Fd
  attrs : StatObs
  deriving Inhabited

def Transfer.release (t : Transfer) : F Unit := do
  close t.dest
  close t.input

def fullPath (c : Context) (p : String) : F String := do
  match ← resolve c.cwd p with
  | .ok s => return s
  | .error _ => return join c.cwd p

def Transfer.describe (c : Context) (t : Transfer) (source : Bool) : F String := do
  let path ← fullPath c (if source then t.job.src else t.job.dst)
  -- Present the handles in the copy worker's namespace (after 0,1,2).
  let localFd := if source then 3 else 4
  return "File { fd: " ++ toString localFd ++ ", path: " ++
    quoted path ++ ", read: " ++ toString source ++ ", write: " ++ toString (!source) ++ " }"

def resize (fd : Fd) (size : Nat) : F (Ret Unit) :=
  FreeSys.call (PolyOp.setAttr (.truncate fd size)).toSys fsCap

-- Acquire both handles before truncation. Comparing the descriptor identities
-- here also catches aliases reached through intermediate symlinks.
def acquire (c : Context) (j : Job) (backup : Option String) : F (Except String Transfer) := do
  let src ← openFile j.src { nonblock := true }
  let .ok input := src | return .error (osError (fault src))
  let s ← fstat input
  let .ok attrs := s | close input; return .error (osError (fault s))
  if let some bak := backup then
    info c ("Backup: Rename " ++ quoted j.dst ++ " to " ++ quoted bak)
    let r ← graph (.rename none (bytes j.dst) none (bytes bak) false false)
    if (asOpt r).isNone then
      close input
      return .error (osError (fault r))
  let dst ← openFile j.dst { access := .writeOnly, create := true, nonblock := true }
  let .ok dest := dst | close input; return .error (osError (fault dst))
  let t : Transfer := { job := j, input, dest, attrs }
  let d ← fstat dest
  let .ok target := d | t.release; return .error (osError (fault d))
  if attrs.ino == target.ino && attrs.dev == target.dev then
    t.release
    return .error (osError .EINVAL)
  for n in [0,attrs.size] do
    let r ← resize dest n
    if (asOpt r).isNone then
      t.release
      return .error (osError (fault r))
  return .ok t

def copyAttrs (src dst : Fd) : F Unit := do
  let .ok names ← FreeSys.call (PolyOp.getAttr (.xattrList (some src) [] true)).toSys fsCap
    | return ()
  for name in (names.data.toList.splitOn 0) do
    if !name.isEmpty then
      let .ok val ← FreeSys.call (PolyOp.getAttr (.xattr (some src) [] name true)).toSys fsCap
        | continue
      let _ ← FreeSys.call (PolyOp.setAttr (.xattr (some dst) [] name (some val) 0 true)).toSys fsCap

def finish (c : Context) (t : Transfer) : F (Ret Unit) := do
  let tid := if c.o.driver == "parblock" then 5 else t.job.tid
  let mut result := Ret.ok ()
  if c.o.ownership then
    -- A fresh destination normally already has the requested identity.
    -- Ownership is best effort: this POSIX profile has no chown operation.
    if let .ok target ← fstat t.dest then
      if target.uid != t.attrs.uid || target.gid != t.attrs.gid then
        logLine c "WARN" ("Could not copy ownership to " ++ quoted t.job.dst ++ ": " ++ osError .EOPNOTSUPP)
  if !c.o.noPerms then
    debugMsg c tid "libfs::common" "Starting xattr copy..."
    copyAttrs t.input t.dest
    debugMsg c tid "libfs::common" "Performing permissions copy"
    result ← FreeSys.call (PolyOp.setAttr (.chmod (.fd t.dest) (t.attrs.mode % 4096))).toSys fsCap
  if !c.o.noTimestamps then
    debugMsg c tid "libfs::common" "Performing timestamp copy"
    let r ← FreeSys.call (PolyOp.setAttr (.utimes (some t.dest) none
      (.ns t.attrs.atimeNs) (.ns t.attrs.mtimeNs) true)).toSys fsCap
    if (asOpt r).isNone then result := r
  if c.o.fsync then
    if c.o.verbose >= 2 then
      debugMsg c t.job.tid "libxcp::operations" ("Syncing file " ++ (← t.describe c false))
    let r ← FreeSys.call (PolyOp.mutate (.sync t.dest false)).toSys fsCap
    if (asOpt r).isNone then result := r
  t.release
  return result

-- The frozen waist does not offer FICLONE. Report a required-clone failure,
-- or use bounded positional reads and writes on the fallback path.
def reflink (c : Context) (t : Transfer) : F (Option String) := do
  if c.o.reflink != "never" && (c.o.verbose >= 2 || c.o.reflink == "always") then
    let pair := (← t.describe c true) ++ "->" ++ (← t.describe c false)
    debugMsg c t.job.tid "libxcp::operations" ("Attempting reflink from " ++ pair)
    if c.o.reflink == "always" then
      return some ("Failed to reflink file and 'always' was specified: " ++ pair)
    debugMsg c t.job.tid "libxcp::operations" "Failed to reflink, falling back to copy"
  return none

def zeroBlockFailure (byBlock : Bool) : Output :=
  let origin := if byBlock then "(9) panicked at libxcp/src/drivers/parblock.rs:121:18"
    else "(10) panicked at libxcp/src/feedback.rs:98:16"
  let detail := if byBlock then "dispatching" else "during"
  { code := 1, stderr := "\nthread '<unnamed>' " ++ origin ++ ":\nattempt to divide by zero\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\nError: Error during copy: Error " ++ detail ++ " copy operation\n" }

structure Range where
  input : Fd
  dest : Fd
  pos : Nat
  stop : Nat
  chunk : Nat
  sparse : Bool
  deriving Inhabited

def Transfer.range (t : Transfer) (o : Options) : Range :=
  let sparse := t.attrs.blocks * 512 < t.attrs.size
  let size := if o.blockSize == 0 then 1000000 else o.blockSize
  let chunk := if sparse then 4096 else min 1048576 size
  ⟨t.input, t.dest, 0, t.attrs.size, chunk, sparse⟩

def rangeStep (r : Range) : F (Range ⊕ Ret Unit) := do
  if r.pos >= r.stop then return .inr (.ok ())
  let n := min (r.stop - r.pos) r.chunk
  let rd ← FreeSys.call (PolyOp.observe (.stream r.input n (some r.pos))).toSys ioCap
  match rd with
  | .err .EINTR => return .inl r
  | .ok data =>
    if data.size == 0 then return .inr (.err .EIO)
    if !r.sparse || !data.data.all (· == 0) then
      let wr ← writeBytes r.dest data (some r.pos)
      if (asOpt wr).isNone then return .inr wr
    return .inl { r with pos := r.pos + data.size }
  | _ => return .inr (.err (fault rd))

end Xcp.Files
