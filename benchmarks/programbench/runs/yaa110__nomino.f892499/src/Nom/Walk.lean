import Nom.Types
import Nom.Files
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Nom.Walk

open LojitaCtx.Posix

private def fdCap : Cap.fdIoCap ∈ CoreCaps := .head _
private def fsCap : Cap.fsPathCap ∈ CoreCaps := .tail _ (.head _)

/-- Inclusive bounds, with the current directory at level zero. A literal
    slash in the pattern counts even when it is written as an escaped slash. -/
def depthBounds (cfg : Nom.Types.Config) : Nat × Nat :=
  let level := cfg.depth.getD (1 + (cfg.regex.getD "").toList.count '/')
  let upper := cfg.maxDepth.getD level
  (min level upper, upper)

structure Item where
  rel : Bytes
  depth : Nat
  kind : FileKind

inductive ScanState where
  | visit (todo : List Item) (outRev : List String)
  | listing (parent : Item) (todo : List Item) (outRev : List String)
      (cursor : Option (Fd × List DirEntry))

-- Buffer one directory at a time. Keeping the entries reversed avoids
-- quadratic append across batches; children are pushed back in OS order.
private def readRev (fd : Fd) :
    PosixMachine CoreCaps (List DirEntry) (Ret (List DirEntry)) :=
  ⟨[], fun rev => do
    match ← FreeSys.call (PolyOp.observe (.dirEntries fd 1024)).toSys fsCap with
    | .ok [] => return .inr (.ok rev)
    | .ok es =>
      return .inl (es.foldl (fun rs e =>
        if e.name == [46] || e.name == [46,46] then rs else e :: rs) rev)
    | .err .EINTR => return .inl rev
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

private def dirReader (rel : Bytes) :=
  let path := if rel.isEmpty then [46] else rel
  let op := PolyOp.acquire (.openFile none path
    {directory := true, nofollow := true, cloexec := true} 0)
  LojitaCtx.Io.FsLib.withFd fdCap (FreeSys.call op.toSys fsCap) readRev

private def pushChildren (parent : Item) (rev : List DirEntry) (todo : List Item) :=
  let base := if parent.rel.isEmpty then [] else parent.rel ++ [47]
  rev.foldl (fun q e => ⟨base ++ e.name, parent.depth + 1, e.kind⟩ :: q) todo

private def record (lo : Nat) (p : Item) (outRev : List String) :
    Except String (List String) :=
  if p.depth < lo then .ok outRev
  else match String.fromUTF8? p.rel.toByteArray with
    | none => .error "path is not valid UTF-8"
    | some name => .ok (name :: outRev)

private def advance (lo hi : Nat) (skipUnreadable : Bool) :
    ScanState → FreeSys CoreCaps (Sum ScanState (Except String (List String)))
  | .visit [] outRev => pure (.inr (.ok outRev.reverse))
  | .visit (p :: todo) outRev => pure <|
    match record lo p outRev with
    | .error msg => .inr (.error msg)
    | .ok next =>
      if p.depth < hi ∧ p.kind = .directory then .inl (.listing p todo next none)
      else .inl (.visit todo next)
  | .listing p todo outRev cursor => do
    match ← (dirReader p.rel).step cursor with
    | .inl c => return .inl (.listing p todo outRev c)
    | .inr (.ok rev) => return .inl (.visit (pushChildren p rev todo) outRev)
    | .inr (.err e) =>
      -- Only retry an interrupted open. readRev retries interrupted reads
      -- on the live fd, and withFd has already released it after a close.
      if e = .EINTR ∧ cursor.isNone then return .inl (.listing p todo outRev none)
      if skipUnreadable then return .inl (.visit todo outRev)
      return .inr (.error (Nom.Files.message e))
    | .inr (.wouldBlock _) =>
      if skipUnreadable then return .inl (.visit todo outRev)
      return .inr (.error (Nom.Files.message .EAGAIN))

/-- Collect unsorted relative paths from the already-selected cwd. Directory
    symlinks (including dangling links) are entries but never descent points.
    No regex filtering, sorting, renaming or cwd changes happen here. -/
def scan (cfg : Nom.Types.Config) : PosixMachine CoreCaps ScanState (Except String (List String)) :=
  let (lo, hi) := depthBounds cfg
  ⟨.visit [⟨[], 0, .directory⟩] [], advance lo hi cfg.regex.isSome⟩

end Nom.Walk
