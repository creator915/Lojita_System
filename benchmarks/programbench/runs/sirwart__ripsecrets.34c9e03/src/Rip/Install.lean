import Rip.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib

namespace Rip.Install

open LojitaCtx.Posix LojitaCtx.Io

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def bytes (s : String) : Bytes := s.toUTF8.data.toList

-- The LF is part of both what is installed and what counts as a duplicate.
private def hook : Bytes :=
  bytes "ripsecrets --strict-ignore `git diff --cached --name-only --diff-filter=ACM`\n"

private def conflict (flag : String) : String :=
  flag ++ " is not a valid option when installing pre-commits. Use --install-pre-commit alone"

private def gitPath (root : String) : Bytes :=
  bytes (if root.isEmpty || root.endsWith "/" then root ++ ".git" else root ++ "/.git")

-- Test existence, not is-directory: a .git *file* is diagnosed by openat
-- below. Never search upwards, and don't parse scanning patterns in this mode.
private def destination (opts : Rip.Types.Opts) : FreeSys CoreCaps (Except String Bytes) := do
  if opts.strictIgnore then return .error (conflict "--strict-ignore")
  if opts.onlyMatching then return .error (conflict "--only-matching")
  let git := gitPath (opts.paths.head?.getD ".")
  let .ok _ ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none git false))).toSys fsCap
    | return .error ".git directory not found"
  return .ok git

private def osMessage (e : Errno) : String :=
  let n := e.code
  let detail := match n with
    | 1 => "Operation not permitted" | 2 => "No such file or directory"
    | 4 => "Interrupted system call" | 5 => "Input/output error"
    | 6 => "No such device or address" | 9 => "Bad file descriptor"
    | 11 => "Resource temporarily unavailable" | 12 => "Cannot allocate memory"
    | 13 => "Permission denied" | 17 => "File exists" | 20 => "Not a directory"
    | 21 => "Is a directory" | 22 => "Invalid argument"
    | 23 => "Too many open files in system" | 24 => "Too many open files"
    | 26 => "Text file busy" | 27 => "File too large" | 28 => "No space left on device"
    | 29 => "Illegal seek" | 30 => "Read-only file system" | 32 => "Broken pipe"
    | 36 => "File name too long" | 40 => "Too many levels of symbolic links"
    | 95 => "Operation not supported" | 116 => "Stale file handle"
    | 122 => "Disk quota exceeded" | _ => "Unknown error " ++ toString n
  detail ++ " (os error " ++ toString n ++ ")"

private def containsHook : Bytes → Bool
  | [] => false
  | x :: xs => if hook.isPrefixOf (x :: xs) then true else containsHook xs

-- Delegate all partial-write accounting and EINTR handling (for both the
-- hook and diagnostics) to the buffered writer.
private def writerRound {S A : Type} (w : WriteProgress) (next : WriteProgress → S)
    (finish : Ret Unit → A) : FreeSys CoreCaps (S ⊕ A) :=
  match writeStep ioCap w with
  | .done (result, _) => pure (.inr (finish result))
  | .ask op h k => .step op h (fun r => .pure (.inl (next (k r))))

inductive FileState where
  | checkKind
  | scanning (off : Nat) (overlap : Bytes)
  | appending (w : WriteProgress)

private inductive Outcome where
  | installed
  | duplicate

private def readChunk (fd : Fd) (off : Nat) : FreeSys CoreCaps (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd 8192 (some off))).toSys ioCap

-- Scan raw bytes on the *same descriptor* to which we may append. Keeping
-- the last |hook|-1 bytes finds a marker split even across very short reads.
private def onFile (fd : Fd) : PosixMachine CoreCaps FileState (Ret Outcome) where
  init := .checkKind
  step
    | .checkKind => do
      match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap with
      | .ok st => match st.kind with
        | .regular => return .inl (.scanning 0 [])
        | .directory => return .inr (.err .EISDIR)
        | _ => return .inr (.err .EINVAL)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .scanning off overlap => do
      match ← readChunk fd off with
      | .ok chunk =>
        if chunk.isEmpty then
          return .inl (.appending (.ready {fd, remaining := hook}))
        let data := overlap ++ chunk.data.toList
        if containsHook data then return .inr (.ok .duplicate)
        return .inl (.scanning (off + chunk.size) (data.drop (data.length - (hook.length - 1))))
      | .err .EINTR => return .inl (.scanning off overlap)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .appending w => writerRound w .appending (Ret.map fun _ => .installed)

private def openDir (dir : Option Fd) (name : Bytes) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile dir name
    { directory := true, nofollow := true, cloexec := true } 0)).toSys fsCap

private def openHook (hooksDir : Fd) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile (some hooksDir) (bytes "pre-commit")
    { access := .readWrite, append := true, create := true, nofollow := true,
      nonblock := true, cloexec := true } 0o744)).toSys fsCap

abbrev Scoped (S : Type) := Option (Fd × S)
abbrev WorkState := Scoped (Scoped (Scoped FileState))

-- Pin the Git and hooks directories and do not follow symlinks under the
-- selected root. O_APPEND never truncates a user's hook; the creation mode
-- applies only to new files. Each scoped descriptor is closed on every exit.
private def work (git : Bytes) : PosixMachine CoreCaps WorkState (Ret Outcome) :=
  FsLib.withFd ioCap (openDir none git) fun gitDir =>
    FsLib.withFd ioCap (openDir (some gitDir) (bytes "hooks")) fun hooksDir =>
      FsLib.withFd ioCap (openHook hooksDir) onFile

inductive S where
  | choose
  | working (git : Bytes) (inner : WorkState)
  | reporting (w : WriteProgress)

private def failure (reason : String) : S :=
  .reporting (.ready {fd := 2, remaining := bytes ("Error: " ++ reason ++ "\n")})

/-- Install the static ripsecrets pre-commit line in the first repository
    argument (default: current directory). Success is silent; all install
    errors go to stderr and return 2. Does not run Git or a shell. -/
def run (opts : Rip.Types.Opts) : PosixMachine CoreCaps S UInt32 where
  init := .choose
  step
    | .choose => do
      match ← destination opts with
      | .error msg => return .inl (failure msg)
      | .ok git => return .inl (.working git (work git).init)
    | .working git inner => do
      match ← (work git).step inner with
      | .inl more => return .inl (.working git more)
      | .inr (.ok .installed) => return .inr 0
      | .inr (.ok .duplicate) => return .inl (failure "pre-commit hook has already been installed")
      | .inr (.err e) => return .inl (failure (osMessage e))
      | .inr (.wouldBlock _) => return .inl (failure (osMessage .EAGAIN))
    | .reporting w => writerRound w .reporting (fun _ => 2)

end Rip.Install
