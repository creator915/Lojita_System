import RunKit.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace RunKit.Scratch

open LojitaCtx.Posix LojitaCtx.Io
open RunKit.Types (bytes)

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private abbrev Sys := FreeSys CoreCaps

private def single (b : Bytes) : Bool :=
  !b.isEmpty && b != [46] && b != [46, 46] && !b.contains 47 && !b.contains 0

-- Neither plan paths nor kernel dirent names can reach *at operations unvalidated.
private abbrev Part := { b : Bytes // single b = true }
private def part? (b : Bytes) : Option Part :=
  if h : single b = true then some ⟨b, h⟩ else none

private def closeFd (fd : Fd) : Sys (Ret Unit) :=
  FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

private def dflags : OpenFlags := { directory := true, nofollow := true, cloexec := true }

private def openDir (dir : Fd) (p : Part) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile (some dir) p.val dflags 0)).toSys hFs

private def mkdir (dir : Fd) (p : Part) : Sys (Ret Unit) :=
  FreeSys.call (PolyOp.mutate (.graph (.mkdir (some dir) p.val 0o700))).toSys hFs

private def unlink (dir : Fd) (p : Part) (isDir : Bool) : Sys (Ret Unit) :=
  FreeSys.call (PolyOp.mutate (.graph (.unlink (some dir) p.val isDir))).toSys hFs

private def statFd (fd : Fd) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo

private def lstat (parent : Fd) (p : Part) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath (some parent) p.val false))).toSys hFs

private structure Link where
  parent : Fd
  name : Part
  dev : Nat
  ino : Nat

/-- Owned handle. Borrow it for staging, then consume it exactly once with
    `remove` after users of the tree have finished. Both fds are close-on-exec.
    The absolute path is for clients; cleanup never resolves it. -/
structure Temp where
  private mk ::
  path : String
  fd : Fd
  private link : Link

private inductive CreateState where
  | start
  | sample (root : String) (chars : List Char)
  | make (parent : Fd) (root base : String) (name : Part)
  | pin (parent : Fd) (base : String) (name : Part)

-- 248 = 4 * 62: rejection, rather than reduction mod 62 of every octet.
private def digit? (b : UInt8) : Option Char :=
  if b.toNat ≥ 248 then none else
    let i := b.toNat % 62
    some (Char.ofNat (if i < 26 then 97+i else if i < 52 then 65+(i-26) else 48+(i-52)))

private def failCreate (parent : Fd) : Sys (CreateState ⊕ Except String Temp) := do
  let _ ← closeFd parent
  return .inr (.error "Error: could not create a temporary directory\n")

private def abortDir (parent : Fd) (name : Part) : Sys (CreateState ⊕ Except String Temp) := do
  let _ ← unlink parent name true
  failCreate parent

private def pinCreated (parent : Fd) (base : String) (name : Part) :
    Sys (CreateState ⊕ Except String Temp) := do
  match ← openDir parent name with
  | .err .EINTR => return .inl (.pin parent base name)
  | .ok fd =>
    -- Make the mode exact without changing the process-wide umask.
    let st ← statFd fd
    let mode ← FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) 0o700)).toSys hFs
    match st, mode with
    | .ok s, .ok () =>
      return .inr (.ok ⟨base, fd, ⟨parent, name, s.dev, s.ino⟩⟩)
    | _, _ =>
      let _ ← closeFd fd
      abortDir parent name
  | _ => abortDir parent name

private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def joinPath (dir name : String) : String :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

-- Materialize an absolute path before starting any interpreter with a changed cwd.
private def rootDir : Sys String := do
  let .ok vars ← (FreeSys.call (PolyOp.getAttr .environ).toSys hEnv :
                  Sys (Ret (List (Bytes × Bytes)))) | return "/tmp"
  let some (_, raw) := vars.find? (fun e => e.1 == bytes "TMPDIR") | return "/tmp"
  let some dir := String.fromUTF8? raw.toByteArray | return "/tmp"
  if dir.startsWith "/" then return dir
  let .ok cwd ← (FreeSys.call (PolyOp.getAttr .cwd).toSys hFs : Sys (Ret Bytes)) | return dir
  return joinPath ((String.fromUTF8? cwd.toByteArray).getD ".") dir

private def createError (label path : String) (e : Errno) : String :=
  let desc := match e with
    | .EROFS => "Read-only file system (os error 30)"
    | other => RunKit.Types.FileIssue.reason true (.syscall other)
  "Error: failed to create temporary directory for " ++ label ++
    "\n\nCaused by:\n    " ++ desc ++ " at path \"" ++ path ++ "\"\n"

/-- Create a fresh private directory with an alphanumeric random suffix.
    On collision, resample; keep the parent fd pinned for all subsequent operations. -/
def createNamed (stem label : String) : PosixMachine CoreCaps CreateState (Except String Temp) :=
  let unknown := Sum.inr (Except.error "Error: could not create a temporary directory\n")
  ⟨.start, fun
    | .start => do
      if !single (bytes stem) then return unknown
      return .inl (.sample (← rootDir) [])
    | .sample root chars => do
      let need := 6 - chars.length
      match ← FreeSys.call (PolyOp.observe (.entropy need)).toSys hClock with
      | .err .EINTR => return .inl (.sample root chars)
      | .ok bs =>
        if bs.size == 0 || bs.size > need then return unknown
        let s := chars ++ bs.data.toList.filterMap digit?
        if s.length < 6 then return .inl (.sample root s)
        let base := stem ++ String.ofList s
        let some name := part? (bytes base) | return unknown
        let path := joinPath root base
        match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes root)
            { directory := true, cloexec := true } 0)).toSys hFs with
        | .ok parent => return .inl (.make parent root path name)
        | .err .EINTR => return .inl .start
        | .err e => return .inr (.error (createError label path e))
        | _ => return unknown
      | _ => return unknown
    | .make parent root path name => do
      match ← mkdir parent name with
      | .ok () => return .inl (.pin parent path name)
      | .err .EINTR => return .inl (.make parent root path name)
      | .err .EEXIST =>
        let _ ← closeFd parent
        return .inl (.sample root [])
      | .err e =>
        let _ ← closeFd parent
        return .inr (.error (createError label path e))
      | _ => failCreate parent
    | .pin parent path name => pinCreated parent path name⟩

def create (lang : String) :=
  let label := if ["c","cpp","rust","java","kotlin"].contains lang then lang ++ " build"
    else (if ["go","lua","php"].contains lang then lang else lang.capitalize) ++ " source"
  createNamed ("run-" ++ lang) label

private abbrev FileList := List (List Part × Bytes)

private def parseFile (f : String × Bytes) : Option (List Part × Bytes) := do
  let ps ← ((bytes f.1).splitOn 47).mapM part?
  if ps.isEmpty then none else some (ps, f.2)

private inductive StageState where
  | invalid
  | next (files : FileList)
  | walk (owned : Option Fd) (parts : List Part) (data : Bytes) (rest : FileList)
  | writing (owned : Option Fd) (leaf : Part) (w : BufWriter) (rest : FileList)

-- none denotes the borrowed Temp.fd. Only an intermediate directory is owned.
private def closeOwned : Option Fd → Sys (Ret Unit)
  | none => pure (.ok ())
  | some fd => closeFd fd

private def failStage (owned : Option Fd) : Sys (StageState ⊕ Bool) := do
  let _ ← closeOwned owned
  return .inr false

private def createFile (parent : Fd) (p : Part) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile (some parent) p.val
    { access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true }
    0o600)).toSys hFs

private def descend (t : Temp) (owned : Option Fd) (p : Part) (tail : List Part)
    (data : Bytes) (rest : FileList) : Sys (StageState ⊕ Bool) := do
  let dir := owned.getD t.fd
  let again := StageState.walk owned (p :: tail) data rest
  match ← mkdir dir p with
  | .err .EINTR => return .inl again
  | .ok () | .err .EEXIST =>
    match ← openDir dir p with
    | .err .EINTR => return .inl again
    | .ok child =>
      let r ← statFd child
      let c ← closeOwned owned
      match r, c with
      | .ok s, .ok () =>
        if s.dev == t.link.dev then return .inl (.walk (some child) tail data rest)
        failStage (some child)
      | _, _ => failStage (some child)
    | _ => failStage owned
  | _ => failStage owned

-- On a write error the new file is still pinned. Skip an entry whose name has
-- been rebound rather than unlinking it as the partial file.
private def discardPartial (parent : Fd) (p : Part) (fd : Fd) : Sys Unit := do
  let .ok file ← statFd fd | return ()
  let .ok entry ← lstat parent p | return ()
  if entry.kind == .regular && entry.dev == file.dev && entry.ino == file.ino then
    let _ ← unlink parent p false

private def finishWrite (t : Temp) (owned : Option Fd) (p : Part) (fd : Fd)
    (rest : FileList) (result : Ret Unit) : Sys (StageState ⊕ Bool) := do
  match result with
  | .ok () => pure ()
  | _ => discardPartial (owned.getD t.fd) p fd
  let written := FsLib.afterClose result (← closeFd fd)
  -- A delayed close error also fails staging. The caller's remove owns cleanup.
  match FsLib.afterClose written (← closeOwned owned) with
  | .ok () => return .inl (.next rest)
  | _ => return .inr false

/-- Stage a plan beneath the borrowed root. Validate all spellings before any
    syscall; open each intermediate component separately. Existing leaf entries
    (including symlinks, FIFOs and hard links) are never opened for writing.
    On failure, the caller still owns the Temp and should pass it to remove. -/
def stage (t : Temp) (files : List (String × Bytes)) : PosixMachine CoreCaps StageState Bool :=
  let init := match files.mapM parseFile with
    | some fs => StageState.next fs
    | none => StageState.invalid
  ⟨init, fun
    | .invalid => pure (.inr false)
    | .next [] => pure (.inr true)
    | .next ((ps, data) :: rest) => pure (.inl (.walk none ps data rest))
    | .walk owned [] _ _ => failStage owned
    | .walk owned [p] data rest => do
      match ← createFile (owned.getD t.fd) p with
      | .ok fd => return .inl (.writing owned p ⟨fd, data, 0⟩ rest)
      | .err .EINTR => return .inl (.walk owned [p] data rest)
      | _ => failStage owned
    | .walk owned (p :: q :: qs) data rest => descend t owned p (q :: qs) data rest
    | .writing owned p w rest => do
      if w.remaining.isEmpty then finishWrite t owned p w.fd rest (.ok ()) else
        let r ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
        match w.receive r with
        | .ready w' => return .inl (.writing owned p w' rest)
        | .stopped (e, _) => finishWrite t owned p w.fd rest e⟩

private structure Frame where
  fd : Fd
  link : Link

private abbrev Names := List (Part × InodeId)
private abbrev Parents := List (Frame × Names)

private inductive RemoveState where
  | start
  | scan (dir : Frame) (acc : Names) (up : Parents)
  | visit (dir : Frame) (names : Names) (up : Parents)

private def matchesDir (link : Link) (s : StatObs) : Bool :=
  s.kind == .directory && s.dev == link.dev && s.ino == link.ino

private def ownerAccess (fd : Fd) (s : StatObs) : Sys (Ret Unit) :=
  if (s.mode &&& 0o700) == 0o700 then pure (.ok ())
  else FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) 0o700)).toSys hFs

private def remember (acc : Names) (e : DirEntry) : Names :=
  match part? e.name with
  | some p => (p, e.ino) :: acc
  | none => acc

private def afterEntry {α : Type} (r : Ret α) (again next : RemoveState) :
    Sys (RemoveState ⊕ Unit) :=
  pure (.inl (match r with | .err .EINTR => again | _ => next))

private def enterChild (link : Link) (again next : RemoveState) (up : Parents) :
    Sys (RemoveState ⊕ Unit) := do
  match ← openDir link.parent link.name with
  | .ok child =>
    let r ← statFd child
    if let .ok s := r then
      if matchesDir link s then
        let _ ← ownerAccess child s
        return .inl (.scan ⟨child, link⟩ [] up)
    let _ ← closeFd child
    afterEntry r again next
  | r => afterEntry r again next

private def visitEntry (dir : Frame) (p : Part) (ino : InodeId) (rest : Names)
    (up : Parents) : Sys (RemoveState ⊕ Unit) := do
  let again := RemoveState.visit dir ((p, ino) :: rest) up
  let next := RemoveState.visit dir rest up
  -- Do not trust d_type; an opened subdir must also match the no-follow stat.
  match ← lstat dir.fd p with
  | .ok s =>
    if s.ino != ino || s.dev != dir.link.dev then return .inl next
    if s.kind != .directory then
      afterEntry (← unlink dir.fd p false) again next
    else
      -- An empty dir needs no fd. In particular EBUSY (a mount point) is
      -- *not* interpreted as permission to recurse.
      match ← unlink dir.fd p true with
      | .err .ENOTEMPTY | .err .EEXIST =>
        enterChild ⟨dir.fd, p, s.dev, ino⟩ again next ((dir, rest) :: up)
      | r => afterEntry r again next
  | r => afterEntry r again next

private def finishDir (dir : Frame) (up : Parents) : Sys (RemoveState ⊕ Unit) := do
  -- Includes the root: recheck the name against the still-pinned inode.
  let r ← FsLib.andThen (lstat dir.link.parent dir.link.name) fun s =>
    if matchesDir dir.link s then unlink dir.link.parent dir.link.name true else pure (.ok ())
  if let .err .EINTR := r then return .inl (.visit dir [] up)
  let _ ← closeFd dir.fd
  match up with
  | (par, siblings) :: more => return .inl (.visit par siblings more)
  | [] =>
    let _ ← closeFd dir.link.parent
    return .inr ()

/-- Consume the handle and remove its quiescent tree in postorder. Snapshot
    names to EOF before mutating a directory (deletion can change directory
    offsets). Every child operation is relative to its pinned parent, including
    the final rmdir under the temporary root. On a permanent OS error, continue best-effort
    with remaining entries and unwind all owned fds; never retry close by number. -/
def remove (t : Temp) : PosixMachine CoreCaps RemoveState Unit :=
  ⟨.start, fun
    | .start => do
      let root : Frame := ⟨t.fd, t.link⟩
      match ← statFd t.fd with
      | .err .EINTR => return .inl .start
      | .ok s =>
        if matchesDir t.link s then
          let _ ← ownerAccess t.fd s
          let r ← FreeSys.call (PolyOp.setAttr (.seek t.fd 0 .set)).toSys hIo
          if let .err .EINTR := r then return .inl .start
          return .inl (.scan root [] [])
        return .inl (.visit root [] [])
      | _ => return .inl (.visit root [] [])
    | .scan dir acc up => do
      match ← FreeSys.call (PolyOp.observe (.dirEntries dir.fd 128)).toSys hFs with
      | .ok [] => return .inl (.visit dir acc up)
      | .ok batch => return .inl (.scan dir (batch.foldl remember acc) up)
      | .err .EINTR => return .inl (.scan dir acc up)
      | _ => return .inl (.visit dir acc up)
    | .visit dir [] up => finishDir dir up
    | .visit dir ((p, ino) :: rest) up => visitEntry dir p ino rest up⟩

end RunKit.Scratch
