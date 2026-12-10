import Dutree.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Dutree.Scan

open Dutree.Types LojitaCtx.Posix

/-- The scanner may observe metadata, enumerate directories, open directory
    descriptors read-only, and release them. It does not even change cwd. -/
def ReadOnlyOp : SysOp → Prop
  | .openat _ _ f _ => f.access = .readOnly ∧ f.directory = true ∧
      f.create = false ∧ f.trunc = false
  | .getcwd | .readlinkat .. | .fstatat .. | .getdents64 .. | .close .. => True
  | _ => False

/-- The operation restriction holds along every reply branch, not just on
    successful syscalls. -/
inductive ReadOnly {α : Type} : FreeSys CoreCaps α → Prop where
  | pure (x : α) : ReadOnly (.pure x)
  | call (op : SysOp) (h : op.cap ∈ CoreCaps) {k : Ret op.Result → FreeSys CoreCaps α}
      (allowed : ReadOnlyOp op) (tails : ∀ r, ReadOnly (k r)) : ReadOnly (.step op h k)

private theorem bind_readOnly {α β : Type} {p : FreeSys CoreCaps α}
    {f : α → FreeSys CoreCaps β} (hp : ReadOnly p) (hf : ∀ x, ReadOnly (f x)) :
    ReadOnly (p.bind f) := by
  induction hp with
  | pure x => exact hf x
  | call op h allowed _ ih => exact .call op h allowed ih

private abbrev Action (α : Type) := {p : FreeSys CoreCaps α // ReadOnly p}

private def ret {α : Type} (x : α) : Action α := ⟨.pure x, .pure x⟩

private def thenDo {α β : Type} (p : Action α) (f : α → Action β) : Action β :=
  ⟨p.val.bind (fun x => (f x).val), bind_readOnly p.property (fun x => (f x).property)⟩

private def ask {c : OpClass} (op : PolyOp c) (cap : op.toSys.cap ∈ CoreCaps)
    (allowed : ReadOnlyOp op.toSys) : Action (Ret op.toSys.Result) :=
  ⟨FreeSys.call op.toSys cap, .call op.toSys cap allowed (fun r => .pure r)⟩

private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hIo : .fdIoCap ∈ CoreCaps := .head _

private def statAt (dir : DirFd) (p : Bytes) (follow : Bool) : Action (Ret StatObs) :=
  ask (.getAttr (.stat (.atPath dir p follow))) hFs trivial

private def openDir (dir : DirFd) (p : Bytes) (nofollow : Bool) : Action (Ret Fd) :=
  ask (.acquire (.openFile dir p
    { access := .readOnly, directory := true, nofollow, cloexec := true } 0))
    hFs ⟨rfl, rfl, rfl, rfl⟩

private def readBatch (fd : Fd) : Action (Ret (List DirEntry)) :=
  ask (.observe (.dirEntries fd 256)) hFs trivial

private def closeDir (fd : Fd) : Action (Ret Unit) := ask (.release (.fd fd)) hIo trivial

private def encode (s : String) : Bytes := s.toUTF8.data.toList

private def display (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none => "[invalid name]"

private def slash : UInt8 := 47
private def dot : Bytes := [46]
private def dotdot : Bytes := [46, 46]
private def parts (p : Bytes) : List Bytes := (p.splitOn slash).filter (!·.isEmpty)

private def measured (opts : Options) (s : StatObs) : Nat :=
  if opts.usage then s.blocks * 512 else s.size

private structure Root where
  path : Bytes
  st : StatObs
  target : Option StatObs := none

private structure Queue where
  todo : List Root
  doneRev : List Tree := []

private structure Tally where
  name : Bytes
  size : Nat
  childrenRev : List Tree := []
  mark : Option Mark := none

private def attr (s : StatObs) : FileAttr := ⟨s.kind, s.mode, s.nlink⟩

private def mark (opts : Options) (s : StatObs) (target : Option StatObs := none) : Option Mark :=
  if opts.collectColors then some ⟨attr s, target.map attr⟩ else none

private def Tally.tree (a : Tally) : Tree :=
  .node (display a.name) a.size a.childrenRev.reverse a.mark

private def keepChildren : Option Nat → Bool
  | some 0 => false
  | _ => true

private def Tally.add (a child : Tally) (levels : Option Nat) : Tally :=
  { a with size := a.size + child.size
           childrenRev := if keepChildren levels then child.tree :: a.childrenRev else a.childrenRev }

/-- Each active directory owns its descriptor and at most one pending readdir
    batch. Entries and child lookups stay relative to that descriptor. -/
private structure Frame where
  fd : Fd
  key : Nat × Nat
  levels : Option Nat
  pending : List DirEntry
  acc : Tally

private inductive State where
  | validate (paths : List String) (checkedRev : List Root) (checkOnly : Bool)
  | walk (q : Queue) (stack : List Frame)
  | resolveName (q : Queue) (r : Root) (dirsRev todo : List Bytes) (linksLeft : Nat)

private abbrev Round := Action (Sum State Scanned)

private def missing (p : String) : Scanned :=
  { code := 1, diagnostics := "path " ++ p ++ " doesn't exist\n" }

private def contribute (q : Queue) (stack : List Frame) (a : Tally) : State :=
  match stack with
  | [] => .walk { q with doneRev := a.tree :: q.doneRev } []
  | f :: fs => .walk q ({ f with acc := f.acc.add a f.levels } :: fs)


private def next (s : State) : Round := ret (.inl s)

/-- Validate argv in order, using the original spelling (not a normalized
    path). In particular, a nonexistent component followed by ".." fails. -/
private def validateStep (paths : List String) (checked : List Root) (checkOnly : Bool) : Round :=
  match paths with
  | [] => if checkOnly then ret (.inr {}) else next (.walk { todo := checked.reverse } [])
  | arg :: rest =>
    let path := encode arg
    if path.isEmpty then ret (.inr (missing arg))
    else
      let mustBeDir := path.getLast? == some slash
      thenDo (statAt none path mustBeDir) fun
      | .ok st =>
        if mustBeDir && st.kind != .directory then ret (.inr (missing arg))
        else if st.kind == .symlink then
          thenDo (statAt none path true) fun
          | .ok target => next (.validate rest (⟨path, st, some target⟩ :: checked) checkOnly)
          | .err .EINTR => next (.validate paths checked checkOnly)
          | _ => ret (.inr (missing arg))
        else next (.validate rest (⟨path, st, none⟩ :: checked) checkOnly)
      | .err .EINTR => next (.validate paths checked checkOnly)
      | _ => ret (.inr (missing arg))

private def enter (opts : Options) (q : Queue) (parents : List Frame) (levels : Option Nat)
    (dir : DirFd) (path name : Bytes) (nofollow : Bool) (st : StatObs) (retry : State) : Round :=
  let a : Tally := { name, size := measured opts st, mark := mark opts st }
  thenDo (openDir dir path nofollow) fun
  | .ok fd => next (.walk q (⟨fd, (st.dev, st.ino), levels, [], a⟩ :: parents))
  | .err .EINTR => next retry
  | _ => next (contribute q parents a)

private def enterRoot (opts : Options) (q : Queue) (r : Root) (name : Bytes) (retry : State) : Round :=
  enter opts q [] opts.depth none r.path name (r.path.getLast? != some slash) r.st retry

private def rootStep (opts : Options) (q : Queue) : Round :=
  match q.todo with
  | [] => ret (.inr { roots := q.doneRev.reverse })
  | r :: rs =>
    let q' := { q with todo := rs }
    let segments := parts r.path
    let base := segments.getLast?.getD [slash]
    if r.st.kind != .directory then
      next (contribute q' [] { name := base, size := measured opts r.st, mark := mark opts r.st r.target })
    else if segments.isEmpty || (r.path.getLast? != some slash && base != dot && base != dotdot) then
      enterRoot opts q' r base (.walk q [])
    else if r.path.head? == some slash then
      next (.resolveName q' r [] segments 40)
    else
      thenDo (ask (.getAttr .cwd) hFs trivial) fun
      | .ok cwd => next (.resolveName q' r (parts cwd).reverse segments 40)
      | .err .EINTR => next (.walk q [])
      | _ => enterRoot opts q' r base (.walk q [])

/-- Only the display name needs physical path resolution. For example, in
    "link/.." the target components of "link" must be consumed before "..".
    Traversal still opens the original path. The link bound is the Linux
    namei bound and is not a bound on tree depth. -/
private def resolveStep (opts : Options) (q : Queue) (r : Root) (dirs todo : List Bytes)
    (links : Nat) : Round :=
  let retry := State.resolveName q r dirs todo links
  match todo with
  | [] => enterRoot opts q r (dirs.head?.getD [slash]) retry
  | seg :: rest =>
    if seg == dot then next (.resolveName q r dirs rest links)
    else if seg == dotdot then next (.resolveName q r (dirs.drop 1) rest links)
    else
      let dirs' := seg :: dirs
      let probe := slash :: List.intercalate [slash] dirs'.reverse
      thenDo (ask (.getAttr (.readlink none probe)) hFs trivial) fun
      | .ok target =>
        match links with
        | 0 => enterRoot opts q r ((parts r.path).getLast?.getD [slash]) retry
        | k + 1 =>
          let parent := if target.head? == some slash then [] else dirs
          next (.resolveName q r parent (parts target ++ rest) k)
      | .err .EINTR => next retry
      | _ => next (.resolveName q r dirs' rest links)

/-- Enumerated (visible) levels filter by the displayed entry name. The size
    walk below a depth cutoff, by contrast, counts the entire subtree. -/
private def ignored (opts : Options) (excluded : List String) (visible : Bool) (e : DirEntry) : Bool :=
  e.name == dot || e.name == dotdot || (visible &&
    ((opts.noHidden && (display e.name).startsWith ".") ||
     (!excluded.isEmpty && excluded.contains (display e.name)) ||
     (opts.filesOnly && e.kind == .directory)))

private def childStep (opts : Options) (excluded : List String) (q : Queue) (f : Frame)
    (fs : List Frame) (e : DirEntry) (rest : List DirEntry) : Round :=
  let parents := { f with pending := rest } :: fs
  let skip := State.walk q parents
  let retry := State.walk q (f :: fs)
  let visible := keepChildren f.levels
  if ignored opts excluded visible e then next skip
  else thenDo (statAt (some f.fd) e.name false) fun
    | .ok st =>
      let a : Tally := { name := e.name, size := measured opts st, mark := mark opts st }
      if st.kind == .directory then
        if visible && opts.filesOnly then next skip
        -- Guard only the active ancestry, not sibling entries or other roots.
        else if parents.any (fun p => p.key == (st.dev, st.ino)) then next (contribute q parents a)
        else enter opts q parents (f.levels.map Nat.pred) (some f.fd) e.name e.name true st retry
      else if visible && (opts.filesOnly || opts.collectColors) && st.kind == .symlink then
        thenDo (statAt (some f.fd) e.name true) fun
        | .ok dst => if opts.filesOnly && dst.kind == .directory then next skip
                     else next (contribute q parents { a with mark := mark opts st (some dst) })
        | .err .EINTR => next retry
        | _ => next (contribute q parents a)
      else next (contribute q parents a)
    | .err .EINTR => next retry
    | _ => next skip

private def finishDir (q : Queue) (f : Frame) (fs : List Frame) : Round :=
  thenDo (closeDir f.fd) fun _ => next (contribute q fs f.acc)

private def advance (opts : Options) (excluded : List String) : State → Round
  | .validate paths checked checkOnly => validateStep paths checked checkOnly
  | .resolveName q r dirs todo k => resolveStep opts q r dirs todo k
  | .walk q [] => rootStep opts q
  | .walk q (f :: fs) =>
    match f.pending with
    | entry :: rest => childStep opts excluded q f fs entry rest
    | [] =>
      thenDo (readBatch f.fd) fun
      | .ok [] => finishDir q f fs
      | .ok (e :: es) => next (.walk q ({ f with pending := e :: es } :: fs))
      | .err .EINTR => next (.walk q (f :: fs))
      | _ => finishDir q f fs

/-- Read a forest in argv and raw directory-entry order. Directory totals
    include their own metadata and all included descendants, independently of
    the requested display depth. No results are published during validation. -/
def scan (opts : Options) (paths : List String) (checkOnly : Bool := false) : PosixMachine CoreCaps State Scanned :=
  let excluded := opts.excludes
  ⟨.validate (if paths.isEmpty then ["."] else paths) [] checkOnly, fun s => (advance opts excluded s).val⟩

theorem scan_readOnly (opts : Options) (paths : List String) (s : State) (checkOnly : Bool := false) :
    ReadOnly ((scan opts paths checkOnly).step s) :=
  (advance opts (opts.excludes) s).property

end Dutree.Scan
