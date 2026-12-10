import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath

namespace LojitaSys.Scope.ScopedFs
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Scope.ScopedPath

/- ## 1. Capability Witnesses & Zero-Fuel Machine Combinators -/

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natToBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

private def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

private def endsWithBytes (suf xs : Bytes) : Bool :=
  hasPrefixBytes suf.reverse xs.reverse

private def containsSubstrBytes (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | xs@(_ :: tl) => if hasPrefixBytes needle xs then true else containsSubstrBytes needle tl

private def joinLinesBytes (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x => if acc.isEmpty then x else acc ++ [10] ++ x) []

private def splitLinesBytes (bs : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (cur.reverse :: acc).reverse
    | b :: rest =>
      if b == 10 then
        go rest [] (cur.reverse :: acc)
      else
        go rest (b :: cur) acc
  go bs [] []

private def joinOsPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some slashByte then dir ++ sub
  else dir ++ [slashByte] ++ sub

private def eitherMach {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inl s'))
          | .inr a  => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inr s'))
          | .inr a  => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def loopMach {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/- ## 2. Opaque Pinned-`DirFd` Capability Handles (`ReadOnlyDirCap`, `ReadWriteDirCap`, `ScopedWorkspace`) -/

/-- Read-only pinned directory descriptor capability (e.g. `$LOJITA_NODE_DIR/spec`).
    `private mk ::` prevents unprivileged code from forging or mutating the descriptor. -/
structure ReadOnlyDirCap where
  private mk ::
  private rawFd : Fd

/-- Read-write pinned directory descriptor capability (e.g. `$LOJITA_NODE_DIR/src` or `.node/scratch`).
    Can be attenuated downwards to `ReadOnlyDirCap`, never escalated upwards. -/
structure ReadWriteDirCap where
  private mk ::
  private rawFd : Fd

/-- Safe downward attenuation from read-write to read-only directory capability. -/
def ReadWriteDirCap.toReadOnly (c : ReadWriteDirCap) : ReadOnlyDirCap :=
  ⟨c.rawFd⟩

/-- Opaque node workspace handed to a workbench script by `HostWrapper`:
    - `specCap`: strictly read-only pinned `DirFd` for `$LOJITA_NODE_DIR/spec`;
    - `srcCap`: read-write pinned `DirFd` for `$LOJITA_NODE_DIR/src`;
    - `scratchCap`: read-write pinned `DirFd` for `$LOJITA_NODE_DIR/.node/scratch`. -/
structure ScopedWorkspace where
  private mk ::
  specCap    : ReadOnlyDirCap
  srcCap     : ReadWriteDirCap
  scratchCap : ReadWriteDirCap

/-- Trusted host-only constructor for `ReadOnlyDirCap`, gated on `PolyOp .acquire`
    (which `WorkbenchTriage` strictly forbids in workbench scripts). -/
def ReadOnlyDirCap.mintTrusted (_gate : PolyOp .acquire) (fd : Fd) : ReadOnlyDirCap :=
  ⟨fd⟩

/-- Trusted host-only constructor for `ReadWriteDirCap`, gated on `PolyOp .acquire`. -/
def ReadWriteDirCap.mintTrusted (_gate : PolyOp .acquire) (fd : Fd) : ReadWriteDirCap :=
  ⟨fd⟩

/-- Trusted host-only constructor for `ScopedWorkspace`, gated on `PolyOp .acquire`. -/
def ScopedWorkspace.mintTrusted (_gate : PolyOp .acquire)
    (specCap : ReadOnlyDirCap) (srcCap scratchCap : ReadWriteDirCap) : ScopedWorkspace :=
  ⟨specCap, srcCap, scratchCap⟩

/-- Trusted host-only descriptor extractor for cleanup (`close`), gated on `PolyOp .release`. -/
def ReadOnlyDirCap.fdTrusted (_gate : PolyOp .release) (c : ReadOnlyDirCap) : Fd :=
  c.rawFd

/-- Trusted host-only descriptor extractor for cleanup (`close`), gated on `PolyOp .release`. -/
def ReadWriteDirCap.fdTrusted (_gate : PolyOp .release) (c : ReadWriteDirCap) : Fd :=
  c.rawFd

/- ## 3. Segment-by-Segment `O_NOFOLLOW | O_CLOEXEC` Pinned-`DirFd` Traversal -/

private def closeIfOwned (fd : Fd) (owned : Bool) : FreeSys CoreCaps Unit := do
  if owned then
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return ()
  else
    return ()

private def openSubdirNoFollowFree (curFd : Fd) (seg : PathSeg) (createMissing : Bool) :
    FreeSys CoreCaps (Except Errno Fd) := do
  if createMissing then
    match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir (some curFd) seg.bytes 0o755))).toSys hFs with
    | .ok ()       => pure ()
    | .err .EEXIST => pure ()
    | .err e       => return .error e
    | .wouldBlock _ => return .error .EAGAIN
  let flags : OpenFlags := {
    access    := .readOnly
    directory := true
    nofollow  := true
    cloexec   := true
  }
  match ← FreeSys.call (PolyOp.acquire (.openFile (some curFd) seg.bytes flags 0)).toSys hFs with
  | .ok fd        => return .ok fd
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

/-- Walk a list of validated directory segments relative to `curFd` using `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`.
    Closes every intermediate descriptor immediately on both success and failure; never closes the root cap fd. -/
private def traverseDirSegsFree (curFd : Fd) (ownsCur : Bool) (createMissing : Bool) :
    List PathSeg → FreeSys CoreCaps (Except Errno (Fd × Bool))
  | [] => return .ok (curFd, ownsCur)
  | seg :: rest => do
    let stepRes ← openSubdirNoFollowFree curFd seg createMissing
    closeIfOwned curFd ownsCur
    match stepRes with
    | .error e   => return .error e
    | .ok nextFd => traverseDirSegsFree nextFd true createMissing rest

/- ## 4. Pinned-`DirFd` File & Directory Machines (`PosixMachine CoreCaps`) -/

/-- Read an entire regular file under `cap` following `rel` segment-by-segment with `O_NOFOLLOW | O_CLOEXEC`. -/
def readFileCapMachine (cap : ReadOnlyDirCap) (rel : ScopedRelPath) :=
  let (parents, leaf) := rel.parentAndLeaf
  let openAct : FreeSys CoreCaps (Except Errno Fd) := do
    match ← traverseDirSegsFree cap.rawFd false false parents with
    | .error e => return .error e
    | .ok (pFd, ownsP) =>
      let flags : OpenFlags := { access := .readOnly, nofollow := true, cloexec := true }
      let fRes ← FreeSys.call (PolyOp.acquire (.openFile (some pFd) leaf.bytes flags 0)).toSys hFs
      closeIfOwned pFd ownsP
      match fRes with
      | .ok fd        => return .ok fd
      | .err e        => return .error e
      | .wouldBlock _ => return .error .EAGAIN
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Bytes) <|
      match oRes with
      | .error e => .inl (.error e)
      | .ok fd =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Errno Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs        => return .ok bs
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

/-- Truncate-write a file under `cap` (`O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC`),
    auto-creating missing parent subdirectories safely without following symlinks. -/
def writeFileTruncCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : Bytes) (mode : FileMode := 0o644) :=
  let (parents, leaf) := rel.parentAndLeaf
  let openAct : FreeSys CoreCaps (Except Errno Fd) := do
    match ← traverseDirSegsFree cap.rawFd false true parents with
    | .error e => return .error e
    | .ok (pFd, ownsP) =>
      let flags : OpenFlags := {
        access   := .writeOnly
        create   := true
        trunc    := true
        nofollow := true
        cloexec  := true
      }
      let fRes ← FreeSys.call (PolyOp.acquire (.openFile (some pFd) leaf.bytes flags mode)).toSys hFs
      closeIfOwned pFd ownsP
      match fRes with
      | .ok fd        => return .ok fd
      | .err e        => return .error e
      | .wouldBlock _ => return .error .EAGAIN
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match oRes with
      | .error e => .inl (.error e)
      | .ok fd =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := data }).bind fun (wRes, _) =>
            PosixMachine.ofFree (A := Except Errno Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok ()        => return .ok ()
              | .err e        => return .error e
              | .wouldBlock _ => return .error .EAGAIN

private def scopedTmpName (n : Nat) : Bytes :=
  ascii (".lojita-scoped-tmp-" ++ toString n)

private inductive ScopedAtomicState where
  | openParent
  | create (parent : Fd) (ownsParent : Bool) (n : Nat)
  | writing (parent : Fd) (ownsParent : Bool) (tmpName : Bytes) (writer : BufWriter)
  | finish (res : Except Errno Unit)

/-- Atomic write under `cap`:
    1. Walks intermediate directories with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`;
    2. Rejects any existing symlink at `leaf` via `fstatat(..., follow := false)` (`ELOOP`);
    3. Creates an exclusive sibling temp file with `O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`;
    4. Writes all bytes, closes temp file, and atomically `renameat2`s onto `leaf` inside `parentFd`. -/
def writeFileAtomicCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : Bytes) (mode : FileMode := 0o644) :
    PosixMachine CoreCaps ScopedAtomicState (Except Errno Unit) :=
  let (parents, leaf) := rel.parentAndLeaf
  let doneWithParent (pFd : Fd) (ownsP : Bool) (r : Except Errno Unit) :
      FreeSys CoreCaps (Sum ScopedAtomicState (Except Errno Unit)) := do
    closeIfOwned pFd ownsP
    return .inr r
  let finishWrite (pFd : Fd) (ownsP : Bool) (tmpName : Bytes) (w : BufWriter) (r : Ret Unit) :
      FreeSys CoreCaps (Sum ScopedAtomicState (Except Errno Unit)) := do
    let cRes ← FreeSys.call (PolyOp.release (.fd w.fd)).toSys hIo
    let writtenOk : Except Errno Unit :=
      match r, cRes with
      | .ok (), .ok ()        => .ok ()
      | .ok (), .err e        => .error e
      | .ok (), .wouldBlock _ => .error .EAGAIN
      | .err e, _             => .error e
      | .wouldBlock _, _      => .error .EAGAIN
    match writtenOk with
    | .error e =>
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
      doneWithParent pFd ownsP (.error e)
    | .ok () =>
      -- Re-check target is not a symlink before rename
      match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some pFd) leaf.bytes false))).toSys hFs with
      | .ok st =>
        if st.kind == .symlink then
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
          doneWithParent pFd ownsP (.error .ELOOP)
        else
          match ← FreeSys.call (PolyOp.mutate (.graph (.rename (some pFd) tmpName (some pFd) leaf.bytes false false))).toSys hFs with
          | .ok () => doneWithParent pFd ownsP (.ok ())
          | .err e =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
            doneWithParent pFd ownsP (.error e)
          | .wouldBlock _ =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
            doneWithParent pFd ownsP (.error .EAGAIN)
      | _ =>
        match ← FreeSys.call (PolyOp.mutate (.graph (.rename (some pFd) tmpName (some pFd) leaf.bytes false false))).toSys hFs with
        | .ok () => doneWithParent pFd ownsP (.ok ())
        | .err e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
          doneWithParent pFd ownsP (.error e)
        | .wouldBlock _ =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) tmpName false))).toSys hFs
          doneWithParent pFd ownsP (.error .EAGAIN)
  { init := .openParent
    step := fun
      | .finish r => pure (.inr r)
      | .openParent => do
        match ← traverseDirSegsFree cap.rawFd false true parents with
        | .error e => return .inr (.error e)
        | .ok (pFd, ownsP) =>
          match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some pFd) leaf.bytes false))).toSys hFs with
          | .ok st =>
            if st.kind == .symlink then
              doneWithParent pFd ownsP (.error .ELOOP)
            else if st.kind == .directory then
              doneWithParent pFd ownsP (.error .EISDIR)
            else
              return .inl (.create pFd ownsP 0)
          | _ =>
            return .inl (.create pFd ownsP 0)
      | .create pFd ownsP n => do
        let i := if scopedTmpName n == leaf.bytes then n + 1 else n
        let tName := scopedTmpName i
        let flags : OpenFlags := {
          access   := .writeOnly
          create   := true
          excl     := true
          nofollow := true
          cloexec  := true
        }
        match ← FreeSys.call (PolyOp.acquire (.openFile (some pFd) tName flags mode)).toSys hFs with
        | .ok fd        => return .inl (.writing pFd ownsP tName ⟨fd, data, 0⟩)
        | .err .EEXIST  => return .inl (.create pFd ownsP (i + 1))
        | .err e        => doneWithParent pFd ownsP (.error e)
        | .wouldBlock _ => doneWithParent pFd ownsP (.error .EAGAIN)
      | .writing pFd ownsP tName w =>
        if w.remaining.isEmpty then
          finishWrite pFd ownsP tName w (.ok ())
        else do
          let res ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
          match w.receive res with
          | .ready next   => return .inl (.writing pFd ownsP tName next)
          | .stopped (r, _) => finishWrite pFd ownsP tName w r }

/-- Pure exact-match byte replacement helper.
    When `replaceAll = false`, requires a unique occurrence (rejects 0 or >1 matches). -/
def replaceExactBytes (content target replacement : Bytes) (replaceAll : Bool := false) :
    Except Bytes (Bytes × Nat) :=
  match target with
  | [] => .error (ascii "EDIT_EMPTY_TARGET")
  | t0 :: ts =>
    let tgt := t0 :: ts
    let rec go (rem : Bytes) (acc : Bytes) (cnt : Nat) : Bytes × Nat :=
      match rem with
      | [] => (acc.reverse, cnt)
      | b :: rest =>
        if hasPrefixBytes tgt (b :: rest) then
          go (rest.drop ts.length) (replacement.reverse ++ acc) (cnt + 1)
        else
          go rest (b :: acc) cnt
    termination_by rem.length
    decreasing_by
      all_goals (simp_wf; try omega)
    let (out, cnt) := go content [] 0
    if cnt == 0 then
      .error (ascii "EDIT_TARGET_NOT_FOUND")
    else if !replaceAll && cnt > 1 then
      .error (ascii "EDIT_TARGET_AMBIGUOUS (" ++ natToBytes cnt ++ ascii " matches)")
    else
      .ok (out, cnt)

private def formatErrno (e : Errno) : Bytes :=
  ascii (toString (repr e))

/-- Read, perform exact text replacement, and atomically write back under `cap` (`O_NOFOLLOW`). -/
def editExactCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (target replacement : Bytes) (replaceAll : Bool := false) :=
  (readFileCapMachine cap.toReadOnly rel).bind fun rRes =>
    PosixMachine.doneOr (A := Except Bytes Nat) <|
      match rRes with
      | .error e => .inl (.error (ascii "EDIT_READ_FAILED: " ++ formatErrno e))
      | .ok content =>
        match replaceExactBytes content target replacement replaceAll with
        | .error msg => .inl (.error msg)
        | .ok (updated, cnt) =>
          .inr <|
            (writeFileAtomicCapMachine cap rel updated).map fun wRes =>
              match wRes with
              | .ok ()   => .ok cnt
              | .error e => .error (ascii "EDIT_WRITE_FAILED: " ++ formatErrno e)

/-- Unlink a file or empty directory under `cap` using `O_NOFOLLOW` parent traversal + `unlinkat`. -/
def unlinkFileCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath) (removeDir : Bool := false) :
    PosixMachine CoreCaps Unit (Except Errno Unit) :=
  let (parents, leaf) := rel.parentAndLeaf
  PosixMachine.ofFree do
    match ← traverseDirSegsFree cap.rawFd false false parents with
    | .error e => return .error e
    | .ok (pFd, ownsP) =>
      let uRes ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some pFd) leaf.bytes removeDir))).toSys hFs
      closeIfOwned pFd ownsP
      match uRes with
      | .ok ()        => return .ok ()
      | .err e        => return .error e
      | .wouldBlock _ => return .error .EAGAIN

/-- Create a nested directory path under `cap` segment-by-segment (`O_DIRECTORY | O_NOFOLLOW`). -/
def mkdirPathCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath) :
    PosixMachine CoreCaps Unit (Except Errno Unit) :=
  PosixMachine.ofFree do
    match ← traverseDirSegsFree cap.rawFd false true rel.segments with
    | .error e => return .error e
    | .ok (dFd, ownsD) =>
      closeIfOwned dFd ownsD
      return .ok ()

private def isDotEntry (name : Bytes) : Bool :=
  name == [dotByte] || name == [dotByte, dotByte]

/-- List directory entries under `(cap, rel?)` using a fresh OFD (`openat(".", O_DIRECTORY)`)
    so `cap`'s directory offset is never disturbed, traversing `rel?` with `O_NOFOLLOW`. -/
def listDirCapMachine (cap : ReadOnlyDirCap) (rel? : ScopedDirPath) :=
  let openAct : FreeSys CoreCaps (Except Errno Fd) := do
    match rel? with
    | none =>
      let flags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile (some cap.rawFd) [dotByte] flags 0)).toSys hFs with
      | .ok fd        => return .ok fd
      | .err e        => return .error e
      | .wouldBlock _ => return .error .EAGAIN
    | some p =>
      match ← traverseDirSegsFree cap.rawFd false false p.segments with
      | .error e        => return .error e
      | .ok (dfd, _)    => return .ok dfd
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Errno (List DirEntry)) <|
      match oRes with
      | .error e => .inl (.error e)
      | .ok dfd =>
        .inr <|
          (loopMach ([] : List DirEntry) fun acc =>
            PosixMachine.ofFree (A := List DirEntry ⊕ List DirEntry) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc.reverse
              | .ok es => return .inl (es.reverse ++ acc)
              | _      => return .inr acc.reverse
          ).bind fun es =>
            PosixMachine.ofFree (A := Except Errno (List DirEntry)) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return .ok (es.filter (fun e => !isDotEntry e.name))

private def isDefaultTextFile (extFilter name : Bytes) : Bool :=
  if extFilter.isEmpty then
    endsWithBytes (ascii ".lean") name ||
    endsWithBytes (ascii ".md") name ||
    endsWithBytes (ascii ".prog") name ||
    endsWithBytes (ascii ".json") name ||
    endsWithBytes (ascii ".conf") name ||
    endsWithBytes (ascii ".txt") name ||
    endsWithBytes (ascii ".c") name ||
    endsWithBytes (ascii ".h") name
  else
    endsWithBytes extFilter name

private def searchFileLinesBytes (dispPath query raw : Bytes) (limit : Nat) : List Bytes :=
  let rec go (lineNo : Nat) (rem : List Bytes) (acc : List Bytes) (cnt : Nat) : List Bytes :=
    if cnt >= limit then acc.reverse
    else
      match rem with
      | [] => acc.reverse
      | l :: ls =>
        if containsSubstrBytes query l then
          let hit := dispPath ++ [58] ++ natToBytes lineNo ++ [58] ++ (l.take 200)
          go (lineNo + 1) ls (hit :: acc) (cnt + 1)
        else
          go (lineNo + 1) ls acc cnt
  go 1 (splitLinesBytes raw) [] 0

private def appendChildPath (dir? : ScopedDirPath) (seg : PathSeg) : ScopedRelPath :=
  match dir? with
  | none   => ScopedRelPath.single seg
  | some p => p.snoc seg

private def formatDispPath (prefixDisp : Bytes) (p : ScopedRelPath) : Bytes :=
  if prefixDisp.isEmpty then p.toBytes else prefixDisp ++ [slashByte] ++ p.toBytes

private def isSkippedSearchDir (name : Bytes) : Bool :=
  name.head? == some dotByte || name == ascii "build"

/-- Zero-fuel recursive substring search strictly confined to `(cap, rel?)`, skipping symlinks
    and hidden directories (`.git`, `.lake`, `.lojita`, `.node`) and reading via `O_NOFOLLOW`. -/
def searchTextCapMachine (cap : ReadOnlyDirCap) (rel? : ScopedDirPath)
    (query extFilter : Bytes) (maxHits : Nat := 50) (prefixDisp : Bytes := []) :=
  let capHits := if maxHits == 0 then 50 else min maxHits 120
  let Item := ScopedDirPath ⊕ ScopedRelPath
  let LoopSt := List Item × List Bytes × Nat × Nat
  loopMach ([Sum.inl rel?], ([] : List Bytes), 0, 0) fun (stack, hits, hCnt, fCnt) =>
    PosixMachine.doneOr (A := LoopSt ⊕ List Bytes) <|
      if hCnt >= capHits || fCnt >= 2000 then
        .inl (.inr hits.reverse)
      else
        match stack with
        | [] => .inl (.inr hits.reverse)
        | (.inl dir?) :: rest =>
          .inr <|
            eitherMach <| .inl <|
              (listDirCapMachine cap dir?).map fun dRes =>
                match dRes with
                | .error _ => Sum.inl (rest, hits, hCnt, fCnt)
                | .ok entries =>
                  let subDirs : List Item := entries.filterMap fun e =>
                    if e.kind == .directory && !isSkippedSearchDir e.name then
                      (PathSeg.ofBytes e.name).map fun s => Sum.inl (some (appendChildPath dir? s))
                    else none
                  let subFiles : List Item := entries.filterMap fun e =>
                    if e.kind == .regular && isDefaultTextFile extFilter e.name then
                      (PathSeg.ofBytes e.name).map fun s => Sum.inr (appendChildPath dir? s)
                    else none
                  Sum.inl (subFiles ++ subDirs ++ rest, hits, hCnt, fCnt)
        | (.inr fileRel) :: rest =>
          .inr <|
            eitherMach <| .inr <|
              (readFileCapMachine cap fileRel).map fun rRes =>
                match rRes with
                | .error _ => Sum.inl (rest, hits, hCnt, fCnt + 1)
                | .ok raw =>
                  let disp := formatDispPath prefixDisp fileRel
                  let found := searchFileLinesBytes disp query raw (capHits - hCnt)
                  Sum.inl (rest, found.reverse ++ hits, hCnt + found.length, fCnt + 1)

/- ## 5. Read-Only Ambient Workspace & Node-View Policy (`PerceptionTools` / `SrcEditTools`) -/

/-- Authorized read-only targets accessible to node perception tools. -/
inductive AllowedReadTarget where
  | rootListing
  | nodeSpec  (rel? : ScopedDirPath)
  | nodeSrc   (rel? : ScopedDirPath)
  | nodeNodes (rel? : ScopedDirPath)
  | ambient   (rootRel : Bytes) (rel? : ScopedDirPath)
  deriving Repr, DecidableEq

private def specBytes : Bytes := [115, 112, 101, 99] -- "spec"
private def srcBytes : Bytes := [115, 114, 99] -- "src"
private def nodesBytes : Bytes := [110, 111, 100, 101, 115] -- "nodes"
private def lojitaCtxBytes : Bytes := [76, 111, 106, 105, 116, 97, 67, 116, 120] -- "LojitaCtx"
private def ownershipBytes : Bytes := [79, 119, 110, 101, 114, 115, 104, 105, 112] -- "Ownership"
private def lojitaKernelBytes : Bytes := [76, 111, 106, 105, 116, 97, 75, 101, 114, 110, 101, 108] -- "LojitaKernel"
private def lojitaSysBytes : Bytes := [76, 111, 106, 105, 116, 97, 83, 121, 115] -- "LojitaSys"
private def dotLakeBytes : Bytes := [46, 108, 97, 107, 101] -- ".lake"
private def packagesBytes : Bytes := [112, 97, 99, 107, 97, 103, 101, 115] -- "packages"
private def mathlibBytes : Bytes := [109, 97, 116, 104, 108, 105, 98] -- "mathlib"
def dotNodeBytes : Bytes := [46, 110, 111, 100, 101] -- ".node"
def dotLojitaBytes : Bytes := [46, 108, 111, 106, 105, 116, 97] -- ".lojita"

private def allowedAmbientRoots : List Bytes :=
  [ lojitaCtxBytes,
    ownershipBytes,
    lojitaKernelBytes,
    lojitaSysBytes ]

private def noHiddenSegs (segs : List PathSeg) : Bool :=
  segs.all (fun s => !s.isHidden)

/-- Pure algebraic resolver enforcing node read-view boundaries:
    - Allows `spec/...`, `src/...` under `$LOJITA_NODE_DIR` (zero hidden segments);
    - Allows `LojitaCtx/...`, `Ownership/...`, `LojitaKernel/...`, `LojitaSys/...`,
      and `.lake/packages/mathlib/...` under `$LOJITA_WORKSPACE` (zero hidden segments after root);
    - Rejects `..`, `.`, leading `/`, NUL bytes, `.node/...`, `.lojita/...`, and arbitrary host paths! -/
def resolveAllowedReadPath (rawPath : Bytes) : Option AllowedReadTarget :=
  if rawPath.isEmpty || rawPath == [dotByte] then
    some .rootListing
  else
    match ScopedRelPath.ofBytes rawPath with
    | none => none
    | some p =>
      let h := p.head.bytes
      let t := p.tail
      if h == specBytes then
        if noHiddenSegs t then some (.nodeSpec (ScopedRelPath.ofSegList t)) else none
      else if h == srcBytes then
        if noHiddenSegs t then some (.nodeSrc (ScopedRelPath.ofSegList t)) else none
      else if h == nodesBytes then
        if noHiddenSegs t then some (.nodeNodes (ScopedRelPath.ofSegList t)) else none
      else if allowedAmbientRoots.contains h then
        if noHiddenSegs t then some (.ambient h (ScopedRelPath.ofSegList t)) else none
      else if h == dotLakeBytes then
        match t with
        | s1 :: s2 :: rest =>
          if s1.bytes == packagesBytes && s2.bytes == mathlibBytes && noHiddenSegs rest then
            some (.ambient (ascii ".lake/packages/mathlib") (ScopedRelPath.ofSegList rest))
          else none
        | _ => none
      else
        none

theorem resolveAllowedReadPath_rejects_abs (rest : Bytes) :
    resolveAllowedReadPath (slashByte :: rest) = none := by
  unfold resolveAllowedReadPath
  have hEmpty : (slashByte :: rest).isEmpty = false := rfl
  have hDot : (slashByte :: rest == [dotByte]) = false := rfl
  simp only [hEmpty, hDot, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [ScopedRelPath.ofBytes_rejects_abs rest]

theorem resolveAllowedReadPath_rejects_dotdot (bs : Bytes)
    (hMem : [dotByte, dotByte] ∈ splitSlashBytes bs)
    (hNeEmpty : bs ≠ []) (hNeDot : bs ≠ [dotByte]) :
    resolveAllowedReadPath bs = none := by
  unfold resolveAllowedReadPath
  have h1 : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hNeEmpty
  have h2 : (bs == [dotByte]) = false := beq_false_of_ne hNeDot
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [ScopedRelPath.ofBytes_rejects_dotdot bs hMem]

private theorem toBytes_ne_empty_and_dot (p : ScopedRelPath)
    (hLen : p.head.bytes.length ≥ 2) :
    p.toBytes.isEmpty = false ∧ (p.toBytes == [dotByte]) = false := by
  unfold ScopedRelPath.toBytes ScopedRelPath.rawSegments ScopedRelPath.segments
  cases hT : p.tail with
  | nil =>
    simp only [List.map, joinSlashBytes]
    cases hB : p.head.bytes with
    | nil => rw [hB] at hLen; simp at hLen
    | cons b1 bs1 =>
      cases bs1 with
      | nil => rw [hB] at hLen; simp at hLen
      | cons b2 bs2 => exact ⟨rfl, beq_false_of_ne (by simp)⟩
  | cons s2 rest =>
    simp only [List.map, joinSlashBytes]
    cases hB : p.head.bytes with
    | nil => rw [hB] at hLen; simp at hLen
    | cons b1 bs1 =>
      cases bs1 with
      | nil => rw [hB] at hLen; simp at hLen
      | cons b2 bs2 => exact ⟨rfl, beq_false_of_ne (by simp)⟩

theorem resolveAllowedReadPath_rejects_node_secret (p : ScopedRelPath)
    (hHead : p.head.bytes = dotNodeBytes) :
    resolveAllowedReadPath p.toBytes = none := by
  have ⟨h1, h2⟩ := toBytes_ne_empty_and_dot p (by rw [hHead]; simp [dotNodeBytes])
  unfold resolveAllowedReadPath
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [ScopedRelPath.ofBytes_toBytes p]
  dsimp only []
  rw [hHead]
  rfl

theorem resolveAllowedReadPath_rejects_lojita_secret (p : ScopedRelPath)
    (hHead : p.head.bytes = dotLojitaBytes) :
    resolveAllowedReadPath p.toBytes = none := by
  have ⟨h1, h2⟩ := toBytes_ne_empty_and_dot p (by rw [hHead]; simp [dotLojitaBytes])
  unfold resolveAllowedReadPath
  simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [ScopedRelPath.ofBytes_toBytes p]
  dsimp only []
  rw [hHead]
  rfl

/-- Open a trusted root directory as a `ReadOnlyDirCap`, run `body`, and close the descriptor on exit. -/
private def withPinnedRoDir {S A : Type} (dirPath : Bytes)
    (body : ReadOnlyDirCap → PosixMachine CoreCaps S (Except Bytes A)) :=
  let openAct : FreeSys CoreCaps (Except Errno Fd) := do
    let flags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none dirPath flags 0)).toSys hFs with
    | .ok fd        => return .ok fd
    | .err e        => return .error e
    | .wouldBlock _ => return .error .EAGAIN
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes A) <|
      match oRes with
      | .error e => .inl (.error (ascii "OPEN_ROOT_DIR_FAILED: " ++ formatErrno e))
      | .ok dfd =>
        .inr <|
          (body ⟨dfd⟩).bind fun out =>
            PosixMachine.ofFree (A := Except Bytes A) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return out

/-- Open a trusted root directory as a `ReadWriteDirCap` (creating it if missing), run `body`, and close on exit. -/
private def withPinnedRwDir {S A : Type} (dirPath : Bytes)
    (body : ReadWriteDirCap → PosixMachine CoreCaps S (Except Bytes A)) :=
  let openAct : FreeSys CoreCaps (Except Errno Fd) := do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none dirPath 0o755))).toSys hFs
    let flags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none dirPath flags 0)).toSys hFs with
    | .ok fd        => return .ok fd
    | .err e        => return .error e
    | .wouldBlock _ => return .error .EAGAIN
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes A) <|
      match oRes with
      | .error e => .inl (.error (ascii "OPEN_RW_ROOT_FAILED: " ++ formatErrno e))
      | .ok dfd =>
        .inr <|
          (body ⟨dfd⟩).bind fun out =>
            PosixMachine.ofFree (A := Except Bytes A) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return out

/-- Format a line slice `[startLine, endLine]` (1-based inclusive; `endLine = 0` caps at 800 lines). -/
def sliceFileLines (raw : Bytes) (startLine endLine : Nat) : Bytes :=
  let lines := splitLinesBytes raw
  let sIdx := if startLine == 0 then 1 else startLine
  let eIdx := if endLine == 0 then sIdx + 799 else endLine
  let rec go (idx : Nat) (rem : List Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => acc.reverse
    | l :: ls =>
      if idx > eIdx then acc.reverse
      else if idx >= sIdx then
        let numbered := natToBytes idx ++ ascii ": " ++ l
        go (idx + 1) ls (numbered :: acc)
      else
        go (idx + 1) ls acc
  joinLinesBytes (go 1 lines [])

/-- Read lines from an allowed node (`spec/`, `src/`) or ambient workspace (`LojitaCtx/`, `Ownership/`,
    `LojitaKernel/`, `LojitaSys/`, `.lake/packages/mathlib/`) file using pinned `DirFd` + `O_NOFOLLOW`. -/
def readAllowedFileMachine (nodeDir workspaceDir rawPath : Bytes)
    (startLine : Nat := 1) (endLine : Nat := 0) :=
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    match resolveAllowedReadPath rawPath with
    | none => .inl (.error (ascii "READ_SCOPE_DENIED: " ++ rawPath))
    | some .rootListing => .inl (.error (ascii "READ_IS_DIRECTORY: root"))
    | some (.nodeSpec none) => .inl (.error (ascii "READ_IS_DIRECTORY: spec"))
    | some (.nodeSrc none) => .inl (.error (ascii "READ_IS_DIRECTORY: src"))
    | some (.nodeNodes none) => .inl (.error (ascii "READ_IS_DIRECTORY: nodes"))
    | some (.ambient r none) => .inl (.error (ascii "READ_IS_DIRECTORY: " ++ r))
    | some (.nodeSpec (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "spec")) fun cap =>
        (readFileCapMachine cap rel).map fun r =>
          match r with
          | .ok bs   => .ok (sliceFileLines bs startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.nodeSrc (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (readFileCapMachine cap rel).map fun r =>
          match r with
          | .ok bs   => .ok (sliceFileLines bs startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.nodeNodes (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "nodes")) fun cap =>
        (readFileCapMachine cap rel).map fun r =>
          match r with
          | .ok bs   => .ok (sliceFileLines bs startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.ambient rootRel (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath workspaceDir rootRel) fun cap =>
        (readFileCapMachine cap rel).map fun r =>
          match r with
          | .ok bs   => .ok (sliceFileLines bs startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)

private def formatDirEntries (entries : List DirEntry) : Bytes :=
  let lines := entries.filterMap fun e =>
    if e.name.head? == some dotByte then none
    else
      let tag :=
        match e.kind with
        | .directory => ascii "[dir]  "
        | .symlink   => ascii "[link] "
        | _          => ascii "[file] "
      some (tag ++ e.name)
  if lines.isEmpty then ascii "(empty)" else joinLinesBytes lines

/-- List an allowed node or ambient workspace directory using pinned `DirFd` + `O_NOFOLLOW`. -/
def listAllowedDirMachine (nodeDir workspaceDir rawPath : Bytes) :=
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    match resolveAllowedReadPath rawPath with
    | none => .inl (.error (ascii "LIST_SCOPE_DENIED: " ++ rawPath))
    | some .rootListing =>
      .inl (.ok (ascii "[dir]  spec\n[dir]  src\n[dir]  LojitaCtx\n[dir]  Ownership\n[dir]  LojitaKernel\n[dir]  LojitaSys\n[dir]  .lake/packages/mathlib"))
    | some (.nodeSpec rel?) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "spec")) fun cap =>
        (listDirCapMachine cap rel?).map fun r =>
          match r with
          | .ok es   => .ok (formatDirEntries es)
          | .error e => .error (ascii "LIST_FAILED: " ++ formatErrno e)
    | some (.nodeSrc rel?) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (listDirCapMachine cap rel?).map fun r =>
          match r with
          | .ok es   => .ok (formatDirEntries es)
          | .error e => .error (ascii "LIST_FAILED: " ++ formatErrno e)
    | some (.nodeNodes rel?) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "nodes")) fun cap =>
        (listDirCapMachine cap rel?).map fun r =>
          match r with
          | .ok es   => .ok (formatDirEntries es)
          | .error e => .error (ascii "LIST_FAILED: " ++ formatErrno e)
    | some (.ambient rootRel rel?) =>
      .inr <| withPinnedRoDir (joinOsPath workspaceDir rootRel) fun cap =>
        (listDirCapMachine cap rel?).map fun r =>
          match r with
          | .ok es   => .ok (formatDirEntries es)
          | .error e => .error (ascii "LIST_FAILED: " ++ formatErrno e)

/-- Search text strictly inside an allowed node or ambient workspace subtree (`O_NOFOLLOW`, hidden dirs blocked). -/
def searchAllowedTextMachine (nodeDir workspaceDir rawPath query extFilter : Bytes)
    (maxHits : Nat := 50) :=
  let effPath := if rawPath.isEmpty || rawPath == [dotByte] then ascii "src" else rawPath
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    if query.isEmpty then
      .inl (.error (ascii "SEARCH_EMPTY_QUERY"))
    else
      match resolveAllowedReadPath effPath with
      | none | some .rootListing =>
        .inl (.error (ascii "SEARCH_SCOPE_DENIED: " ++ effPath))
      | some (.nodeSpec rel?) =>
        .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "spec")) fun cap =>
          (searchTextCapMachine cap rel? query extFilter maxHits (ascii "spec")).map fun hits =>
            .ok (if hits.isEmpty then ascii "(no matches)" else joinLinesBytes hits)
      | some (.nodeSrc rel?) =>
        .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "src")) fun cap =>
          (searchTextCapMachine cap rel? query extFilter maxHits (ascii "src")).map fun hits =>
            .ok (if hits.isEmpty then ascii "(no matches)" else joinLinesBytes hits)
      | some (.nodeNodes rel?) =>
        .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "nodes")) fun cap =>
          (searchTextCapMachine cap rel? query extFilter maxHits (ascii "nodes")).map fun hits =>
            .ok (if hits.isEmpty then ascii "(no matches)" else joinLinesBytes hits)
      | some (.ambient rootRel rel?) =>
        .inr <| withPinnedRoDir (joinOsPath workspaceDir rootRel) fun cap =>
          (searchTextCapMachine cap rel? query extFilter maxHits rootRel).map fun hits =>
            .ok (if hits.isEmpty then ascii "(no matches)" else joinLinesBytes hits)

/-- Parse a `src/`-relative path (accepting either `"Foo.lean"` or `"src/Foo.lean"` while
    rejecting `..`, `.`, leading `/`, NUL, and hidden segments). -/
def parseSrcRelPath (rawRel : Bytes) : Option ScopedRelPath :=
  match ScopedRelPath.ofBytes rawRel with
  | none => none
  | some p =>
    let eff? : Option ScopedRelPath :=
      if p.head.bytes == ascii "src" then
        ScopedRelPath.ofSegList p.tail
      else
        some p
    match eff? with
    | none => none
    | some eff => if eff.hasHiddenSegment then none else some eff

/-- Atomic write strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def writeSrcFileMachine (nodeDir rawRel content : Bytes) :=
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    match parseSrcRelPath rawRel with
    | none => .inl (.error (ascii "SRC_PATH_DENIED: " ++ rawRel))
    | some rel =>
      .inr <| withPinnedRwDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (writeFileAtomicCapMachine cap rel content).map fun r =>
          match r with
          | .ok ()   => .ok (ascii "src/" ++ rel.toBytes)
          | .error e => .error (ascii "WRITE_SRC_FAILED: " ++ formatErrno e)

/-- Exact-match edit strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def editSrcFileMachine (nodeDir rawRel target replacement : Bytes) (replaceAll : Bool := false) :=
  PosixMachine.doneOr (A := Except Bytes (Bytes × Nat)) <|
    match parseSrcRelPath rawRel with
    | none => .inl (.error (ascii "SRC_PATH_DENIED: " ++ rawRel))
    | some rel =>
      .inr <| withPinnedRwDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (editExactCapMachine cap rel target replacement replaceAll).map fun r =>
          match r with
          | .ok cnt  => .ok (ascii "src/" ++ rel.toBytes, cnt)
          | .error e => .error e

/-- Unlink file strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def deleteSrcFileMachine (nodeDir rawRel : Bytes) :=
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    match parseSrcRelPath rawRel with
    | none => .inl (.error (ascii "SRC_PATH_DENIED: " ++ rawRel))
    | some rel =>
      .inr <| withPinnedRwDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (unlinkFileCapMachine cap rel false).map fun r =>
          match r with
          | .ok ()   => .ok (ascii "src/" ++ rel.toBytes)
          | .error e => .error (ascii "DELETE_SRC_FAILED: " ++ formatErrno e)

/- ## 6. Safe `WorkbenchM` Monad & Pure Combinators (Zero Ambient `PolyOp` Exposure) -/

/-- Opaque workbench execution machine (`private mk ::` prevents forging raw `SysOp`s).
    Internally backed by `PosixMachine CoreCaps S A`, unwrapped solely by `HostWrapper`. -/
structure WorkbenchM (S A : Type) where
  private mk ::
  private inner : PosixMachine CoreCaps S A

/-- Trusted host-only unwrapper gated on `PolyOp .acquire` (banned in workbench scripts). -/
def WorkbenchM.toPosixMachine (_gate : PolyOp .acquire) {S A : Type} (m : WorkbenchM S A) :
    PosixMachine CoreCaps S A :=
  m.inner

def wbPure {A : Type} (a : A) : WorkbenchM Unit A :=
  ⟨PosixMachine.ofFree (pure a)⟩

def wbMap {S A B : Type} (m : WorkbenchM S A) (f : A → B) : WorkbenchM S B :=
  ⟨m.inner.map f⟩

def wbBind {S T A B : Type} (m : WorkbenchM S A) (f : A → WorkbenchM T B) :
    WorkbenchM (S ⊕ (A × T)) B :=
  ⟨m.inner.bind (fun a => (f a).inner)⟩

def wbAndThen {S T A B : Type} (m : WorkbenchM S A) (n : WorkbenchM T B) :
    WorkbenchM (S ⊕ T) B :=
  ⟨m.inner.andThen n.inner⟩

def wbDoneOr {S A : Type} : A ⊕ WorkbenchM S A → WorkbenchM (A ⊕ S) A
  | .inl a => ⟨PosixMachine.doneOr (.inl a)⟩
  | .inr m => ⟨PosixMachine.doneOr (.inr m.inner)⟩

def wbEither {S₁ S₂ A : Type} : WorkbenchM S₁ A ⊕ WorkbenchM S₂ A → WorkbenchM (S₁ ⊕ S₂) A
  | .inl m => ⟨eitherMach (.inl m.inner)⟩
  | .inr m => ⟨eitherMach (.inr m.inner)⟩

def wbLoop {S A B : Type} (init : A) (body : A → WorkbenchM S (A ⊕ B)) :
    WorkbenchM (A × S) B :=
  ⟨loopMach init (fun a => (body a).inner)⟩

def wbWriteStdout (bs : Bytes) : WorkbenchM WriteProgress Unit :=
  ⟨(writeAll hIo { fd := 1, remaining := bs }).map fun _ => ()⟩

def wbWriteStderr (bs : Bytes) : WorkbenchM WriteProgress Unit :=
  ⟨(writeAll hIo { fd := 2, remaining := bs }).map fun _ => ()⟩

def wbPrintLine (s : String) : WorkbenchM WriteProgress Unit :=
  wbWriteStdout (ascii s ++ [10])

def wbEprintLine (s : String) : WorkbenchM WriteProgress Unit :=
  wbWriteStderr (ascii s ++ [10])

/-- Workbench-safe pinned-`DirFd` file read on any `ReadOnlyDirCap` (`ws.specCap`, `ws.srcCap.toReadOnly`, `ws.scratchCap.toReadOnly`). -/
def wbReadFile (cap : ReadOnlyDirCap) (rel : ScopedRelPath) :=
  WorkbenchM.mk (readFileCapMachine cap rel)

def wbReadFileRW (cap : ReadWriteDirCap) (rel : ScopedRelPath) :=
  WorkbenchM.mk (readFileCapMachine cap.toReadOnly rel)

/-- Workbench-safe pinned-`DirFd` atomic write (`ReadWriteDirCap` ONLY — cannot accept `ws.specCap`!). -/
def wbWriteFileAtomic (cap : ReadWriteDirCap) (rel : ScopedRelPath) (data : Bytes) :=
  WorkbenchM.mk (writeFileAtomicCapMachine cap rel data)

/-- Workbench-safe pinned-`DirFd` truncate write (`ReadWriteDirCap` ONLY — cannot accept `ws.specCap`!). -/
def wbWriteFileTrunc (cap : ReadWriteDirCap) (rel : ScopedRelPath) (data : Bytes) :=
  WorkbenchM.mk (writeFileTruncCapMachine cap rel data)

/-- Workbench-safe pinned-`DirFd` exact-match edit (`ReadWriteDirCap` ONLY). -/
def wbEditExact (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (target replacement : Bytes) (replaceAll : Bool := false) :=
  WorkbenchM.mk (editExactCapMachine cap rel target replacement replaceAll)

/-- Workbench-safe pinned-`DirFd` unlink (`ReadWriteDirCap` ONLY). -/
def wbUnlinkFile (cap : ReadWriteDirCap) (rel : ScopedRelPath) (removeDir : Bool := false) :=
  WorkbenchM.mk (unlinkFileCapMachine cap rel removeDir)

/-- Workbench-safe pinned-`DirFd` mkdir (`ReadWriteDirCap` ONLY). -/
def wbMkdirPath (cap : ReadWriteDirCap) (rel : ScopedRelPath) :=
  WorkbenchM.mk (mkdirPathCapMachine cap rel)

/-- Workbench-safe pinned-`DirFd` directory listing on `ReadOnlyDirCap`. -/
def wbListDir (cap : ReadOnlyDirCap) (rel? : ScopedDirPath) :=
  WorkbenchM.mk (listDirCapMachine cap rel?)

def wbListDirRW (cap : ReadWriteDirCap) (rel? : ScopedDirPath) :=
  WorkbenchM.mk (listDirCapMachine cap.toReadOnly rel?)

/-- Workbench-safe pinned-`DirFd` recursive text search on `ReadOnlyDirCap`. -/
def wbSearchText (cap : ReadOnlyDirCap) (rel? : ScopedDirPath)
    (query extFilter : Bytes) (maxHits : Nat := 50) :=
  WorkbenchM.mk (searchTextCapMachine cap rel? query extFilter maxHits)

def wbSearchTextRW (cap : ReadWriteDirCap) (rel? : ScopedDirPath)
    (query extFilter : Bytes) (maxHits : Nat := 50) :=
  WorkbenchM.mk (searchTextCapMachine cap.toReadOnly rel? query extFilter maxHits)

end LojitaSys.Scope.ScopedFs
