import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.WireFunctor
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath

namespace LojitaSys.Scope.ScopedFs
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Scope.ScopedPath

/- ## 1. Capability Witnesses & Zero-Fuel Machine Combinators -/

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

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

/-- Trusted host-injected runtime environment carried privately inside `ScopedWorkspace`
    (never inspectable or forgeable by user workbench code). -/
structure ScopedHostEnv where
  nodeDir         : Bytes := []
  workspaceDir    : Bytes := []
  kernelSock      : Bytes := []
  casDir          : Bytes := []
  roleId          : Bytes := []
  taskKey         : Bytes := []
  worldPreludes   : List Bytes := []
  checkpointSock  : Bytes := []
  checkpointKey   : Bytes := []
  sharedEndpoints : List (Bytes × Bytes) := []
  mountedTools    : List (Bytes × Bytes) := []
  deriving Repr, DecidableEq, Inhabited

/-- Opaque node workspace handed to a workbench script by `HostWrapper`:
    - `specCap`: strictly read-only pinned `DirFd` for `$LOJITA_NODE_DIR/spec`;
    - `srcCap`: read-write pinned `DirFd` for `$LOJITA_NODE_DIR/src`;
    - `scratchCap`: read-write pinned `DirFd` for `$LOJITA_NODE_DIR/.node/scratch`;
    - `hostEnv`: private host-injected channels (`lojita-kerneld`, parent `SharedCtx` endpoints, mounted tools). -/
structure ScopedWorkspace where
  private mk ::
  specCap         : ReadOnlyDirCap
  srcCap          : ReadWriteDirCap
  scratchCap      : ReadWriteDirCap
  private hostEnv : ScopedHostEnv := {}

/-- Trusted host-only constructor for `ReadOnlyDirCap`, gated on `PolyOp .acquire`
    (which `WorkbenchTriage` strictly forbids in workbench scripts). -/
def ReadOnlyDirCap.mintTrusted (_gate : PolyOp .acquire) (fd : Fd) : ReadOnlyDirCap :=
  ⟨fd⟩

/-- Trusted host-only constructor for `ReadWriteDirCap`, gated on `PolyOp .acquire`. -/
def ReadWriteDirCap.mintTrusted (_gate : PolyOp .acquire) (fd : Fd) : ReadWriteDirCap :=
  ⟨fd⟩

/-- Trusted host-only constructor for `ScopedWorkspace`, gated on `PolyOp .acquire`. -/
def ScopedWorkspace.mintTrusted (_gate : PolyOp .acquire)
    (specCap : ReadOnlyDirCap) (srcCap scratchCap : ReadWriteDirCap)
    (hostEnv : ScopedHostEnv := {}) : ScopedWorkspace :=
  ⟨specCap, srcCap, scratchCap, hostEnv⟩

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

private def baToBytesLinear (ba : ByteArray) : Bytes :=
  let rec go : Nat → Bytes → Bytes
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < ba.size then go k (ba[k] :: acc)
      else go k acc
  go ba.size []

/-- Linear $O(N)$ `ByteArray` chunk reader from an open `Fd` (zero `BufReader.ingest` list cloning). -/
def readFdAllMachineBA (fd : Fd) :=
  loopMach ByteArray.empty fun acc =>
    PosixMachine.doneOr (A := ByteArray ⊕ Except Errno ByteArray) <|
      .inr <|
        let readAct : FreeSys CoreCaps (Ret ByteArray) :=
          FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
        (PosixMachine.ofFree readAct).map fun rRes =>
          match rRes with
          | .err .EINTR   => Sum.inl acc
          | .err e        => Sum.inr (.error e)
          | .wouldBlock _ => Sum.inr (.error .EAGAIN)
          | .ok chunk     =>
            if chunk.size == 0 then Sum.inr (.ok acc)
            else Sum.inl (acc ++ chunk)

/-- Linear $O(N)$ `ByteArray` offset writer to an open `Fd` (zero `List UInt8` re-packing). -/
def writeFdAllMachineBA (fd : Fd) (payload : ByteArray) :=
  loopMach (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= payload.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then payload else payload.extract off payload.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun rRes =>
            match rRes with
            | .err .EINTR   => Sum.inl off
            | .err e        => Sum.inr (.error e)
            | .wouldBlock _ => Sum.inr (.error .EAGAIN)
            | .ok n         => if n == 0 then Sum.inr (.error .EIO) else Sum.inl (off + n)

/-- Read an entire regular file under `cap` into a contiguous `ByteArray` (`O_NOFOLLOW | O_CLOEXEC`). -/
def readFileCapMachineBA (cap : ReadOnlyDirCap) (rel : ScopedRelPath) :=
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
    PosixMachine.doneOr (A := Except Errno ByteArray) <|
      match oRes with
      | .error e => .inl (.error e)
      | .ok fd =>
        .inr <|
          (readFdAllMachineBA fd).bind fun rRes =>
            PosixMachine.ofFree (A := Except Errno ByteArray) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              return rRes

/-- Read an entire regular file under `cap` following `rel` segment-by-segment with `O_NOFOLLOW | O_CLOEXEC`. -/
def readFileCapMachine (cap : ReadOnlyDirCap) (rel : ScopedRelPath) :=
  (readFileCapMachineBA cap rel).map fun r => r.map baToBytesLinear

/-- Truncate-write a contiguous `ByteArray` under `cap` (`O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC`). -/
def writeFileTruncCapMachineBA (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : ByteArray) (mode : FileMode := 0o644) :=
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
          (writeFdAllMachineBA fd data).bind fun wRes =>
            PosixMachine.ofFree (A := Except Errno Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              return wRes

/-- Truncate-write a file under `cap` (`O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC`),
    auto-creating missing parent subdirectories safely without following symlinks. -/
def writeFileTruncCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : Bytes) (mode : FileMode := 0o644) :=
  writeFileTruncCapMachineBA cap rel data.toByteArray mode

private def scopedTmpName (n : Nat) : Bytes :=
  ascii (".lojita-scoped-tmp-" ++ toString n)

private inductive ScopedAtomicState where
  | openParent
  | create (parent : Fd) (ownsParent : Bool) (n : Nat)
  | writing (parent : Fd) (ownsParent : Bool) (tmpName : Bytes) (fd : Fd) (off : Nat)
  | finish (res : Except Errno Unit)

/-- Atomic contiguous `ByteArray` write under `cap` (zero `List UInt8` slicing per write chunk):
    1. Walks intermediate directories with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`;
    2. Rejects any existing symlink at `leaf` via `fstatat(..., follow := false)` (`ELOOP`);
    3. Creates an exclusive sibling temp file with `O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`;
    4. Writes all bytes via offset cursor, closes temp file, and atomically `renameat2`s onto `leaf`. -/
def writeFileAtomicCapMachineBA (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : ByteArray) (mode : FileMode := 0o644) :
    PosixMachine CoreCaps ScopedAtomicState (Except Errno Unit) :=
  let (parents, leaf) := rel.parentAndLeaf
  let doneWithParent (pFd : Fd) (ownsP : Bool) (r : Except Errno Unit) :
      FreeSys CoreCaps (Sum ScopedAtomicState (Except Errno Unit)) := do
    closeIfOwned pFd ownsP
    return .inr r
  let finishWrite (pFd : Fd) (ownsP : Bool) (tmpName : Bytes) (fd : Fd) (r : Ret Unit) :
      FreeSys CoreCaps (Sum ScopedAtomicState (Except Errno Unit)) := do
    let cRes ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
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
        | .ok fd        => return .inl (.writing pFd ownsP tName fd 0)
        | .err .EEXIST  => return .inl (.create pFd ownsP (i + 1))
        | .err e        => doneWithParent pFd ownsP (.error e)
        | .wouldBlock _ => doneWithParent pFd ownsP (.error .EAGAIN)
      | .writing pFd ownsP tName fd off =>
        if off >= data.size then
          finishWrite pFd ownsP tName fd (.ok ())
        else do
          let slice := if off == 0 then data else data.extract off data.size
          let res : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
          match res with
          | .ok n =>
            if n == 0 then finishWrite pFd ownsP tName fd (.err .EIO)
            else return .inl (.writing pFd ownsP tName fd (off + n))
          | .err .EINTR   => return .inl (.writing pFd ownsP tName fd off)
          | .err e        => finishWrite pFd ownsP tName fd (.err e)
          | .wouldBlock _ => finishWrite pFd ownsP tName fd (.err .EAGAIN) }

def writeFileAtomicCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (data : Bytes) (mode : FileMode := 0o644) :
    PosixMachine CoreCaps ScopedAtomicState (Except Errno Unit) :=
  writeFileAtomicCapMachineBA cap rel data.toByteArray mode

private def eqSliceBA (ba : ByteArray) (pos : Nat) (needle : ByteArray) : Bool :=
  if pos + needle.size > ba.size then false
  else
    let rec go (k : Nat) : Bool :=
      if h : k < needle.size then
        if hB : pos + k < ba.size then
          if ba[pos + k] == needle[k] then go (k + 1) else false
        else false
      else true
    termination_by needle.size - k
    go 0

def replaceExactBA (content target replacement : ByteArray) (replaceAll : Bool := false) :
    Except Bytes (ByteArray × Nat) :=
  if hEmpty : target.size = 0 then .error (ascii "EDIT_EMPTY_TARGET")
  else
    let rec go (pos spanStart : Nat) (acc : ByteArray) (cnt : Nat) : ByteArray × Nat :=
      if h : pos < content.size then
        if eqSliceBA content pos target then
          let acc1 := (if spanStart < pos then acc ++ content.extract spanStart pos else acc) ++ replacement
          let next := pos + max 1 target.size
          go next next acc1 (cnt + 1)
        else
          go (pos + 1) spanStart acc cnt
      else
        let finalAcc := if spanStart < content.size then acc ++ content.extract spanStart content.size else acc
        (finalAcc, cnt)
    termination_by content.size - pos
    decreasing_by
      all_goals (simp_wf; omega)
    let (out, cnt) := go 0 0 (ByteArray.emptyWithCapacity content.size) 0
    if cnt == 0 then
      .error (ascii "EDIT_TARGET_NOT_FOUND")
    else if !replaceAll && cnt > 1 then
      .error (ascii "EDIT_TARGET_AMBIGUOUS (" ++ natToBytes cnt ++ ascii " matches)")
    else
      .ok (out, cnt)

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

/-- Read, perform exact text replacement in `ByteArray`, and atomically write back under `cap` (`O_NOFOLLOW`). -/
def editExactCapMachineBA (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (target replacement : ByteArray) (replaceAll : Bool := false) :=
  (readFileCapMachineBA cap.toReadOnly rel).bind fun rRes =>
    PosixMachine.doneOr (A := Except Bytes Nat) <|
      match rRes with
      | .error e => .inl (.error (ascii "EDIT_READ_FAILED: " ++ formatErrno e))
      | .ok content =>
        match replaceExactBA content target replacement replaceAll with
        | .error msg => .inl (.error msg)
        | .ok (updated, cnt) =>
          .inr <|
            (writeFileAtomicCapMachineBA cap rel updated).map fun wRes =>
              match wRes with
              | .ok ()   => .ok cnt
              | .error e => .error (ascii "EDIT_WRITE_FAILED: " ++ formatErrno e)

/-- Read, perform exact text replacement, and atomically write back under `cap` (`O_NOFOLLOW`). -/
def editExactCapMachine (cap : ReadWriteDirCap) (rel : ScopedRelPath)
    (target replacement : Bytes) (replaceAll : Bool := false) :=
  editExactCapMachineBA cap rel target.toByteArray replacement.toByteArray replaceAll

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

private def findNlBA (ba : ByteArray) (pos : Nat) : Nat :=
  if h : pos < ba.size then
    if ba[pos] == 10 then pos else findNlBA ba (pos + 1)
  else ba.size
termination_by ba.size - pos

private def containsSubstrRangeBA (ba : ByteArray) (start stop : Nat) (needle : ByteArray) : Bool :=
  if needle.size == 0 then true
  else
    let rec go (p : Nat) : Bool :=
      if hLim : p + max 1 needle.size ≤ stop then
        if eqSliceBA ba p needle then true
        else go (p + 1)
      else false
    termination_by (stop + 1) - p
    decreasing_by
      simp_wf; omega
    go start

private def searchFileLinesBA (dispPath : Bytes) (queryBA raw : ByteArray) (limit : Nat) : List Bytes :=
  let rec go (fuel pos lineNo : Nat) (acc : List Bytes) (cnt : Nat) : List Bytes :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      if cnt >= limit then acc.reverse
      else
        let nl := findNlBA raw pos
        let (acc1, cnt1) :=
          if containsSubstrRangeBA raw pos nl queryBA then
            let snippetEnd := min nl (pos + 200)
            let hit := dispPath ++ [58] ++ natToBytes lineNo ++ [58] ++
                       baToBytesLinear (raw.extract pos snippetEnd)
            (hit :: acc, cnt + 1)
          else (acc, cnt)
        if nl < raw.size then
          go fuel' (nl + 1) (lineNo + 1) acc1 cnt1
        else
          acc1.reverse
  go (raw.size + 2) 0 1 [] 0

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
              let queryBA := query.toByteArray
              (readFileCapMachineBA cap fileRel).map fun rRes =>
                match rRes with
                | .error _ => Sum.inl (rest, hits, hCnt, fCnt + 1)
                | .ok raw =>
                  let disp := formatDispPath prefixDisp fileRel
                  let found := searchFileLinesBA disp queryBA raw (capHits - hCnt)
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

/-- Format a line slice `[startLine, endLine]` into a contiguous `ByteArray` (zero `List UInt8`). -/
def sliceFileLinesBA (raw : ByteArray) (startLine endLine : Nat) : ByteArray :=
  let sIdx := if startLine == 0 then 1 else startLine
  let eIdx := if endLine == 0 then sIdx + 799 else endLine
  let rec go (fuel pos lineNo : Nat) (acc : ByteArray) (hasAny : Bool) : ByteArray :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if lineNo > eIdx then acc
      else
        let nl := findNlBA raw pos
        let acc1 :=
          if lineNo >= sIdx then
            let pfx := (if hasAny then "\n" else "") ++ toString lineNo ++ ": "
            (acc ++ pfx.toUTF8) ++ raw.extract pos nl
          else acc
        let hasAny1 := hasAny || (lineNo >= sIdx)
        if nl < raw.size then
          go fuel' (nl + 1) (lineNo + 1) acc1 hasAny1
        else
          acc1
  go (raw.size + 2) 0 1 ByteArray.empty false

/-- Format a line slice `[startLine, endLine]` (1-based inclusive; `endLine = 0` caps at 800 lines). -/
def sliceFileLines (raw : Bytes) (startLine endLine : Nat) : Bytes :=
  baToBytesLinear (sliceFileLinesBA raw.toByteArray startLine endLine)

/-- Read lines from an allowed node (`spec/`, `src/`) or ambient workspace (`LojitaCtx/`, `Ownership/`,
    `LojitaKernel/`, `LojitaSys/`, `.lake/packages/mathlib/`) file into a contiguous `ByteArray`
    using pinned `DirFd` + `O_NOFOLLOW` (zero `List UInt8` allocations). -/
def readAllowedFileMachineBA (nodeDir workspaceDir rawPath : Bytes)
    (startLine : Nat := 1) (endLine : Nat := 0) :=
  PosixMachine.doneOr (A := Except Bytes ByteArray) <|
    match resolveAllowedReadPath rawPath with
    | none => .inl (.error (ascii "READ_SCOPE_DENIED: " ++ rawPath))
    | some .rootListing => .inl (.error (ascii "READ_IS_DIRECTORY: root"))
    | some (.nodeSpec none) => .inl (.error (ascii "READ_IS_DIRECTORY: spec"))
    | some (.nodeSrc none) => .inl (.error (ascii "READ_IS_DIRECTORY: src"))
    | some (.nodeNodes none) => .inl (.error (ascii "READ_IS_DIRECTORY: nodes"))
    | some (.ambient r none) => .inl (.error (ascii "READ_IS_DIRECTORY: " ++ r))
    | some (.nodeSpec (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "spec")) fun cap =>
        (readFileCapMachineBA cap rel).map fun r =>
          match r with
          | .ok ba   => .ok (sliceFileLinesBA ba startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.nodeSrc (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (readFileCapMachineBA cap rel).map fun r =>
          match r with
          | .ok ba   => .ok (sliceFileLinesBA ba startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.nodeNodes (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath nodeDir (ascii "nodes")) fun cap =>
        (readFileCapMachineBA cap rel).map fun r =>
          match r with
          | .ok ba   => .ok (sliceFileLinesBA ba startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)
    | some (.ambient rootRel (some rel)) =>
      .inr <| withPinnedRoDir (joinOsPath workspaceDir rootRel) fun cap =>
        (readFileCapMachineBA cap rel).map fun r =>
          match r with
          | .ok ba   => .ok (sliceFileLinesBA ba startLine endLine)
          | .error e => .error (ascii "READ_FAILED: " ++ formatErrno e)

/-- Read lines from an allowed node (`spec/`, `src/`) or ambient workspace (`LojitaCtx/`, `Ownership/`,
    `LojitaKernel/`, `LojitaSys/`, `.lake/packages/mathlib/`) file using pinned `DirFd` + `O_NOFOLLOW`. -/
def readAllowedFileMachine (nodeDir workspaceDir rawPath : Bytes)
    (startLine : Nat := 1) (endLine : Nat := 0) :=
  (readAllowedFileMachineBA nodeDir workspaceDir rawPath startLine endLine).map fun r =>
    r.map baToBytesLinear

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

/-- Atomic contiguous `ByteArray` write strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def writeSrcFileMachineBA (nodeDir rawRel : Bytes) (content : ByteArray) :=
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    match parseSrcRelPath rawRel with
    | none => .inl (.error (ascii "SRC_PATH_DENIED: " ++ rawRel))
    | some rel =>
      .inr <| withPinnedRwDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (writeFileAtomicCapMachineBA cap rel content).map fun r =>
          match r with
          | .ok ()   => .ok (ascii "src/" ++ rel.toBytes)
          | .error e => .error (ascii "WRITE_SRC_FAILED: " ++ formatErrno e)

/-- Atomic write strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def writeSrcFileMachine (nodeDir rawRel content : Bytes) :=
  writeSrcFileMachineBA nodeDir rawRel content.toByteArray

/-- Exact-match `ByteArray` edit strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def editSrcFileMachineBA (nodeDir rawRel : Bytes) (target replacement : ByteArray)
    (replaceAll : Bool := false) :=
  PosixMachine.doneOr (A := Except Bytes (Bytes × Nat)) <|
    match parseSrcRelPath rawRel with
    | none => .inl (.error (ascii "SRC_PATH_DENIED: " ++ rawRel))
    | some rel =>
      .inr <| withPinnedRwDir (joinOsPath nodeDir (ascii "src")) fun cap =>
        (editExactCapMachineBA cap rel target replacement replaceAll).map fun r =>
          match r with
          | .ok cnt  => .ok (ascii "src/" ++ rel.toBytes, cnt)
          | .error e => .error e

/-- Exact-match edit strictly pinned to `$LOJITA_NODE_DIR/src/<rel>` (`O_NOFOLLOW`). -/
def editSrcFileMachine (nodeDir rawRel target replacement : Bytes) (replaceAll : Bool := false) :=
  editSrcFileMachineBA nodeDir rawRel target.toByteArray replacement.toByteArray replaceAll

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

/- ## 7. Controlled Child Meta-Layer Capabilities (Ambient Read, `lojita-kerneld`, `SharedCtx`, Mounted Tools) -/

/-- Read lines from any allowed node (`spec/...`, `src/...`) or ambient workspace (`LojitaCtx/...`,
    `Ownership/...`, `LojitaKernel/...`, `LojitaSys/...`, `.lake/packages/mathlib/...`) path using
    pinned `DirFd` + `O_NOFOLLOW` (rejects `.node`, `.lojita`, `..`, and absolute paths). -/
def wbReadAllowed (ws : ScopedWorkspace) (relPath : String)
    (startLine : Nat := 1) (endLine : Nat := 0) :=
  WorkbenchM.mk (readAllowedFileMachine ws.hostEnv.nodeDir ws.hostEnv.workspaceDir (ascii relPath) startLine endLine)

/-- List entries in any allowed node or ambient workspace directory (`""` lists allowed roots). -/
def wbListAllowed (ws : ScopedWorkspace) (relPath : String := "") :=
  WorkbenchM.mk (listAllowedDirMachine ws.hostEnv.nodeDir ws.hostEnv.workspaceDir (ascii relPath))

/-- Search substring matches across any allowed node or ambient workspace subtree (`O_NOFOLLOW`). -/
def wbSearchAllowed (ws : ScopedWorkspace) (relPath query : String)
    (extFilter : String := "") (maxHits : Nat := 50) :=
  WorkbenchM.mk (searchAllowedTextMachine ws.hostEnv.nodeDir ws.hostEnv.workspaceDir
    (ascii relPath) (ascii query) (ascii extFilter) maxHits)

private def dedupBytesWb (xs : List Bytes) : List Bytes :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

private def isWsWb (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

private def isModCharWb (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  (b >= 48 && b <= 57) || b == 95 || b == 46 || b == 39

private def trimLeftWb : Bytes → Bytes
  | [] => []
  | b :: bs => if isWsWb b then trimLeftWb bs else b :: bs

private def parseLeadingImportsWb (src : Bytes) : List Bytes :=
  let rec collectMods (fuel : Nat) (cur : Bytes) (acc : List Bytes) : List Bytes :=
    match fuel with
    | 0 => acc.reverse
    | n + 1 =>
      let s := trimLeftWb cur
      match s with
      | [] => acc.reverse
      | 45 :: 45 :: _ => acc.reverse
      | 47 :: 45 :: _ => acc.reverse
      | _ =>
        let tok := s.takeWhile isModCharWb
        if tok.isEmpty then acc.reverse
        else collectMods n (s.drop tok.length) (tok :: acc)
  let rec go (fuel : Nat) (lines : List Bytes) (acc : List Bytes) : List Bytes :=
    match fuel, lines with
    | 0, _ => dedupBytesWb acc.reverse
    | _, [] => dedupBytesWb acc.reverse
    | n + 1, ln :: rest =>
      let s := trimLeftWb ln
      if s.isEmpty || hasPrefixBytes (ascii "--") s then
        go n rest acc
      else if hasPrefixBytes (ascii "import ") s || hasPrefixBytes (ascii "import\t") s then
        let mods := collectMods 32 (s.drop 7) []
        go n rest (mods.reverse ++ acc)
      else if hasPrefixBytes (ascii "public import ") s then
        let mods := collectMods 32 (s.drop 14) []
        go n rest (mods.reverse ++ acc)
      else if hasPrefixBytes (ascii "namespace ") s || hasPrefixBytes (ascii "section ") s ||
              hasPrefixBytes (ascii "open ") s || hasPrefixBytes (ascii "def ") s ||
              hasPrefixBytes (ascii "abbrev ") s || hasPrefixBytes (ascii "theorem ") s ||
              hasPrefixBytes (ascii "structure ") s || hasPrefixBytes (ascii "inductive ") s ||
              hasPrefixBytes (ascii "class ") s || hasPrefixBytes (ascii "instance ") s ||
              hasPrefixBytes (ascii "private ") s || hasPrefixBytes (ascii "protected ") s then
        dedupBytesWb acc.reverse
      else
        go n rest acc
  go 200 (splitLinesBytes src) []

private def isAmbientImportRootWb (modName : Bytes) : Bool :=
  let root := modName.takeWhile (fun b => b != 46)
  root == ascii "LojitaCtx" || root == ascii "Init" || root == ascii "Std" ||
  root == ascii "Batteries" || root == ascii "Mathlib" || root == ascii "Lean" ||
  root == ascii "Lake" || root == ascii "Aesop" || root == ascii "Qq" ||
  root == ascii "Plausible" || root == ascii "ProofWidgets" ||
  root == ascii "ImportGraph" || root == ascii "Cli"

private def modNameToRelLeanWb (modName : Bytes) : Bytes :=
  modName.map (fun b => if b == 46 then slashByte else b) ++ ascii ".lean"

private def readRawPathWbMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (readFdAllMachineBA fd).bind fun rRes =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok ba => return .ok (baToBytesLinear (ba.extract 0 (min ba.size 1048576)))
              | _      => return .error (ascii "WB_READ_FAILED: " ++ path)
      | _ => .inl (.error (ascii "WB_OPEN_FAILED: " ++ path))

private def resolveAllowedLeanTargetWbFree (env : ScopedHostEnv) (rawPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  match resolveAllowedReadPath rawPath with
  | some (.nodeSrc (some rel)) =>
    return .ok (joinOsPath (joinOsPath env.nodeDir (ascii "src")) rel.toBytes)
  | some (.nodeSpec (some rel)) =>
    return .ok (joinOsPath (joinOsPath env.nodeDir (ascii "spec")) rel.toBytes)
  | some (.ambient rootRel (some rel)) =>
    return .ok (joinOsPath (joinOsPath env.workspaceDir rootRel) rel.toBytes)
  | _ =>
    return .error (ascii "WB_REFEREE_SCOPE_DENIED: " ++ rawPath)

private def resolveAllowedListWbFree (env : ScopedHostEnv) :
    List Bytes → FreeSys CoreCaps (Except Bytes (List Bytes))
  | [] => return .ok []
  | p :: ps => do
    match ← resolveAllowedLeanTargetWbFree env p with
    | .error e => return .error e
    | .ok absP =>
      match ← resolveAllowedListWbFree env ps with
      | .error e => return .error e
      | .ok rest => return .ok (absP :: rest)

private def resolveModPathWbFree (env : ScopedHostEnv) (modName : Bytes) :
    FreeSys CoreCaps (Option Bytes) := do
  let rel := modNameToRelLeanWb modName
  let candSrc := joinOsPath (joinOsPath env.nodeDir (ascii "src")) rel
  match ← FreeSys.call (PolyOp.getAttr (.access none candSrc 4 false)).toSys hFs with
  | .ok () => return some candSrc
  | _ =>
    let candSpec := joinOsPath (joinOsPath env.nodeDir (ascii "spec")) rel
    match ← FreeSys.call (PolyOp.getAttr (.access none candSpec 4 false)).toSys hFs with
    | .ok () => return some candSpec
    | _ =>
      let root := modName.takeWhile (fun b => b != 46)
      if root == ascii "Ownership" || root == ascii "LojitaKernel" || root == ascii "LojitaSys" then
        let candWs := joinOsPath env.workspaceDir rel
        match ← FreeSys.call (PolyOp.getAttr (.access none candWs 4 false)).toSys hFs with
        | .ok () => return some candWs
        | _      => return none
      else
        return none

private def resolveModPathListWbFree (env : ScopedHostEnv) :
    List Bytes → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | m :: ms => do
    let h? ← resolveModPathWbFree env m
    let tl ← resolveModPathListWbFree env ms
    return match h? with | some p => p :: tl | none => tl

private def resolveAutoDepsWbMachine (env : ScopedHostEnv) (mainAbs : Bytes) (extraAbs : List Bytes) :=
  let preludeAbs := env.worldPreludes.map fun p =>
    if p.head? == some slashByte then p else joinOsPath env.workspaceDir p
  (readRawPathWbMachine mainAbs).bind fun rMain =>
    PosixMachine.doneOr (A := List Bytes) <|
      match rMain with
      | .error _ => .inl ((dedupBytesWb (preludeAbs ++ extraAbs)).filter (fun p => p != mainAbs))
      | .ok mainSrc =>
        let rootImps := (parseLeadingImportsWb mainSrc).filter (fun m => !isAmbientImportRootWb m)
        .inr <|
          (PosixMachine.ofFree (resolveModPathListWbFree env rootImps)).bind fun initPaths =>
            let initStack := initPaths.map (fun p => (p, false))
            let State := List (Bytes × Bool) × List Bytes × List Bytes × List Bytes
            (loopMach (initStack, ([] : List Bytes), ([] : List Bytes), ([] : List Bytes)) fun
                (stack, inProg, visited, acc) =>
              PosixMachine.doneOr (A := State ⊕ List Bytes) <|
                match stack with
                | [] => .inl (.inr acc.reverse)
                | (path, true) :: rest =>
                  let nextAcc := if acc.contains path then acc else path :: acc
                  let nextVis := if visited.contains path then visited else path :: visited
                  let nextInP := inProg.filter (fun p => p != path)
                  .inl (.inl (rest, nextInP, nextVis, nextAcc))
                | (path, false) :: rest =>
                  if visited.contains path || inProg.contains path then
                    .inl (.inl (rest, inProg, visited, acc))
                  else
                    .inr <|
                      (readRawPathWbMachine path).bind fun rDep =>
                        PosixMachine.doneOr (A := State ⊕ List Bytes) <|
                          match rDep with
                          | .error _ => .inl (.inl (rest, inProg, path :: visited, acc))
                          | .ok depSrc =>
                            let imps := (parseLeadingImportsWb depSrc).filter (fun m => !isAmbientImportRootWb m)
                            .inr <|
                              (PosixMachine.ofFree (resolveModPathListWbFree env imps)).map fun cps =>
                                .inl (cps.map (fun cp => (cp, false)) ++ (path, true) :: rest,
                                      path :: inProg, visited, acc)
            ).map fun autoList =>
              (dedupBytesWb (preludeAbs ++ autoList ++ extraAbs)).filter (fun p => p != mainAbs)

private def loadModRefsWbMachine (paths : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  loopMach (paths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readRawPathWbMachine p).map fun r =>
            match r with
            | .ok bs   => Sum.inl (ps, ModRef.inline bs :: acc)
            | .error e => Sum.inr (.error e)

private abbrev WbOracleState (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def wbVerifyModMachine (env : ScopedHostEnv) (relFile : Bytes) (extraRaws : List Bytes) :=
  PosixMachine.doneOr (A := Except Bytes ModSeal) <|
    if env.kernelSock.isEmpty then
      .inl (.error (ascii "WB_KERNELD_UNMOUNTED"))
    else
      .inr <|
        (PosixMachine.ofFree (A := Except Bytes (Bytes × List Bytes)) do
          match ← resolveAllowedLeanTargetWbFree env relFile with
          | .error e => return .error e
          | .ok mainAbs =>
            match ← resolveAllowedListWbFree env extraRaws with
            | .error e => return .error e
            | .ok extraAbs => return .ok (mainAbs, extraAbs)
        ).bind fun pRes =>
          PosixMachine.doneOr (A := Except Bytes ModSeal) <|
            match pRes with
            | .error e => .inl (.error e)
            | .ok (mainAbs, extraAbs) =>
              .inr <|
                (resolveAutoDepsWbMachine env mainAbs extraAbs).bind fun depPaths =>
                  (loadModRefsWbMachine depPaths).bind fun dRes =>
                    PosixMachine.doneOr (A := Except Bytes ModSeal) <|
                      match dRes with
                      | .error e => .inl (.error e)
                      | .ok depMods =>
                        .inr <|
                          (readRawPathWbMachine mainAbs).bind fun mRes =>
                            PosixMachine.doneOr (A := Except Bytes ModSeal) <|
                              match mRes with
                              | .error e => .inl (.error e)
                              | .ok mainBytes =>
                                let callM : PosixMachine CoreCaps (WbOracleState .modSeal) (Except Bytes ModSeal) :=
                                  (runOverUnixOracle hIo hNet env.kernelSock (.checkModule depMods (.inline mainBytes))).map fun
                                    | .ok (.ok ms)   => Except.ok ms
                                    | .ok (.error e) => Except.error e
                                    | .error e       => Except.error e
                                .inr callM

private def wbEvalClosedMachine (env : ScopedHostEnv) (relFile declName : Bytes) (extraRaws : List Bytes) :=
  PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
    if env.kernelSock.isEmpty then
      .inl (.error (ascii "WB_KERNELD_UNMOUNTED"))
    else if declName.isEmpty then
      .inl (.error (ascii "WB_EMPTY_DECL_NAME"))
    else
      .inr <|
        (PosixMachine.ofFree (A := Except Bytes (Bytes × List Bytes)) do
          match ← resolveAllowedLeanTargetWbFree env relFile with
          | .error e => return .error e
          | .ok mainAbs =>
            match ← resolveAllowedListWbFree env extraRaws with
            | .error e => return .error e
            | .ok extraAbs => return .ok (mainAbs, extraAbs)
        ).bind fun pRes =>
          PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
            match pRes with
            | .error e => .inl (.error e)
            | .ok (mainAbs, extraAbs) =>
              .inr <|
                (resolveAutoDepsWbMachine env mainAbs extraAbs).bind fun depPaths =>
                  (loadModRefsWbMachine depPaths).bind fun dRes =>
                    PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
                      match dRes with
                      | .error e => .inl (.error e)
                      | .ok depMods =>
                        .inr <|
                          (readRawPathWbMachine mainAbs).bind fun mRes =>
                            PosixMachine.doneOr (A := Except Bytes FastEvalResult) <|
                              match mRes with
                              | .error e => .inl (.error e)
                              | .ok mainBytes =>
                                let callM : PosixMachine CoreCaps (WbOracleState .fastEval) (Except Bytes FastEvalResult) :=
                                  (runOverUnixOracle hIo hNet env.kernelSock (.evalFast depMods (.inline mainBytes) declName)).map fun
                                    | .ok (.ok fe)   => Except.ok fe
                                    | .ok (.error e) => Except.error e
                                    | .error e       => Except.error e
                                .inr callM

/-- Verify a node/workspace Lean 4 module (`src/*.lean` or `spec/*.lean`) via host-bound `lojita-kerneld`
    with automatic topological local `import` dependency resolution -> `Except Bytes ModSeal`. -/
def wbVerifyMod (ws : ScopedWorkspace) (relFile : String) (extraDeps : List String := []) :=
  WorkbenchM.mk (wbVerifyModMachine ws.hostEnv (ascii relFile) (extraDeps.map ascii))

/-- Evaluate a closed pure Lean 4 declaration via host-bound `lojita-kerneld evalFast`
    with automatic topological local `import` dependency resolution -> `Except Bytes FastEvalResult`. -/
def wbEvalClosed (ws : ScopedWorkspace) (relFile declName : String) (extraDeps : List String := []) :=
  WorkbenchM.mk (wbEvalClosedMachine ws.hostEnv (ascii relFile) (ascii declName) (extraDeps.map ascii))

private def clockMsWbFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def clockNsWbFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns
  | _      => return 0

private def isWouldBlockWb {α : Type} : Ret α → Bool
  | .wouldBlock _    => true
  | .err .EAGAIN     => true
  | .err (.other 11) => true
  | .err (.other 115) => true
  | _                => false

private def writeAllUntilWbMachine (fd : Fd) (data : Bytes) (deadlineMs : Nat) :=
  (PosixMachine.ofFree (A := Unit) do
    let _ ← FreeSys.call (PolyOp.setAttr (.nonblock fd true)).toSys hIo
    return ()
  ).bind fun () =>
    loopMach data fun rem =>
      PosixMachine.ofFree (A := Bytes ⊕ Ret Unit) do
        if rem.isEmpty then
          return .inr (.ok ())
        else
          let now ← clockMsWbFree
          if now >= deadlineMs then
            return .inr (.err .ETIMEDOUT)
          else
            let chunk := rem.take 16384
            let wRes : Ret Nat ←
              FreeSys.call (PolyOp.mutate (.stream fd chunk.toByteArray none)).toSys hIo
            match wRes with
            | .ok n =>
              if n == 0 then return .inr (.err .EIO)
              else return .inl (rem.drop n)
            | .err .EINTR => return .inl rem
            | other =>
              if isWouldBlockWb other then
                let now2 ← clockMsWbFree
                if now2 >= deadlineMs then return .inr (.err .ETIMEDOUT)
                else
                  let slice := max 1 (min 250 (deadlineMs - now2))
                  let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 4 }] (some slice) false)).toSys hIo
                  return .inl rem
              else
                match other with
                | .err e => return .inr (.err e)
                | _      => return .inr (.err .EIO)

private def readExactUntilWbMachine (fd : Fd) (need : Nat) (deadlineMs : Nat) :=
  (PosixMachine.ofFree (A := Unit) do
    let _ ← FreeSys.call (PolyOp.setAttr (.nonblock fd true)).toSys hIo
    return ()
  ).bind fun () =>
    loopMach (([] : Bytes), need) fun (accRev, left) =>
      PosixMachine.ofFree (A := (Bytes × Nat) ⊕ Ret Bytes) do
        if left == 0 then
          return .inr (.ok accRev.reverse)
        else
          let now ← clockMsWbFree
          if now >= deadlineMs then
            return .inr (.err .ETIMEDOUT)
          else
            let rRes : Ret ByteArray ←
              FreeSys.call (PolyOp.observe (.stream fd (min left 16384) none)).toSys hIo
            match rRes with
            | .ok ba =>
              let ch := ba.data.toList
              if ch.isEmpty then return .inr (.err .EIO)
              else return .inl (ch.reverse ++ accRev, left - ch.length)
            | .err .EINTR => return .inl (accRev, left)
            | other =>
              if isWouldBlockWb other then
                let now2 ← clockMsWbFree
                if now2 >= deadlineMs then return .inr (.err .ETIMEDOUT)
                else
                  let slice := max 1 (min 250 (deadlineMs - now2))
                  let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 1 }] (some slice) false)).toSys hIo
                  return .inl (accRev, left)
              else
                match other with
                | .err e => return .inr (.err e)
                | _      => return .inr (.err .EIO)

private def exchangeUnixFrameWbMachine (sockPath payload : Bytes) (timeoutMs : Nat := 15000) :=
  let maxFrame : Nat := 16777216
  let effTimeout := if timeoutMs == 0 then 15000 else min timeoutMs 60000
  PosixMachine.doneOr (A := Except Bytes Bytes) <|
    if sockPath.isEmpty then
      .inl (.error (ascii "WB_UNIX_SOCK_EMPTY"))
    else if payload.length > maxFrame then
      .inl (.error (ascii "WB_FRAME_TOO_LARGE"))
    else
      .inr <|
        (PosixMachine.ofFree (A := Except Bytes (Fd × Bool × Nat)) do
          let t0 ← clockMsWbFree
          let dl := t0 + effTimeout
          let sRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.socket .unix .stream true true)).toSys hNet
          match sRes with
          | .ok fd =>
            let cRes : Ret Unit ← FreeSys.call (PolyOp.setAttr (.sockConnect fd (.addr (.unix sockPath)))).toSys hNet
            match cRes with
            | .ok () => return .ok (fd, true, dl)
            | other =>
              if isWouldBlockWb other then return .ok (fd, false, dl)
              else
                let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                return .error (ascii "WB_SOCK_CONNECT_ERR")
          | _ => return .error (ascii "WB_SOCK_OPEN_ERR")
        ).bind fun connRes =>
          PosixMachine.doneOr (A := Except Bytes Bytes) <|
            match connRes with
            | .error e => .inl (.error e)
            | .ok (fd, alreadyConn, dl) =>
              .inr <|
                (PosixMachine.doneOr (A := Except Bytes Unit) <|
                  if alreadyConn then .inl (.ok ())
                  else
                    .inr <|
                      (loopMach () fun () =>
                        PosixMachine.ofFree (A := Unit ⊕ Except Bytes Unit) do
                          let now ← clockMsWbFree
                          if now >= dl then return .inr (.error (ascii "WB_SOCK_CONNECT_TIMEOUT"))
                          else
                            let slice := max 1 (min 250 (dl - now))
                            let pRes : Ret (List Nat) ←
                              FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 4 }] (some slice) false)).toSys hIo
                            match pRes with
                            | .err .EINTR | .wouldBlock _ | .ok [] => return .inl ()
                            | .err _ => return .inr (.error (ascii "WB_SOCK_CONNECT_POLL_ERR"))
                            | .ok (m :: _) =>
                              if m == 0 then return .inl ()
                              else
                                let se : Ret Nat ← FreeSys.call (PolyOp.observe (.sockError fd)).toSys hNet
                                match se with
                                | .ok 0 => return .inr (.ok ())
                                | _     => return .inr (.error (ascii "WB_SOCK_CONNECT_ASYNC_ERR"))
                      )
                ).bind fun readyRes =>
                  (PosixMachine.doneOr (A := Except Bytes Bytes) <|
                    match readyRes with
                    | .error e => .inl (.error e)
                    | .ok () =>
                      .inr <|
                        (writeAllUntilWbMachine fd (packChunk payload) dl).bind fun wRes =>
                          PosixMachine.doneOr (A := Except Bytes Bytes) <|
                            match wRes with
                            | .ok () =>
                              .inr <|
                                (readExactUntilWbMachine fd 4 dl).bind fun hdrRes =>
                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                    match hdrRes with
                                    | .ok hdrBs =>
                                      match readU32be hdrBs with
                                      | some (len, _) =>
                                        if len > maxFrame then
                                          .inl (.error (ascii "WB_REPLY_FRAME_TOO_LARGE"))
                                        else
                                          .inr <|
                                            (readExactUntilWbMachine fd len dl).map fun
                                              | .ok body => .ok body
                                              | _        => .error (ascii "WB_REPLY_READ_ERR")
                                      | none => .inl (.error (ascii "WB_REPLY_BAD_HDR"))
                                    | _ => .inl (.error (ascii "WB_REPLY_HDR_TIMEOUT"))
                            | _ => .inl (.error (ascii "WB_SEND_FRAME_ERR"))
                  ).bind fun finalRes =>
                    PosixMachine.ofFree (A := Except Bytes Bytes) do
                      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
                      return finalRes

private def sanitizeCkptWb (bs : Bytes) : Bytes :=
  bs.map fun b => if b == 10 || b == 13 || b == 0 then 32 else b

/-- Push an authenticated milestone or `ModSeal` checkpoint to the parent's `CheckpointServer`
    without exposing `LOJITA_CHECKPOINT_REPORT_KEY` to user workbench code. -/
def wbReportCheckpoint (ws : ScopedWorkspace) (message : String)
    (modName : String := "") (snapHash : String := "") (timeoutMs : Nat := 15000) :=
  let env := ws.hostEnv
  let msgClean := sanitizeCkptWb (ascii message)
  WorkbenchM.mk <|
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      if msgClean.isEmpty then
        .inl (.error (ascii "WB_CHECKPOINT_EMPTY_MESSAGE"))
      else if env.checkpointSock.isEmpty || env.checkpointKey.isEmpty then
        .inl (.ok (ascii "NO_CHECKPOINT_CHANNEL"))
      else
        let taskPart := if env.taskKey.isEmpty then [] else ascii " task=" ++ sanitizeCkptWb env.taskKey
        let modPart  := if modName.isEmpty then [] else ascii " mod=" ++ sanitizeCkptWb (ascii modName)
        let snapPart := if snapHash.isEmpty then [] else ascii " snap=" ++ sanitizeCkptWb (ascii snapHash)
        let entry :=
          ascii "CKPT role=" ++ sanitizeCkptWb env.roleId ++
          taskPart ++ modPart ++ snapPart ++
          ascii " msg=" ++ msgClean
        let reqPayload := packChunk env.checkpointKey ++ [0] ++ packChunk entry
        .inr <|
          (exchangeUnixFrameWbMachine env.checkpointSock reqPayload timeoutMs).map fun
            | .error e => .error e
            | .ok (1 :: rest) =>
              match unpackChunk rest with
              | some (okBs, _) => .ok okBs
              | none           => .ok rest
            | .ok (0 :: rest) =>
              match unpackChunk rest with
              | some (errBs, _) => .error (ascii "CHECKPOINT_DENIED: " ++ errBs)
              | none            => .error (ascii "CHECKPOINT_DENIED")
            | .ok _ => .error (ascii "CHECKPOINT_BAD_REPLY")

/-- Exchange one framed `Ownership.Spec` `LoopServer` request/reply (`encodeVal`/`decodeVal`)
    strictly over a parent-authorized `SharedCtx Θ` `AF_UNIX` endpoint (`LOJITA_SHARED_ENDPOINTS`). -/
def wbCallSharedFrame (ws : ScopedWorkspace) (endpointName : String)
    (reqPayload : Bytes) (timeoutMs : Nat := 15000) :=
  let key := ascii endpointName
  WorkbenchM.mk <|
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match ws.hostEnv.sharedEndpoints.find? (fun p => p.1 == key) with
      | none =>
        .inl (.error (ascii "SHARED_ENDPOINT_NOT_GRANTED: " ++ key))
      | some (_, sockPath) =>
        .inr (exchangeUnixFrameWbMachine sockPath reqPayload timeoutMs)

private def writeChunkAllWbMachine (fd : Fd) (chunk : ByteArray) :=
  loopMach (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun
            | .ok n => if n == 0 then .inr (.error .EIO) else .inl (off + n)
            | .err .EINTR => .inl off
            | .err e => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

private def copyExecWbMachine (srcPath dstPath : Bytes) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFs
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags 0o755)).toSys hFs
  (PosixMachine.ofFree openSrc).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match sRes with
      | .ok sfd =>
        .inr <|
          (PosixMachine.ofFree openDst).bind fun dRes =>
            eitherMach <|
              match dRes with
              | .ok dfd =>
                .inr <|
                  (loopMach () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIo
                    (PosixMachine.ofFree readAct).bind fun rRes =>
                      PosixMachine.doneOr (A := Unit ⊕ Except Bytes Unit) <|
                        match rRes with
                        | .err .EINTR => .inl (.inl ())
                        | .ok chunk =>
                          if chunk.size == 0 then .inl (.inr (.ok ()))
                          else
                            .inr <|
                              (writeChunkAllWbMachine dfd chunk).map fun
                                | .ok ()  => .inl ()
                                | .error _ => .inr (.error (ascii "WB_CAS_WRITE_FAILED"))
                        | _ => .inl (.inr (.error (ascii "WB_CAS_READ_FAILED")))
                  ).bind fun cRes =>
                    PosixMachine.ofFree (A := Except Bytes Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none dstPath) 0o755)).toSys hFs
                      return cRes
              | _ =>
                .inl <| PosixMachine.ofFree (A := Except Bytes Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error (ascii "WB_CAS_STAGE_OPEN_FAILED")
      | _ => .inl (.error (ascii "WB_CAS_BLOB_NOT_FOUND: " ++ srcPath))

private def wbRunMountedToolMachine (env : ScopedHostEnv) (toolKey : Bytes)
    (cliArgs : List Bytes) (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 15000 else min timeoutMs 60000
  PosixMachine.doneOr (A := Except Bytes (Nat × Bytes × Bytes)) <|
    match env.mountedTools.find? (fun p => p.1 == toolKey) with
    | none =>
      .inl (.error (ascii "MOUNTED_TOOL_NOT_GRANTED: " ++ toolKey))
    | some (_, pinnedBin) =>
      .inr <|
        (PosixMachine.ofFree clockNsWbFree).bind fun stampNs =>
          let stamp := natToBytes stampNs
          let scratchDir := joinOsPath env.nodeDir (ascii ".node/scratch")
          let isCas := hasPrefixBytes (ascii "cas:") pinnedBin
          let execPath :=
            if isCas then joinOsPath scratchDir (ascii ".wb_ext_" ++ stamp)
            else if pinnedBin.head? == some slashByte then pinnedBin
            else joinOsPath env.workspaceDir pinnedBin
          (PosixMachine.doneOr (A := Except Bytes Unit) <|
            if !isCas then .inl (.ok ())
            else
              let blobPath := joinOsPath (joinOsPath env.casDir (ascii "blob")) (pinnedBin.drop 4)
              .inr (copyExecWbMachine blobPath execPath)
          ).bind fun stageRes =>
            PosixMachine.doneOr (A := Except Bytes (Nat × Bytes × Bytes)) <|
              match stageRes with
              | .error e => .inl (.error e)
              | .ok () =>
                let outPath := joinOsPath scratchDir (ascii ".wb_ext_out_" ++ stamp)
                let errPath := joinOsPath scratchDir (ascii ".wb_ext_err_" ++ stamp)
                .inr <|
                  (PosixMachine.ofFree (A := Except Bytes Fd) do
                    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
                    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
                    let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (ascii "/dev/null") rFlags 0)).toSys hFs
                    let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
                    let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
                    match iRes, oRes, eRes with
                    | .ok ifd, .ok ofd, .ok efd =>
                      let spec : SpawnSpec := {
                        program         := execPath
                        argv            := execPath :: cliArgs
                        envOverride     := some [
                          (ascii "LOJITA_NODE_DIR", env.nodeDir),
                          (ascii "PATH", ascii "/usr/bin:/bin")
                        ]
                        cwd             := some scratchDir
                        fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
                        newProcessGroup := true
                      }
                      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
                      let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
                      match chRes with
                      | .ok cfd => return .ok cfd
                      | _       => return .error (ascii "MOUNTED_TOOL_SPAWN_FAILED: " ++ toolKey)
                    | ri, ro, re =>
                      match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                      match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                      match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
                      return .error (ascii "MOUNTED_TOOL_IO_OPEN_FAILED")
                  ).bind fun spRes =>
                    eitherMach <|
                      match spRes with
                      | .error e =>
                        .inl <| PosixMachine.ofFree (A := Except Bytes (Nat × Bytes × Bytes)) do
                          if isCas then
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none execPath false))).toSys hFs
                            pure ()
                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                          return .error e
                      | .ok cfd =>
                        let pollOp : SysOp := (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some capMs) false)).toSys
                        .inr <|
                          (PosixMachine.unfold (none : Option Bool) fun
                            | some d => .done d
                            | none =>
                              .ask pollOp hIo fun (pRes : Ret (List Nat)) =>
                                match pRes with
                                | .err .EINTR => none
                                | .ok (m :: _) => some (m != 0)
                                | _ => some false
                          ).bind fun finished =>
                            (PosixMachine.ofFree (A := Bool × Nat) do
                              if !finished then
                                let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
                                pure ()
                              let rRes : Ret (Option ChildReap) ←
                                FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
                              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
                              let code :=
                                match rRes with
                                | .ok (some cr) =>
                                  match cr.status with
                                  | .exited c   => c
                                  | .signaled s => 128 + s
                                | _ => 1
                              return (finished, code)
                            ).bind fun (finished, code) =>
                              (readRawPathWbMachine outPath).bind fun oRead =>
                                (readRawPathWbMachine errPath).bind fun eRead =>
                                  PosixMachine.ofFree (A := Except Bytes (Nat × Bytes × Bytes)) do
                                    if isCas then
                                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none execPath false))).toSys hFs
                                      pure ()
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                                    if !finished then
                                      return .error (ascii "MOUNTED_TOOL_TIMEOUT: " ++ toolKey)
                                    else
                                      let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                                      let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                                      return .ok (code, outBs, errBs)

/-- Invoke a parent-mounted external/runtime-bootstrapped CLI tool (`cas:<sha256>` or sealed closure binary)
    inside `$LOJITA_NODE_DIR/.node/scratch/`, returning `Except Bytes (exitCode × stdout × stderr)`. -/
def wbRunMountedTool (ws : ScopedWorkspace) (toolName : String)
    (cliArgs : List String := []) (timeoutMs : Nat := 15000) :=
  WorkbenchM.mk (wbRunMountedToolMachine ws.hostEnv (ascii toolName) (cliArgs.map ascii) timeoutMs)

end LojitaSys.Scope.ScopedFs
