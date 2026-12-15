import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Component.Spec
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Catalog.WorkdirIo

namespace LojitaSys.Catalog.DeliverableTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs LojitaSys.Component.Spec LojitaSys.Chassis.ProtocolSpec
open LojitaSys.Catalog.WorkdirIo (WorkdirInputFile WorkdirEnvVar PtyAction GitFixtureOp MockHttpRoute LoopbackProbe TimedFsEvent CleanroomProbeRequest runCleanroomProbeMachine)

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

private def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

private def joinPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ sub
  else dir ++ [47] ++ sub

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

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def ensureDirSegsFree (base : Bytes) : List PathSeg → FreeSys CoreCaps (Except Bytes Bytes)
  | [] => return .ok base
  | s :: rest => do
    let next := joinPath base s.bytes
    match ← mkdirIfMissingFree next with
    | .ok ()   => ensureDirSegsFree next rest
    | .error _ => return .error (utf8Bytes "MKDIR_FAILED: " ++ next)

private def ensureTestbedRootFree (nodeDir : Bytes) : FreeSys CoreCaps (Except Bytes Bytes) := do
  let _ ← mkdirIfMissingFree nodeDir
  let dotNode := joinPath nodeDir (utf8Bytes ".node")
  let testbed := joinPath dotNode (utf8Bytes "testbed")
  match ← mkdirIfMissingFree dotNode with
  | .error _ => return .error (utf8Bytes "MKDIR_FAILED: " ++ dotNode)
  | .ok () =>
    match ← mkdirIfMissingFree testbed with
    | .error _ => return .error (utf8Bytes "MKDIR_FAILED: " ++ testbed)
    | .ok ()   => return .ok testbed

private def baToBytesDeliv (ba : ByteArray) : Bytes :=
  let rec go : Nat → Bytes → Bytes
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < ba.size then go k (ba[k] :: acc)
      else go k acc
  go ba.size []

private def readFileRawMachine (path : Bytes) :=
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
              | .ok ba => return .ok (baToBytesDeliv ba)
              | _      => return .error (utf8Bytes "READ_FAILED: " ++ path)
      | _ => .inl (.error (utf8Bytes "OPEN_READ_FAILED: " ++ path))

private def writeFileRawMachine (path content : Bytes) (mode : FileMode := 0o644) :=
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags mode)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (writeAll hIo { fd := fd, remaining := content }).bind fun (wRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Unit) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match wRes with
              | .ok () => return .ok ()
              | _      => return .error (utf8Bytes "WRITE_FAILED: " ++ path)
      | _ => .inl (.error (utf8Bytes "OPEN_WRITE_FAILED: " ++ path))

private def writeChunkAllMachine (fd : Fd) (chunk : ByteArray) :=
  loopMach (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n =>
              if n == 0 then .inr (.error .EIO)
              else .inl (off + n)
            | .err .EINTR   => .inl off
            | .err e        => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

private def copyFileStreamMachine (srcPath dstPath : Bytes) (mode : FileMode := 0o755) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFs
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags mode)).toSys hFs
  (PosixMachine.ofFree openSrc).bind fun sRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match sRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok sfd       =>
        .inr <|
          (PosixMachine.ofFree openDst).bind fun dRes =>
            eitherMach <|
              match dRes with
              | .err e =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error e
              | .wouldBlock _ =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error .EAGAIN
              | .ok dfd =>
                .inr <|
                  (loopMach () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIo
                    (PosixMachine.ofFree readAct).bind fun rRes =>
                      PosixMachine.doneOr (A := Unit ⊕ Except Errno Unit) <|
                        match rRes with
                        | .err .EINTR   => .inl (.inl ())
                        | .err e        => .inl (.inr (.error e))
                        | .wouldBlock _ => .inl (.inr (.error .EAGAIN))
                        | .ok chunk     =>
                          if chunk.size == 0 then .inl (.inr (.ok ()))
                          else
                            .inr <|
                              (writeChunkAllMachine dfd chunk).map fun wRes =>
                                match wRes with
                                | .ok ()   => .inl ()
                                | .error e => .inr (.error e)
                  ).bind fun copyRes =>
                    PosixMachine.ofFree (A := Except Errno Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                      return copyRes

private def resolveSafeDeliverableSourceFree (nodeDir workspaceDir rawPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  match ScopedRelPath.ofBytes rawPath with
  | none => return .error (utf8Bytes "DELIVERABLE_PATH_DENIED: must be safe relative path: " ++ rawPath)
  | some rel =>
    if rel.hasHiddenSegment then
      return .error (utf8Bytes "DELIVERABLE_HIDDEN_PATH_DENIED: " ++ rawPath)
    else
      let candNode := joinPath nodeDir rel.toBytes
      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none candNode rFlags 0)).toSys hFs with
      | .ok fd =>
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        return .ok candNode
      | _ =>
        match resolveAllowedReadPath rawPath with
        | some (.ambient rootRel (some subRel)) =>
          return .ok (joinPath (joinPath workspaceDir rootRel) subRel.toBytes)
        | _ =>
          return .error (utf8Bytes "DELIVERABLE_DEP_NOT_FOUND_OR_DENIED: " ++ rawPath)

private def loadDeliverableDepsMachine (nodeDir workspaceDir : Bytes) (depRaws : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  loopMach (depRaws, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | rawP :: ps =>
        .inr <|
          (PosixMachine.ofFree (resolveSafeDeliverableSourceFree nodeDir workspaceDir rawP)).bind fun pRes =>
            PosixMachine.doneOr (A := StepOut) <|
              match pRes with
              | .error e => .inl (.inr (.error e))
              | .ok absP =>
                .inr <|
                  (readFileRawMachine absP).map fun r =>
                    match r with
                    | .ok bs   => Sum.inl (ps, ModRef.inline bs :: acc)
                    | .error e => Sum.inr (.error e)

/-- Arguments for verifying and compiling a `ModSeal`-checked child deliverable into an isolated testbed static ELF. -/
structure SealDeliverableArgs where
  /-- Safe relative path under `$LOJITA_NODE_DIR` (e.g. `src/Main.lean` or `nodes/worker/src/Main.lean`) pointing to the verified deliverable module. -/
  mainFile        : String
  /-- Fully qualified `PosixMachine CoreCaps S UInt32` entry declaration name (e.g. `MyDeliverable.app`). -/
  entry           : String
  /-- Safe relative output name strictly inside `$LOJITA_NODE_DIR/.node/testbed/` (e.g. `my_app`). -/
  outRel          : String
  /-- Optional topological list of dependency `.lean` paths (node-relative or authorized ambient libraries). -/
  deps            : List String := []
  /-- Optional 64-hex `ModSeal.snapHash` asserted against `lojita-kerneld checkModule` before compiling the static ELF. -/
  expectedModSnap : String := ""
  deriving Repr, DecidableEq, Inhabited

private abbrev OracleRunState (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def oracleCheckMod (sockPath : Bytes) (deps : List ModRef) (mod : ModRef) :
    PosixMachine CoreCaps (OracleRunState .modSeal) (Except Bytes ModSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.checkModule deps mod)).map fun r =>
    match r with
    | .ok (.ok mSeal) => Except.ok mSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private def oracleBuildExe (sockPath : Bytes) (mods : List ModRef) (entry : Bytes) :
    PosixMachine CoreCaps (OracleRunState .exeSeal) (Except Bytes ExeSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.buildExe mods entry)).map fun r =>
    match r with
    | .ok (.ok eSeal) => Except.ok eSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private def oracleVerifyExe (sockPath : Bytes) (eSeal : ExeSeal) :
    PosixMachine CoreCaps (OracleRunState .sealValid) (Except Bytes Bool) :=
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
    match r with
    | .ok (.ok b)    => Except.ok b
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

private def stageSealedDeliverableMachine (ctx : NodeRuntimeCtx)
    (outRelPath : ScopedRelPath) (mSeal : ModSeal) (eSeal : ExeSeal) :=
  let (outParents, outLeaf) := outRelPath.parentAndLeaf
  (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × Bytes)) do
    match ← ensureTestbedRootFree ctx.nodeDir with
    | .error e => return .error e
    | .ok tbRoot =>
      match ← ensureDirSegsFree tbRoot outParents with
      | .error e => return .error e
      | .ok parentDir =>
        let ns ← clockNsFree
        let dstBin := joinPath parentDir outLeaf.bytes
        let tmpBin := dstBin ++ utf8Bytes ".tmp." ++ natBytes ns
        let sealFile := dstBin ++ utf8Bytes ".seal"
        return .ok (dstBin, tmpBin, sealFile)
  ).bind fun pRes =>
    PosixMachine.doneOr (A := ToolOutcome) <|
      match pRes with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (dstBin, tmpBin, sealFile) =>
        let blobPath := joinPath (joinPath ctx.casDir (utf8Bytes "blob")) eSeal.binBlobHash
        .inr <|
          (copyFileStreamMachine blobPath tmpBin 0o755).bind fun cpRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match cpRes with
              | .error _ =>
                .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_CAS_STAGE_FAILED: " ++ eSeal.binBlobHash))
              | .ok () =>
                .inr <|
                  (PosixMachine.ofFree (A := Except Bytes Unit) do
                    let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none tmpBin) 0o755)).toSys hFs
                    match ← FreeSys.call (PolyOp.mutate (.graph (.rename none tmpBin none dstBin false false))).toSys hFs with
                    | .ok () => return .ok ()
                    | _ =>
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
                      return .error (utf8Bytes "DELIVERABLE_ATOMIC_RENAME_FAILED")
                  ).bind fun rnRes =>
                    PosixMachine.doneOr (A := ToolOutcome) <|
                      match rnRes with
                      | .error e => .inl (ToolOutcome.err e)
                      | .ok () =>
                        let sealTxt := eSeal.binBlobHash ++ [10] ++ eSeal.entry ++ [10]
                        .inr <|
                          (writeFileRawMachine sealFile sealTxt 0o644).map fun _ =>
                            ToolOutcome.ok (
                              utf8Bytes "OK_DELIVERABLE mod=" ++ mSeal.modName ++
                              utf8Bytes " modSnap=" ++ mSeal.snapHash ++
                              utf8Bytes " entry=" ++ eSeal.entry ++
                              utf8Bytes " binBlob=" ++ eSeal.binBlobHash ++
                              utf8Bytes " out=.node/testbed/" ++ outRelPath.toBytes)

private def sealDeliverableRun (ctx : NodeRuntimeCtx) (args : SealDeliverableArgs) :=
  let mainRaw := utf8Bytes args.mainFile
  let entryBs := utf8Bytes args.entry
  let outRaw := utf8Bytes args.outRel
  let expectedSnap := utf8Bytes args.expectedModSnap
  PosixMachine.doneOr (A := ToolOutcome) <|
    if mainRaw.isEmpty || entryBs.isEmpty || outRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: mainFile, entry, and outRel are required")
    else
      match ScopedRelPath.ofBytes mainRaw, ScopedRelPath.ofBytes outRaw with
      | none, _ => .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_MAIN_PATH_DENIED: " ++ mainRaw))
      | _, none => .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_OUT_PATH_DENIED: " ++ outRaw))
      | some mainRel, some outRelPath =>
        if mainRel.hasHiddenSegment || outRelPath.hasHiddenSegment then
          .inl (ToolOutcome.errStr "DELIVERABLE_HIDDEN_SEGMENT_DENIED")
        else
          let mainAbs := joinPath ctx.nodeDir mainRel.toBytes
          let depRaws := args.deps.map utf8Bytes
          .inr <|
            (loadDeliverableDepsMachine ctx.nodeDir ctx.workspaceDir depRaws).bind fun dRes =>
              PosixMachine.doneOr (A := ToolOutcome) <|
                match dRes with
                | .error e => .inl (ToolOutcome.err e)
                | .ok depMods =>
                  .inr <|
                    (readFileRawMachine mainAbs).bind fun mRes =>
                      PosixMachine.doneOr (A := ToolOutcome) <|
                        match mRes with
                        | .error e => .inl (ToolOutcome.err e)
                        | .ok mainBytes =>
                          let mainMod := ModRef.inline mainBytes
                          .inr <|
                            (oracleCheckMod ctx.kernelSock depMods mainMod).bind fun cRes =>
                              PosixMachine.doneOr (A := ToolOutcome) <|
                                match cRes with
                                | .error ke => .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_MODSEAL_REJECTED: " ++ ke))
                                | .ok mSeal =>
                                  if !expectedSnap.isEmpty && mSeal.snapHash != expectedSnap then
                                    .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_MODSEAL_MISMATCH: expected=" ++ expectedSnap ++ utf8Bytes " actual=" ++ mSeal.snapHash))
                                  else
                                    .inr <|
                                      (oracleBuildExe ctx.kernelSock (depMods ++ [mainMod]) entryBs).bind fun bRes =>
                                        PosixMachine.doneOr (A := ToolOutcome) <|
                                          match bRes with
                                          | .error ke => .inl (ToolOutcome.err (utf8Bytes "DELIVERABLE_BUILD_REJECTED: " ++ ke))
                                          | .ok eSeal =>
                                            .inr <|
                                              (oracleVerifyExe ctx.kernelSock eSeal).bind fun vRes =>
                                                PosixMachine.doneOr (A := ToolOutcome) <|
                                                  match vRes with
                                                  | .ok true =>
                                                    .inr (stageSealedDeliverableMachine ctx outRelPath mSeal eSeal)
                                                  | _ =>
                                                    .inl (ToolOutcome.errStr "DELIVERABLE_EXE_SEAL_INVALID")

/-- Verify a deliverable's `ModSeal` against `lojita-kerneld` (pass only topological object-layer `deps`; omit ambient libraries), compile its `PosixMachine CoreCaps S UInt32` entry (free of `Mathlib.*` for slim `~7 MB` static linking) into an `ExeSeal`, and stage it atomically inside `$LOJITA_NODE_DIR/.node/testbed/`. -/
def sealDeliverableTool :=
  NativeToolDef.mk "lojita_seal_deliverable" .metaDeliverable
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := true }
    sealDeliverableRun

/-- Arguments for executing an already `ExeSeal`-verified deliverable inside the task's isolated cleanroom runtime (identical environment to `lojita_probe_ref_oracle`, with `/workspace` masked). -/
structure TestSealedExeArgs where
  /-- Relative path inside `$LOJITA_NODE_DIR/.node/testbed/` (e.g. `executable`) or `cas:<64-hex-sha256>` blob reference. -/
  exeRel          : String
  /-- 64-hex `ExeSeal.binBlobHash` verified live against `lojita-kerneld verifyExeSeal` before spawning. -/
  binBlobHash     : String
  /-- Entry QName paired with `binBlobHash` for `verifyExeSeal`. -/
  entry           : String
  /-- Optional command-line arguments passed to the deliverable executable. -/
  args            : List String := []
  /-- Optional standard input payload (UTF-8 by default, or Base64 raw bytes when `stdinIsBase64 = true`). -/
  stdin           : String := ""
  /-- Set `true` to Base64-decode `stdin` into raw binary bytes. -/
  stdinIsBase64   : Bool := false
  /-- Set `true` to force Base64 encoding of STDOUT/STDERR (binary output is also auto-Base64 encoded with SHA-256). -/
  stdoutBase64    : Bool := false
  /-- Execution timeout in milliseconds (default 30000, maximum 120000). -/
  timeoutMs       : Nat := 30000
  /-- Optional safe relative directory under `$LOJITA_NODE_DIR/.node/scratch/` used as `cwd` (persisted after exit; empty uses an ephemeral auto-cleaned directory). -/
  workDirRel      : String := ""
  /-- Optional input filesystem fixtures (files UTF-8/Base64, dirs, symlinks, FIFOs, octal modes, mtimes) materialized inside `workDir`. -/
  inputFiles      : List WorkdirInputFile := []
  /-- Optional relative file paths inside `workDir` to read back inline (up to 256 KiB total; omitted auto-captures up to 4 newly created files). -/
  readOutputFiles : List String := []
  /-- Optional safe environment variable overrides (e.g. `NO_COLOR`, `TZ`, `COLUMNS`, `TERM`, `XDG_CONFIG_HOME`; blocks `LD_*`/`LOJITA_*`/`PATH`). -/
  env             : List WorkdirEnvVar := []
  /-- Set `true` to attach an interactive PTY (`isatty = true`, `TIOCSWINSZ`) for TUI / color / terminal-width testing. -/
  pty             : Bool := false
  /-- Terminal height in rows when `pty = true` (default 24). -/
  ptyRows         : Nat := 24
  /-- Terminal width in columns when `pty = true` (default 80). -/
  ptyCols         : Nat := 80
  /-- Optional timed interactive PTY actions (keystrokes, mid-session resize/`SIGWINCH`, `INT`/`TERM`/`HUP` signals) when `pty = true`. -/
  ptyScript       : List PtyAction := []
  /-- Optional declarative zero-shell Git repository setup ops executed inside `/work` before target launch. -/
  gitOps          : List GitFixtureOp := []
  /-- Optional loopback-only (`127.0.0.1`) port for the in-container mock HTTP/1.1 server (set `> 0` with `mockHttpRoutes`). -/
  mockHttpPort    : Nat := 0
  /-- Optional HTTP/1.1 mock routes served on `127.0.0.1:mockHttpPort` while the deliverable runs. -/
  mockHttpRoutes  : List MockHttpRoute := []
  /-- Optional loopback-only (`127.0.0.1`) TCP/HTTP client probes executed against a running deliverable server. -/
  loopbackProbes  : List LoopbackProbe := []
  /-- Optional concurrent filesystem mutations inside `/work` while the deliverable runs. -/
  timedFsEvents   : List TimedFsEvent := []
  deriving Repr, DecidableEq, Inhabited

private def testArgsToProbeReq (a : TestSealedExeArgs) : CleanroomProbeRequest where
  args            := a.args
  stdin           := a.stdin
  stdinIsBase64   := a.stdinIsBase64
  stdoutBase64    := a.stdoutBase64
  timeoutMs       := a.timeoutMs
  workDirRel      := a.workDirRel
  inputFiles      := a.inputFiles
  readOutputFiles := a.readOutputFiles
  env             := a.env
  pty             := a.pty
  ptyRows         := a.ptyRows
  ptyCols         := a.ptyCols
  ptyScript       := a.ptyScript
  gitOps          := a.gitOps
  mockHttpPort    := a.mockHttpPort
  mockHttpRoutes  := a.mockHttpRoutes
  loopbackProbes  := a.loopbackProbes
  timedFsEvents   := a.timedFsEvents

private def testSealedExeRun (ctx : NodeRuntimeCtx) (args : TestSealedExeArgs) :=
  let exeRaw := utf8Bytes args.exeRel
  let blobBs := utf8Bytes args.binBlobHash
  let entryBs := utf8Bytes args.entry
  let casPre := utf8Bytes "cas:"
  let req := testArgsToProbeReq args
  PosixMachine.doneOr (A := ToolOutcome) <|
    if exeRaw.isEmpty || blobBs.isEmpty || entryBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: exeRel, binBlobHash, and entry are required")
    else
      .inr <|
        (oracleVerifyExe ctx.kernelSock { binBlobHash := blobBs, entry := entryBs }).bind fun vRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match vRes with
            | .ok true =>
              .inr <|
                (PosixMachine.ofFree (ensureTestbedRootFree ctx.nodeDir)).bind fun tbRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match tbRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok tbRoot =>
                      if hasPrefixBytes casPre exeRaw then
                        let hash := exeRaw.drop 4
                        if hash != blobBs then
                          .inl (ToolOutcome.errStr "CAS_HASH_MISMATCH_WITH_SEAL")
                        else
                          .inr <|
                            eitherMach <| .inl <|
                              (PosixMachine.ofFree clockNsFree).bind fun ns =>
                                let tmpExe := joinPath tbRoot (utf8Bytes ".cas_exe_" ++ natBytes ns ++ utf8Bytes ".elf")
                                let blobPath := joinPath (joinPath ctx.casDir (utf8Bytes "blob")) hash
                                (copyFileStreamMachine blobPath tmpExe 0o755).bind fun cRes =>
                                  PosixMachine.doneOr (A := ToolOutcome) <|
                                    match cRes with
                                    | .error _ => .inl (ToolOutcome.err (utf8Bytes "TESTBED_CAS_STAGE_FAILED: " ++ hash))
                                    | .ok () =>
                                      .inr <|
                                        (PosixMachine.ofFree (A := Unit) do
                                          let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none tmpExe) 0o755)).toSys hFs
                                          return ()
                                        ).bind fun () =>
                                          runCleanroomProbeMachine ctx tbRoot .sealedExe tmpExe true req true
                      else
                        match ScopedRelPath.ofBytes exeRaw with
                        | none =>
                          .inl (ToolOutcome.err (utf8Bytes "TESTBED_EXE_PATH_DENIED: " ++ exeRaw))
                        | some rel =>
                          if rel.hasHiddenSegment then
                            .inl (ToolOutcome.err (utf8Bytes "TESTBED_HIDDEN_PATH_DENIED: " ++ exeRaw))
                          else
                            let exeAbs := joinPath tbRoot rel.toBytes
                            .inr <|
                              eitherMach <| .inr <|
                                runCleanroomProbeMachine ctx tbRoot .sealedExe exeAbs false req true
            | .ok false =>
              .inl (ToolOutcome.errStr "DELIVERABLE_EXE_SEAL_NOT_VERIFIED")
            | .error ke =>
              .inl (ToolOutcome.err (utf8Bytes "VERIFY_SEAL_REJECTED: " ++ ke))

/-- Execute an already `ExeSeal`-verified deliverable static ELF inside the task's isolated cleanroom runtime (`LOJITA_TASK_IMAGE`, sharing exact libraries, external commands, and `$PATH` with `lojita_probe_ref_oracle` and `programbench eval`, with `/workspace` masked, `--network=none`, `--read-only`, `--cap-drop=ALL`).
    Supports UTF-8/Base64 binary stdin & stdout (with SHA-256), rich FS fixtures (files, dirs, symlinks, FIFOs, octal modes, mtimes), safe `env` overrides, interactive PTY/TUI scripting (`pty`, `ptyRows`/`ptyCols`, `ptyScript`), declarative `gitOps`, loopback-only `mockHttpRoutes`/`loopbackProbes`, and concurrent `timedFsEvents`.
    Requires parent integration authority (`scopeKind = .metaDeliverable`, `requiresParentAuth = true`). -/
def testSealedExeTool :=
  NativeToolDef.mk "lojita_test_sealed_exe" .metaDeliverable
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := true
      requiresParentAuth := true }
    testSealedExeRun

end LojitaSys.Catalog.DeliverableTools
