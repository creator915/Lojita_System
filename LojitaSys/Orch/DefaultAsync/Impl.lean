import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.Chassis.AsyncJobs
import LojitaSys.Orch.SafetyGate

namespace LojitaSys.Orch.DefaultAsync.Impl
open LojitaCtx.Posix LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs
open LojitaSys.Closure.Spec LojitaSys.Component.Spec
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine LojitaSys.Chassis.AsyncJobs
open LojitaSys.Orch.SafetyGate

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def sanitizeLine (bs : Bytes) : Bytes :=
  bs.map fun b =>
    if b == 10 || b == 13 || b == 0 then 32 else b

private abbrev stateOf {Δ : List Cap} {S A : Type} (_ : PosixMachine Δ S A) : Type := S

private def boxMachine {Δ : List Cap} {S T A : Type}
    (wrap : S → T) (unwrap : T → S) (m : PosixMachine Δ S A) : PosixMachine Δ T A where
  init := wrap m.init
  step := fun t => (m.step (unwrap t)).bind fun
    | .inl s' => .pure (.inl (wrap s'))
    | .inr a  => .pure (.inr a)

private def dummyCtx : NodeRuntimeCtx where
  nodeDir          := []
  workspaceDir     := []
  kernelSock       := []
  casDir           := []
  closureTreeHash  := []
  currentRole      := []
  orchBinPath      := []
  assemblerBinPath := []

private def mkOrchCfg (ctx : NodeRuntimeCtx) (timeoutMs : Nat) : OrchRuntimeCfg :=
  let effOrch :=
    if ctx.orchBinPath.isEmpty then
      joinPath ctx.workspaceDir (utf8 ".lojita/lojita-sys-orch")
    else ctx.orchBinPath
  let effAsm :=
    if ctx.assemblerBinPath.isEmpty then
      joinPath ctx.workspaceDir (utf8 ".lojita/lojita-assembler")
    else ctx.assemblerBinPath
  { workspace         := ctx.workspaceDir
    kernelSock        := ctx.kernelSock
    casDir            := ctx.casDir
    orchBin           := effOrch
    assemblerBin      := effAsm
    closureHash       := ctx.closureTreeHash
    parentClosureHash := ctx.closureTreeHash
    parentRole        := ctx.currentRole
    timeoutOverride?  := if timeoutMs == 0 then none else some timeoutMs
    enableCheckpoint  := true }

private def defaultFallbackRoleManifest : RoleManifest where
  roleId            := utf8 "leaf_closed"
  allowedChildRoles := []
  allowedScopeKinds := [utf8 "metaPerception", utf8 "metaSrcEdit", utf8 "metaReferee"]
  mathSysId         := utf8 "constructive"
  mathSysMod        := utf8 "LojitaSys.MathSystem.Base"
  mathSysDecl       := utf8 "LojitaSys.MathSystem.Base.taskMathSystem"
  worldPreludeFiles := [utf8 "LojitaKernel/Kernel.lean", utf8 "LojitaSys/MathSystem/Base.lean"]
  allowedObjImports := [utf8 "LojitaCtx", utf8 "LojitaKernel", utf8 "LojitaSys"]
  defaultBackend    := utf8 "agy"
  defaultTimeoutMs  := 0
  enableEvalFast    := true

private def loadEffectiveRoleManifestMachine (ctx : NodeRuntimeCtx) :=
  PosixMachine.doneOr (A := RoleManifest) <|
    if ctx.closureTreeHash.isEmpty || ctx.currentRole.isEmpty then
      .inl defaultFallbackRoleManifest
    else
      let cDir := activeClosureDir ctx.workspaceDir ctx.closureTreeHash
      .inr <|
        (loadRoleManifestMachine cDir ctx.currentRole).map fun r =>
          match r with
          | .ok rm   => rm
          | .error _ => defaultFallbackRoleManifest

private def loadParentCeilingScopesMachine (ctx : NodeRuntimeCtx) :=
  PosixMachine.doneOr (A := Except Bytes (List Bytes)) <|
    if ctx.closureTreeHash.isEmpty || ctx.currentRole.isEmpty then
      .inl (.error (utf8 "MISSING_PARENT_CLOSURE_OR_ROLE_CONTEXT"))
    else
      let cDir := activeClosureDir ctx.workspaceDir ctx.closureTreeHash
      .inr <|
        (loadRoleManifestMachine cDir ctx.currentRole).map fun r =>
          match r with
          | .error e => .error (utf8 "LOAD_PARENT_ROLE_MANIFEST_FAILED: " ++ e)
          | .ok rm =>
            if !rm.allowsScopeTag (utf8 "metaOrch") then
              .error (utf8 "SCOPE_ESCALATION_DENIED: parent role lacks metaOrch scope")
            else if rm.allowedScopeKinds.isEmpty then
              .error (utf8 "PARENT_SCOPE_CEILING_EMPTY")
            else
              .ok rm.allowedScopeKinds

private def tryOpenReadableFree (path : Bytes) : FreeSys CoreCaps Bool := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none path rFlags 0)).toSys hFs with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return true
  | _ => return false

private def tryOpenDirFree (path : Bytes) : FreeSys CoreCaps Bool := do
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none path dFlags 0)).toSys hFs with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return true
  | _ => return false

private def resolveOptPathFree (ctx : NodeRuntimeCtx) (extraRoot? : Option Bytes) (rawPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  if rawPath.isEmpty then
    return .ok []
  else
    match ScopedRelPath.ofBytes rawPath with
    | none => return .error (utf8 "ORCH_PATH_DENIED: must be safe relative path: " ++ rawPath)
    | some rel =>
      if rel.head.bytes == dotLojitaBytes then
        return .error (utf8 "ORCH_LOJITA_PATH_DENIED: " ++ rawPath)
      else
        match extraRoot? with
        | some rootDir =>
          let candExtra := joinPath rootDir rel.toBytes
          if ← tryOpenReadableFree candExtra then
            return .ok candExtra
          else
            let candNode := joinPath ctx.nodeDir rel.toBytes
            if ← tryOpenReadableFree candNode then
              return .ok candNode
            else if rel.hasHiddenSegment then
              return .error (utf8 "ORCH_FILE_NOT_FOUND: " ++ rawPath)
            else
              let candWs := joinPath ctx.workspaceDir rel.toBytes
              if ← tryOpenReadableFree candWs then
                return .ok candWs
              else
                return .error (utf8 "ORCH_FILE_NOT_FOUND: " ++ rawPath)
        | none =>
          let candNode := joinPath ctx.nodeDir rel.toBytes
          if ← tryOpenReadableFree candNode then
            return .ok candNode
          else if rel.hasHiddenSegment then
            return .error (utf8 "ORCH_FILE_NOT_FOUND: " ++ rawPath)
          else
            let candWs := joinPath ctx.workspaceDir rel.toBytes
            if ← tryOpenReadableFree candWs then
              return .ok candWs
            else
              return .error (utf8 "ORCH_FILE_NOT_FOUND: " ++ rawPath)

private def resolveOptPathListMachine (ctx : NodeRuntimeCtx) (extraRoot? : Option Bytes)
    (rawPaths : List Bytes) :=
  PosixMachine.loop (rawPaths, ([] : List Bytes)) fun (rem, acc) =>
    PosixMachine.doneOr (A := (List Bytes × List Bytes) ⊕ Except Bytes (List Bytes)) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (PosixMachine.ofFree (resolveOptPathFree ctx extraRoot? p)).map fun r =>
            match r with
            | .error e => .inr (.error e)
            | .ok absP =>
              let nextAcc := if absP.isEmpty then acc else absP :: acc
              .inl (ps, nextAcc)

private def resolveExtraSrcDirFree (ctx : NodeRuntimeCtx) (rawDir : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  if rawDir.isEmpty then
    return .ok []
  else
    match ScopedRelPath.ofBytes rawDir with
    | none => return .error (utf8 "EXTRA_SRC_DIR_DENIED: must be safe relative path: " ++ rawDir)
    | some rel =>
      if rel.hasHiddenSegment then
        return .error (utf8 "EXTRA_SRC_DIR_HIDDEN_DENIED: " ++ rawDir)
      else
        let candNode := joinPath ctx.nodeDir rel.toBytes
        if ← tryOpenDirFree candNode then
          return .ok candNode
        else
          let candWs := joinPath ctx.workspaceDir rel.toBytes
          if ← tryOpenDirFree candWs then
            return .ok candWs
          else
            return .error (utf8 "EXTRA_SRC_DIR_NOT_FOUND: " ++ rawDir)

private def resolveExtraSrcDirsMachine (ctx : NodeRuntimeCtx) (rawDirs : List Bytes) :=
  PosixMachine.loop (rawDirs, ([] : List Bytes)) fun (rem, acc) =>
    PosixMachine.doneOr (A := (List Bytes × List Bytes) ⊕ Except Bytes (List Bytes)) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | d :: ds =>
        .inr <|
          (PosixMachine.ofFree (resolveExtraSrcDirFree ctx d)).map fun r =>
            match r with
            | .error e => .inr (.error e)
            | .ok absD =>
              let nextAcc := if absD.isEmpty then acc else absD :: acc
              .inl (ds, nextAcc)

/- ## Refuted-Snap Registry & Cognitive Stall Monitor Persistence -/

private def refutedSnapsPath (nodeDir : Bytes) : Bytes :=
  joinPath nodeDir (utf8 ".node/refuted_snaps.log")

private def taskSpecSnapsPath (nodeDir : Bytes) : Bytes :=
  joinPath nodeDir (utf8 ".node/task_spec_snaps.kv")

private def stallMonitorPath (nodeDir : Bytes) : Bytes :=
  joinPath nodeDir (utf8 ".node/stall_monitor.kv")

def parseRefutedSnaps (raw : Bytes) : RefutedSnapSet :=
  dedupBytes ((splitByte 10 raw).filterMap fun line =>
    let t := trimBytes line
    if t.isEmpty || t.head? == some 35 then none else some t)

def formatRefutedSnaps (snaps : RefutedSnapSet) : Bytes :=
  let clean := dedupBytes (snaps.filter fun s => !s.isEmpty)
  if clean.isEmpty then [] else joinLines clean ++ [10]

private def lookupAllKvBytes (k : Bytes) (kvs : List (Bytes × Bytes)) : List Bytes :=
  kvs.filterMap fun p => if p.1 == k && !p.2.isEmpty then some p.2 else none

private def formatKvPairs (kvs : List (Bytes × Bytes)) : Bytes :=
  let lines := kvs.filterMap fun (k, v) =>
    let ck := trimBytes (sanitizeLine k)
    let cv := trimBytes (sanitizeLine v)
    if ck.isEmpty || cv.isEmpty then none else some (ck ++ [61] ++ cv)
  if lines.isEmpty then [] else joinLines lines ++ [10]

private def parseBoolBytes (bs : Bytes) : Bool :=
  let t := lowerAsciiBytes (trimBytes bs)
  t == utf8 "true" || t == utf8 "1"

def parseStallMonitor (raw : Bytes) : StallMonitor :=
  let kvs := parseKvLines raw
  let natField (k : String) (dflt : Nat) : Nat :=
    match lookupKv k kvs >>= LojitaSys.Chassis.JsonRpc.parseNatBytes with
    | some n => n
    | none   => dflt
  let maxW := natField "maxStallWindows" 3
  { lastSealCount     := natField "lastSealCount" 0
    zeroGrowthWindows := natField "zeroGrowthWindows" 0
    refuteProbeActive := match lookupKv "refuteProbeActive" kvs with
                         | some v => parseBoolBytes v
                         | none   => false
    maxStallWindows   := if maxW == 0 then 3 else maxW }

def formatStallMonitor (m : StallMonitor) : Bytes :=
  utf8 "lastSealCount=" ++ natToBytes m.lastSealCount ++ [10] ++
  utf8 "zeroGrowthWindows=" ++ natToBytes m.zeroGrowthWindows ++ [10] ++
  utf8 "refuteProbeActive=" ++ (if m.refuteProbeActive then utf8 "true" else utf8 "false") ++ [10] ++
  utf8 "maxStallWindows=" ++ natToBytes m.maxStallWindows ++ [10]

def formatStallVerdict : StallVerdict → Bytes
  | .progressing        => utf8 "progressing"
  | .triggerRefuteProbe => utf8 "triggerRefuteProbe"
  | .tripCircuitBreaker => utf8 "tripCircuitBreaker"

private def loadRefutedSnapsMachine (nodeDir : Bytes) :=
  (readFileBytesMachine (refutedSnapsPath nodeDir)).map fun r =>
    match r with
    | .ok raw  => parseRefutedSnaps raw
    | .error _ => ([] : RefutedSnapSet)

private def recordTaskSpecSnapMachine (nodeDir taskKey specSnap : Bytes) :=
  let ck := trimBytes (sanitizeLine taskKey)
  let cs := trimBytes (sanitizeLine specSnap)
  PosixMachine.doneOr (A := Unit) <|
    if ck.isEmpty || cs.isEmpty then .inl ()
    else
      let p := taskSpecSnapsPath nodeDir
      .inr <|
        (readFileBytesMachine p).bind fun r =>
          let existing := match r with | .ok raw => parseKvLines raw | .error _ => []
          let already := existing.any fun pair => pair.1 == ck && pair.2 == cs
          PosixMachine.doneOr (A := Unit) <|
            if already then .inl ()
            else
              .inr <|
                (PosixMachine.ofFree (mkdirIfMissingFree (joinPath nodeDir (utf8 ".node")))).bind fun _ =>
                  (writeFileAtomicMachine p (formatKvPairs (existing ++ [(ck, cs)]))).map fun _ => ()

private def syncRefutedSnapsMachine (nodeDir : Bytes) (refutedEntries : List LedgerEntry) :=
  PosixMachine.doneOr (A := Unit) <|
    if refutedEntries.isEmpty then .inl ()
    else
      .inr <|
        (readFileBytesMachine (taskSpecSnapsPath nodeDir)).bind fun tRes =>
          (loadRefutedSnapsMachine nodeDir).bind fun existing =>
            let taskKvs := match tRes with | .ok raw => parseKvLines raw | .error _ => []
            let candSnaps : List Bytes :=
              refutedEntries.foldl (fun acc e =>
                let fromSeal :=
                  let sh := trimBytes (sanitizeLine e.modSeal.snapHash)
                  if sh.isEmpty then [] else [sh]
                let fromMap := lookupAllKvBytes (trimBytes (sanitizeLine e.key)) taskKvs
                acc ++ fromSeal ++ fromMap) []
            let newSnaps := dedupBytes (candSnaps.filter fun s => !s.isEmpty && admitSpecSnap existing s)
            PosixMachine.doneOr (A := Unit) <|
              if newSnaps.isEmpty then .inl ()
              else
                .inr <|
                  (PosixMachine.ofFree (mkdirIfMissingFree (joinPath nodeDir (utf8 ".node")))).bind fun _ =>
                    (writeFileAtomicMachine (refutedSnapsPath nodeDir)
                      (formatRefutedSnaps (existing ++ newSnaps))).map fun _ => ()

private def updateStallMonitorMachine (nodeDir : Bytes) (curSealCount : Nat) (isTimeout : Bool) :=
  let p := stallMonitorPath nodeDir
  (readFileBytesMachine p).bind fun r =>
    let curMon : StallMonitor :=
      match r with
      | .ok raw  => parseStallMonitor raw
      | .error _ => {}
    if isTimeout then
      let (nextMon, verdict) := stepStallMonitor curMon curSealCount
      eitherMachine <| .inl <|
        (PosixMachine.ofFree (mkdirIfMissingFree (joinPath nodeDir (utf8 ".node")))).bind fun _ =>
          (writeFileAtomicMachine p (formatStallMonitor nextMon)).map fun _ =>
            some (verdict, nextMon.zeroGrowthWindows)
    else
      eitherMachine <| .inr <|
        PosixMachine.doneOr (A := Option (StallVerdict × Nat)) <|
          if curSealCount > curMon.lastSealCount then
            let nextMon : StallMonitor := {
              curMon with
              lastSealCount     := curSealCount
              zeroGrowthWindows := 0
              refuteProbeActive := false
            }
            .inr <|
              (PosixMachine.ofFree (mkdirIfMissingFree (joinPath nodeDir (utf8 ".node")))).bind fun _ =>
                (writeFileAtomicMachine p (formatStallMonitor nextMon)).map fun _ => none
          else
            .inl none

/- ## Tool 1: `orch_spawn` -/

/-- Arguments for non-blockingly spawning an isolated asynchronous child node (`orch_spawn`). -/
structure OrchSpawnArgs where
  /-- Monotonic ledger key identifying this subtask. -/
  taskKey       : String
  /-- Task prompt delivered to the child node. -/
  prompt        : String
  /-- Sandbox kind: `"persist"` (default; retains `nodeRel`) or `"empty"` (ephemeral auto-cleaned sandbox). -/
  kind          : String := "persist"
  /-- Safe relative child directory under `$LOJITA_NODE_DIR` (required when `kind = "persist"`; rejects leading `/`, `..`, and hidden segments). -/
  nodeRel       : String := ""
  /-- Optional short branch label shown in wait/abort reports (defaults to `nodeRel` or `"branch"`). -/
  branchName    : String := ""
  /-- Target closure role ID for the child (defaults to closure `defaultLeafRole`; enforced against parent role delegation policy). -/
  childRole     : String := ""
  /-- Optional 64-hex `SystemClosure` hash to mount onto the child (defaults to parent closure). -/
  closureHash   : String := ""
  /-- Verification gate mode: `"solve"` (`Prove`, default) or `"refute"` (`Refute`). -/
  branchMode    : String := "solve"
  /-- Session continuity mode for persistent sandboxes: `"fresh"` (default) or `"resume"`. -/
  sessionMode   : String := "fresh"
  /-- Optional adapter backend override (`"agy"`, `"codex"`, or `"mock"`). -/
  backend       : String := ""
  /-- Optional model identifier forwarded to the child adapter (`LOJITA_MODEL`). -/
  model         : String := ""
  /-- Optional parent-owned immutable specification `.lean` file path (e.g. `spec/Goal.lean`). -/
  specFile      : String := ""
  /-- Optional fully qualified `MathSystem.Stmt` goal constant independently verified by the host. -/
  specGoalConst : String := ""
  /-- Optional default witness declaration constant name. -/
  witnessConst  : String := ""
  /-- Optional 64-hex specification `snapHash` checked against `.node/refuted_snaps.log` via `SafetyGate.admitSpecSnap` to prevent spec oscillation. -/
  specSnapHash  : String := ""
  /-- Optional dependency `.lean` paths in topological order. -/
  deps          : List String := []
  /-- Upstream ledger keys whose prior refutation short-circuits this spawn (`BLOCKED_BY_REFUTATION`). -/
  premises      : List String := []
  /-- Optional per-job hard deadline in milliseconds (`0` = no blind hard-kill deadline). -/
  timeoutMs     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def orchSpawnRunRaw (ctx : NodeRuntimeCtx) (args : OrchSpawnArgs) :=
  let taskKeyBs := trimBytes (utf8 args.taskKey)
  let promptBs := utf8 args.prompt
  let effKind := if args.kind.isEmpty then "persist" else args.kind
  let effBranchMode := if args.branchMode.isEmpty then "solve" else args.branchMode
  let effSessionMode := if args.sessionMode.isEmpty then "fresh" else args.sessionMode
  let specSnapBs := trimBytes (utf8 args.specSnapHash)
  PosixMachine.doneOr (A := ToolOutcome) <|
    if taskKeyBs.isEmpty || promptBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: taskKey and prompt are required")
    else if effKind != "persist" && effKind != "empty" then
      .inl (ToolOutcome.errStr "INVALID_ARG: kind must be \"persist\" or \"empty\"")
    else if effBranchMode != "solve" && effBranchMode != "refute" then
      .inl (ToolOutcome.errStr "INVALID_ARG: branchMode must be \"solve\" or \"refute\"")
    else if effSessionMode != "fresh" && effSessionMode != "resume" then
      .inl (ToolOutcome.errStr "INVALID_ARG: sessionMode must be \"fresh\" or \"resume\"")
    else
      let isEmpty := effKind == "empty"
      let dirRes : Except Bytes Bytes :=
        if isEmpty then .ok []
        else if args.nodeRel.isEmpty then
          .error (utf8 "MISSING_ARG: nodeRel is required when kind=\"persist\" (or set kind=\"empty\")")
        else
          match ScopedRelPath.ofString args.nodeRel with
          | none => .error (utf8 "NODE_REL_DENIED: must be safe relative child dir: " ++ utf8 args.nodeRel)
          | some rel =>
            if rel.hasHiddenSegment then
              .error (utf8 "NODE_REL_HIDDEN_DENIED: " ++ utf8 args.nodeRel)
            else
              .ok (joinPath ctx.nodeDir rel.toBytes)
      match dirRes with
      | .error e => .inl (ToolOutcome.err e)
      | .ok childAbs =>
        .inr <|
          (PosixMachine.doneOr (A := Bool) <|
            if specSnapBs.isEmpty then .inl true
            else
              .inr <| (loadRefutedSnapsMachine ctx.nodeDir).map fun refuted =>
                admitSpecSnap refuted specSnapBs
          ).bind fun admitted =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              if !admitted then
                .inl (ToolOutcome.err (
                  utf8 "REFUTED_SNAP_OSCILLATION_BLOCKED: specSnapHash=" ++ specSnapBs))
              else
                .inr <|
                  (PosixMachine.ofFree (resolveOptPathFree ctx none (utf8 args.specFile))).bind fun specRes =>
                    PosixMachine.doneOr (A := ToolOutcome) <|
                      match specRes with
                      | .error e => .inl (ToolOutcome.err e)
                      | .ok specAbs =>
                        .inr <|
                          (resolveOptPathListMachine ctx none (args.deps.map utf8)).bind fun depRes =>
                            PosixMachine.doneOr (A := ToolOutcome) <|
                              match depRes with
                              | .error e => .inl (ToolOutcome.err e)
                              | .ok depAbs =>
                                let cfg := mkOrchCfg ctx args.timeoutMs
                                let effName :=
                                  if !args.branchName.isEmpty then args.branchName
                                  else if !args.nodeRel.isEmpty then args.nodeRel
                                  else "branch"
                                let br : SysBranchSpec := {
                                  name          := utf8 effName
                                  role          := utf8 effBranchMode
                                  childRole     := utf8 args.childRole
                                  closureHash   := utf8 args.closureHash
                                  kind          := utf8 effKind
                                  dir           := childAbs
                                  mode          := utf8 effSessionMode
                                  backend       := utf8 args.backend
                                  model         := utf8 args.model
                                  promptFile    := []
                                  specFile      := specAbs
                                  specGoalConst := utf8 args.specGoalConst
                                  witness       := utf8 args.witnessConst
                                  deps          := depAbs
                                  scenarioFile  := []
                                }
                                .inr <|
                                  (spawnAsyncJobMachine cfg ctx.nodeDir taskKeyBs promptBs
                                    (args.premises.map utf8) depAbs br).bind fun out =>
                                    PosixMachine.doneOr (A := ToolOutcome) <|
                                      if out.isError || specSnapBs.isEmpty then
                                        .inl out
                                      else
                                        .inr <|
                                          (recordTaskSpecSnapMachine ctx.nodeDir taskKeyBs specSnapBs).map fun () => out

/-- Opaque nominal state wrapper for `orchSpawnTool`. -/
inductive OrchSpawnState where
  | mk (inner : stateOf (orchSpawnRunRaw dummyCtx default))

private def orchSpawnRun (ctx : NodeRuntimeCtx) (args : OrchSpawnArgs) :
    PosixMachine CoreCaps OrchSpawnState ToolOutcome :=
  boxMachine OrchSpawnState.mk (fun | .mk x => x) (orchSpawnRunRaw ctx args)

/-- Non-blockingly spawn an isolated asynchronous child node process group with `SafetyGate.admitSpecSnap` oscillation guard and zero blind hard-kill defaults. -/
def orchSpawnTool :=
  NativeToolDef.mk "orch_spawn" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    orchSpawnRun

/- ## Tool 2: `orch_wait` -/

/-- Arguments for multiplexed non-destructive `ppoll` waiting over asynchronous child jobs (`orch_wait`). -/
structure OrchWaitArgs where
  /-- Wait policy: `"any"` (default; returns on first finished job) or `"all"` (waits until all target jobs finish or `waitMs` elapses). -/
  waitMode             : String := "any"
  /-- Optional subset of `jobId`s to wait on (empty waits on all active jobs). -/
  jobIds               : List String := []
  /-- Non-destructive soft check-in window in milliseconds (default `30000`; never kills still-running jobs on expiry). -/
  waitMs               : Nat := 30000
  /-- When an awaited job wins its `taskKey`, atomically `-SIGKILL` + `childReap` sibling jobs sharing the same `taskKey` (default `true`). -/
  preemptSiblingsOnWin : Bool := true
  deriving Repr, DecidableEq, Inhabited

private def orchWaitRunRaw (ctx : NodeRuntimeCtx) (args : OrchWaitArgs) :=
  let modeNorm := lowerAsciiBytes (trimBytes (utf8 args.waitMode))
  PosixMachine.doneOr (A := ToolOutcome) <|
    if !modeNorm.isEmpty && modeNorm != utf8 "any" && modeNorm != utf8 "all" then
      .inl (ToolOutcome.errStr "INVALID_ARG: waitMode must be \"any\" or \"all\"")
    else
      let cfg := mkOrchCfg ctx 0
      let waitAll := modeNorm == utf8 "all"
      let effWaitMs := if args.waitMs == 0 then 30000 else args.waitMs
      .inr <|
        (waitAsyncJobsMachine cfg ctx.nodeDir (args.jobIds.map utf8)
          waitAll effWaitMs args.preemptSiblingsOnWin).bind fun waitOut =>
          (loadNodeStateMachine ctx.nodeDir).bind fun hostSt =>
            (syncRefutedSnapsMachine ctx.nodeDir hostSt.ledger.refuted).bind fun () =>
              let curSealCount := hostSt.ledger.solved.length + hostSt.ledger.refuted.length
              let waitText := waitOut.textBytes
              let isTimeout := containsSubstr (utf8 "WAIT_TIMEOUT_STILL_RUNNING") waitText
              (updateStallMonitorMachine ctx.nodeDir curSealCount isTimeout).map fun monRes? =>
                match monRes? with
                | none => waitOut
                | some (verdict, zgw) =>
                  let sep : Bytes :=
                    if waitText.isEmpty || waitText.getLast? == some 10 then [] else [10]
                  let line : Bytes :=
                    utf8 "[STALL_MONITOR verdict=" ++ formatStallVerdict verdict ++
                    utf8 " zeroGrowthWindows=" ++ natToBytes zgw ++ utf8 "]\n"
                  { isError := waitOut.isError, text := waitText ++ sep ++ line }

/-- Opaque nominal state wrapper for `orchWaitTool`. -/
inductive OrchWaitState where
  | mk (inner : stateOf (orchWaitRunRaw dummyCtx default))

private def orchWaitRun (ctx : NodeRuntimeCtx) (args : OrchWaitArgs) :
    PosixMachine CoreCaps OrchWaitState ToolOutcome :=
  boxMachine OrchWaitState.mk (fun | .mk x => x) (orchWaitRunRaw ctx args)

/-- Multiplexed `ppoll` wait over async child jobs with atomic same-`taskKey` sibling preemption, `.node/stall_monitor.kv` cognitive stall detection (`SafetyGate.stepStallMonitor`), and `.node/refuted_snaps.log` synchronization. -/
def orchWaitTool :=
  NativeToolDef.mk "orch_wait" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    orchWaitRun

/- ## Tool 3: `orch_abort` -/

/-- Arguments for explicitly aborting running asynchronous child jobs (`orch_abort`). -/
structure OrchAbortArgs where
  /-- Specific `jobId`(s) to terminate. -/
  jobIds : List String := []
  /-- If `true` (and `jobIds` empty), abort all currently running async jobs owned by this node. -/
  all    : Bool := false
  /-- Reason recorded in job history (default `"ABORTED_BY_PARENT"`). -/
  reason : String := "ABORTED_BY_PARENT"
  deriving Repr, DecidableEq, Inhabited

private def orchAbortRun (ctx : NodeRuntimeCtx) (args : OrchAbortArgs) :
    PosixMachine CoreCaps AbortJobState ToolOutcome :=
  let cfg := mkOrchCfg ctx 0
  let effReason := if args.reason.isEmpty then "ABORTED_BY_PARENT" else args.reason
  abortAsyncJobsMachine cfg ctx.nodeDir (args.jobIds.map utf8) args.all (utf8 effReason)

/-- Explicitly terminate running async child process groups (`-SIGKILL` + `childReap`), clean ephemeral sandboxes, and report salvaged ledger entry counts. -/
def orchAbortTool :=
  NativeToolDef.mk "orch_abort" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    orchAbortRun

/- ## Tool 4: `orch_harvest` -/

/-- Operation mode for `orch_harvest`: kernel-verified module harvest or dynamic `SystemClosure` assembly. -/
inductive OrchHarvestAction where
  | harvestMod
  | assembleClosure
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for harvesting a kernel-sealed child module or assembling a dynamic `SystemClosure` (`orch_harvest`). -/
structure OrchHarvestArgs where
  /-- Operation mode: `harvestMod` (default) or `assembleClosure`. -/
  action       : OrchHarvestAction := .harvestMod
  /-- For `harvestMod`: safe relative child node directory under `$LOJITA_NODE_DIR` (e.g. `nodes/patch_a`; rejects leading `/`, `..`, and hidden segments). -/
  childNodeRel : String := ""
  /-- For `harvestMod`: safe relative `.lean` path under `<childNodeRel>/src/` (e.g. `Foo/Bar.lean`). -/
  childSrcRel  : String := ""
  /-- For `harvestMod`: optional target relative `.lean` path under `$LOJITA_NODE_DIR/src/` (defaults to `childSrcRel`). -/
  destSrcRel   : String := ""
  /-- For `harvestMod`: optional extra `.lean` dependency paths for `lojita-kerneld` verification before harvesting. -/
  deps         : List String := []
  /-- For `assembleClosure`: safe relative `.lean` profile/recipe file path. -/
  recipeFile   : String := ""
  /-- For `assembleClosure`: fully qualified `AssembledSystem` / `SystemProfile` declaration name. -/
  declName     : String := ""
  /-- For `assembleClosure`: optional extra source directories passed via `--extra-src-dir`. -/
  extraSrcDirs : List String := []
  deriving Repr, DecidableEq, Inhabited

private def harvestModRun (ctx : NodeRuntimeCtx) (args : OrchHarvestArgs) :=
  PosixMachine.doneOr (A := ToolOutcome) <|
    if args.childNodeRel.isEmpty || args.childSrcRel.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: childNodeRel and childSrcRel are required for harvestMod")
    else
      match ScopedRelPath.ofString args.childNodeRel with
      | none =>
        .inl (ToolOutcome.err (utf8 "HARVEST_CHILD_NODE_REL_DENIED: " ++ utf8 args.childNodeRel))
      | some cnRel =>
        if cnRel.hasHiddenSegment then
          .inl (ToolOutcome.err (utf8 "HARVEST_CHILD_NODE_REL_HIDDEN_DENIED: " ++ utf8 args.childNodeRel))
        else
          match parseSrcRelPath (utf8 args.childSrcRel) with
          | none =>
            .inl (ToolOutcome.err (utf8 "HARVEST_CHILD_SRC_REL_DENIED: " ++ utf8 args.childSrcRel))
          | some csRel =>
            if !endsWithBytes (utf8 ".lean") csRel.toBytes then
              .inl (ToolOutcome.err (utf8 "HARVEST_NON_LEAN_DENIED: " ++ utf8 args.childSrcRel))
            else
              let dstRes : Except Bytes ScopedRelPath :=
                if args.destSrcRel.isEmpty then .ok csRel
                else
                  match parseSrcRelPath (utf8 args.destSrcRel) with
                  | none => .error (utf8 "HARVEST_DEST_SRC_REL_DENIED: " ++ utf8 args.destSrcRel)
                  | some dr =>
                    if !endsWithBytes (utf8 ".lean") dr.toBytes then
                      .error (utf8 "HARVEST_DEST_NON_LEAN_DENIED: " ++ utf8 args.destSrcRel)
                    else .ok dr
              match dstRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok dstRel =>
                let childNodeAbs := joinPath ctx.nodeDir cnRel.toBytes
                let childSrcAbs := joinPath (joinPath childNodeAbs (utf8 "src")) csRel.toBytes
                .inr <|
                  (loadEffectiveRoleManifestMachine ctx).bind fun rm =>
                    (resolveOptPathListMachine ctx (some childNodeAbs) (args.deps.map utf8)).bind fun depRes =>
                      PosixMachine.doneOr (A := ToolOutcome) <|
                        match depRes with
                        | .error e => .inl (ToolOutcome.err e)
                        | .ok depAbs =>
                          .inr <|
                            (readFileBytesMachine childSrcAbs).bind fun r1 =>
                              PosixMachine.doneOr (A := ToolOutcome) <|
                                match r1 with
                                | .error _ =>
                                  .inl (ToolOutcome.err (utf8 "HARVEST_CHILD_SRC_NOT_FOUND: " ++ childSrcAbs))
                                | .ok srcBytes1 =>
                                  let gate : TypedWorldGateSpec := {
                                    mathSysMod        := rm.mathSysMod
                                    mathSysDecl       := rm.mathSysDecl
                                    worldPreludeFiles := rm.worldPreludeFiles
                                    specFile          := []
                                    specGoalConst     := []
                                    candFile          := childSrcAbs
                                    candWitnessConst  := []
                                    extraDepFiles     := depAbs
                                    nodeDir           := childNodeAbs
                                    autoDeps          := true
                                    mode              := .prove
                                  }
                                  .inr <|
                                    (verifyTypedWorldGate ctx.kernelSock ctx.workspaceDir gate).bind fun vRes =>
                                      PosixMachine.doneOr (A := ToolOutcome) <|
                                        match vRes with
                                        | .error e =>
                                          .inl (ToolOutcome.err (utf8 "HARVEST_VERIFY_REJECTED: " ++ e))
                                        | .ok mSeal =>
                                          .inr <|
                                            (readFileBytesMachine childSrcAbs).bind fun r2 =>
                                              PosixMachine.doneOr (A := ToolOutcome) <|
                                                match r2 with
                                                | .error _ =>
                                                  .inl (ToolOutcome.err (utf8 "HARVEST_REREAD_FAILED: " ++ childSrcAbs))
                                                | .ok srcBytes2 =>
                                                  if srcBytes2 != srcBytes1 then
                                                    .inl (ToolOutcome.errStr
                                                      "HARVEST_CONCURRENT_MODIFICATION: child source changed during verification")
                                                  else
                                                    .inr <|
                                                      (PosixMachine.ofFree (mkdirParentsFree (joinPath ctx.nodeDir (utf8 "src")))).bind fun dRes =>
                                                        PosixMachine.doneOr (A := ToolOutcome) <|
                                                          match dRes with
                                                          | .error e => .inl (ToolOutcome.err e)
                                                          | .ok () =>
                                                            .inr <|
                                                              (writeSrcFileMachine ctx.nodeDir dstRel.toBytes srcBytes1).map fun wRes =>
                                                                match wRes with
                                                                | .error e =>
                                                                  ToolOutcome.err (utf8 "HARVEST_WRITE_FAILED: " ++ e)
                                                                | .ok writtenRel =>
                                                                  ToolOutcome.ok (
                                                                    utf8 "OK_HARVESTED mod=" ++ mSeal.modName ++
                                                                    utf8 " snap=" ++ mSeal.snapHash ++
                                                                    utf8 " dst=" ++ writtenRel)

private def exitCodeOfReap (cr : ChildReap) : Nat :=
  match cr.status with
  | .exited c   => c
  | .signaled s => 128 + s

private def waitPidFdMonotonicMachine (cfd : Fd) (t0Ms : Nat) (sliceMs : Nat := 30000) :=
  let effSlice := if sliceMs == 0 then 30000 else sliceMs
  PosixMachine.loop (t0Ms + effSlice) fun sliceDeadline =>
    PosixMachine.ofFree (A := Nat ⊕ Nat) do
      let curMs ← readClockMsFree
      let remMs := monotonicRemMs curMs sliceDeadline
      if remMs == 0 then
        let rTry : Ret (Option ChildReap) ←
          FreeSys.call (PolyOp.observe (.childReap cfd true)).toSys hProc
        match rTry with
        | .ok (some cr) => return .inr (exitCodeOfReap cr)
        | .err .ECHILD  => return .inr 1
        | _             => return .inl (curMs + effSlice)
      else
        let pRes : Ret (List Nat) ←
          FreeSys.call (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some remMs) false)).toSys hIo
        match pRes with
        | .err .EINTR =>
          return .inl sliceDeadline
        | .ok (m :: _) =>
          if m != 0 then
            let rDone : Ret (Option ChildReap) ←
              FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
            match rDone with
            | .ok (some cr) => return .inr (exitCodeOfReap cr)
            | .err .EINTR   => return .inl sliceDeadline
            | _             => return .inr 1
          else
            let afterMs ← readClockMsFree
            return .inl (afterMs + effSlice)
        | _ =>
          let rDone : Ret (Option ChildReap) ←
            FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
          match rDone with
          | .ok (some cr) => return .inr (exitCodeOfReap cr)
          | .err .EINTR   => return .inl sliceDeadline
          | _             => return .inr 1

private def spawnAssemblerClosureMachine (ctx : NodeRuntimeCtx) (recipeAbs declBs : Bytes)
    (ceilingScopes extraDirs : List Bytes) :=
  let effSock :=
    if ctx.kernelSock.isEmpty then joinPath ctx.workspaceDir (utf8 ".lojita/kerneld.sock")
    else ctx.kernelSock
  let effCas :=
    if ctx.casDir.isEmpty then joinPath ctx.workspaceDir (utf8 ".lojita/cas")
    else ctx.casDir
  let ceilingCsv := joinComma ceilingScopes
  let extraFlags : List Bytes :=
    extraDirs.foldl (fun acc d => acc ++ [utf8 "--extra-src-dir", d]) []
  (PosixMachine.ofFree (A := Except Bytes (Fd × Bytes × Bytes × Nat)) do
    let _ ← ensureNodeDirsFree ctx.nodeDir
    let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
    let t0Ns := match cRes with | .ok n => n | _ => 0
    let stamp := natToBytes t0Ns
    let outPath := joinPath ctx.nodeDir (utf8 ".node/tmp/orch_asm_out_" ++ stamp ++ utf8 ".tmp")
    let errPath := joinPath ctx.nodeDir (utf8 ".node/tmp/orch_asm_err_" ++ stamp ++ utf8 ".tmp")
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8 "/dev/null") rFlags 0)).toSys hFs
    let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
    let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
    match iRes, oRes, eRes with
    | .ok ifd, .ok ofd, .ok efd =>
      let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let parentEnv := match envRes with | .ok xs => xs | _ => []
      let effAsmBin :=
        if !ctx.assemblerBinPath.isEmpty then ctx.assemblerBinPath
        else
          let fromEnv := trimBytes (envGet parentEnv "LOJITA_ASSEMBLER_BIN")
          if !fromEnv.isEmpty then fromEnv
          else joinPath ctx.workspaceDir (utf8 ".lojita/lojita-assembler")
      let argv : List Bytes :=
        [ effAsmBin,
          utf8 "assemble",
          recipeAbs,
          declBs,
          utf8 "--sock", effSock,
          utf8 "--cas", effCas,
          utf8 "--ceiling-scopes", ceilingCsv,
          utf8 "--materialize" ] ++ extraFlags
      let fullEnv := mergeEnv parentEnv [
        (utf8 "LOJITA_WORKSPACE",   ctx.workspaceDir),
        (utf8 "LOJITA_KERNEL_SOCK", effSock),
        (utf8 "LOJITA_CAS_DIR",     effCas),
        (utf8 "LOJITA_NODE_DIR",    ctx.nodeDir)
      ]
      let spec : SpawnSpec := {
        program         := effAsmBin
        argv            := argv
        envOverride     := some fullEnv
        cwd             := some ctx.workspaceDir
        fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
        newProcessGroup := true
      }
      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
      match chRes with
      | .ok cfd => return .ok (cfd, outPath, errPath, t0Ns / 1000000)
      | _ =>
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
        return .error (utf8 "SPAWN_ASSEMBLER_FAILED: " ++ effAsmBin)
    | ri, ro, re =>
      match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      return .error (utf8 "ASSEMBLER_OPEN_IO_FAILED")
  ).bind fun spRes =>
    PosixMachine.doneOr (A := ToolOutcome) <|
      match spRes with
      | .error e => .inl (ToolOutcome.err e)
      | .ok (cfd, outPath, errPath, t0Ms) =>
        .inr <|
          (waitPidFdMonotonicMachine cfd t0Ms 30000).bind fun code =>
            (PosixMachine.ofFree (A := Nat) do
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let t1Ms ← readClockMsFree
              return if t1Ms >= t0Ms then t1Ms - t0Ms else 0
            ).bind fun dt =>
              (readFileBytesMachine outPath).bind fun oRead =>
                (readFileBytesMachine errPath).bind fun eRead =>
                  PosixMachine.ofFree (A := ToolOutcome) do
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                    let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                    let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                    if code == 0 then
                      return ToolOutcome.ok (
                        outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs))
                    else
                      return ToolOutcome.err (
                        utf8 "ASSEMBLE_CLOSURE_FAILED exit=" ++ natToBytes code ++
                        utf8 " elapsedMs=" ++ natToBytes dt ++ [10] ++
                        outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs))

private def assembleClosureRun (ctx : NodeRuntimeCtx) (args : OrchHarvestArgs) :=
  let recipeRaw := utf8 args.recipeFile
  let declBs := trimBytes (utf8 args.declName)
  PosixMachine.doneOr (A := ToolOutcome) <|
    if recipeRaw.isEmpty || declBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: recipeFile and declName are required for assembleClosure")
    else
      .inr <|
        (loadParentCeilingScopesMachine ctx).bind fun ceilRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match ceilRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok ceilingScopes =>
              .inr <|
                (PosixMachine.ofFree (resolveOptPathFree ctx none recipeRaw)).bind fun rRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match rRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok recipeAbs =>
                      .inr <|
                        (resolveExtraSrcDirsMachine ctx (args.extraSrcDirs.map utf8)).bind fun dRes =>
                          PosixMachine.doneOr (A := ToolOutcome) <|
                            match dRes with
                            | .error e => .inl (ToolOutcome.err e)
                            | .ok extraDirs =>
                              .inr <|
                                spawnAssemblerClosureMachine ctx recipeAbs declBs ceilingScopes extraDirs

private def orchHarvestRunRaw (ctx : NodeRuntimeCtx) (args : OrchHarvestArgs) :=
  eitherMachine <|
    match args.action with
    | .harvestMod      => .inl (harvestModRun ctx args)
    | .assembleClosure => .inr (assembleClosureRun ctx args)

/-- Opaque nominal state wrapper for `orchHarvestTool`. -/
inductive OrchHarvestState where
  | mk (inner : stateOf (orchHarvestRunRaw dummyCtx default))

private def orchHarvestRun (ctx : NodeRuntimeCtx) (args : OrchHarvestArgs) :
    PosixMachine CoreCaps OrchHarvestState ToolOutcome :=
  boxMachine OrchHarvestState.mk (fun | .mk x => x) (orchHarvestRunRaw ctx args)

/-- Kernel-verified child module harvester (`harvestMod`) and privilege-bounded dynamic `SystemClosure` assembler (`assembleClosure`) with `SafetyGate.monotonicRemMs` `EINTR`-safe polling. -/
def orchHarvestTool :=
  NativeToolDef.mk "orch_harvest" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    orchHarvestRun

end LojitaSys.Orch.DefaultAsync.Impl
