import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Catalog.RefereeTools
open LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs
open LojitaSys.Closure.Spec LojitaSys.Component.Spec
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs LojitaSys.Chassis.CheckpointServer LojitaSys.Chassis.OrchEngine

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def defaultFallbackRoleManifest : RoleManifest where
  roleId            := utf8 "leaf_closed"
  allowedChildRoles := []
  allowedScopeKinds := [utf8 "metaPerception", utf8 "metaSrcEdit", utf8 "metaReferee"]
  mathSysId         := utf8 "constructive"
  mathSysMod        := utf8 "LojitaSys.MathSystem.Base"
  mathSysDecl       := utf8 "LojitaSys.MathSystem.Base.taskMathSystem"
  worldPreludeFiles := [utf8 "LojitaKernel/Kernel.lean", utf8 "LojitaSys/MathSystem/Base.lean"]
  allowedObjImports := [utf8 "LojitaCtx", utf8 "LojitaKernel", utf8 "LojitaSys"]
  defaultBackend    := utf8 "codex"
  defaultTimeoutMs  := 600000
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

private def resolveNodeOrWsPathFree (ctx : NodeRuntimeCtx) (rawPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  match resolveAllowedReadPath rawPath with
  | some (.nodeSrc (some rel)) =>
    return .ok (joinPath (joinPath ctx.nodeDir (utf8 "src")) rel.toBytes)
  | some (.nodeSpec (some rel)) =>
    return .ok (joinPath (joinPath ctx.nodeDir (utf8 "spec")) rel.toBytes)
  | some (.ambient rootRel (some rel)) =>
    return .ok (joinPath (joinPath ctx.workspaceDir rootRel) rel.toBytes)
  | _ =>
    match ScopedRelPath.ofBytes rawPath with
    | none => return .error (utf8 "REFEREE_PATH_DENIED: must be safe relative path: " ++ rawPath)
    | some rel =>
      if rel.hasHiddenSegment then
        return .error (utf8 "REFEREE_HIDDEN_PATH_DENIED: " ++ rawPath)
      else
        let candNode := joinPath ctx.nodeDir rel.toBytes
        let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
        match ← FreeSys.call (PolyOp.acquire (.openFile none candNode rFlags 0)).toSys hFs with
        | .ok fd =>
          let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
          return .ok candNode
        | _ =>
          let candWs := joinPath ctx.workspaceDir rel.toBytes
          match ← FreeSys.call (PolyOp.acquire (.openFile none candWs rFlags 0)).toSys hFs with
          | .ok fd =>
            let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
            return .ok candWs
          | _ =>
            return .error (utf8 "REFEREE_FILE_NOT_FOUND: " ++ rawPath)

private def resolvePathListFree (ctx : NodeRuntimeCtx) :
    List Bytes → FreeSys CoreCaps (Except Bytes (List Bytes))
  | [] => return .ok []
  | p :: ps => do
    match ← resolveNodeOrWsPathFree ctx p with
    | .error e => return .error e
    | .ok absP =>
      match ← resolvePathListFree ctx ps with
      | .error e   => return .error e
      | .ok restPs => return .ok (absP :: restPs)

private def resolveOptionalSpecFree (ctx : NodeRuntimeCtx) (specRaw specGoalConst : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  if !specRaw.isEmpty then
    resolveNodeOrWsPathFree ctx specRaw
  else if !specGoalConst.isEmpty then
    let defaultSpec := joinPath ctx.nodeDir (utf8 "spec/Goal.lean")
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none defaultSpec rFlags 0)).toSys hFs with
    | .ok fd =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .ok defaultSpec
    | _ => return .ok []
  else
    return .ok []

/-- Arguments for verifying a Lean 4 module (and optional typed `MathSystem.Prove` witness) via `lojita-kerneld`. -/
structure VerifyModArgs where
  /-- Safe relative path to the target Lean 4 module (e.g. `src/Solution.lean`). -/
  file          : String
  /-- Automatically resolve transitive local `src/`/`spec/` and workspace `import` dependencies in topological order (default `true`). -/
  autoDeps      : Bool := true
  /-- Optional extra dependency `.lean` files in topological order (world prelude files from `role.manifest` and auto-discovered imports are prepended automatically). -/
  deps          : List String := []
  /-- Optional specification `.lean` file path (e.g. `spec/Goal.lean`) defining `specGoalConst`. -/
  specFile      : String := ""
  /-- Optional fully qualified statement constant of type `(<mathSys>).Stmt` checked via typed `(<mathSys>).Prove (<specGoalConst>) := <witnessConst>`. -/
  specGoalConst : String := ""
  /-- Optional fully qualified proof witness constant checked against `specGoalConst`. -/
  witnessConst  : String := ""
  deriving Repr, DecidableEq, Inhabited

private def verifyModRun (ctx : NodeRuntimeCtx) (args : VerifyModArgs) :=
  let fileRaw := utf8 args.file
  let specRaw := utf8 args.specFile
  let specGoal := utf8 args.specGoalConst
  let witConst := utf8 args.witnessConst
  let depRaws := args.deps.map utf8
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fileRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file is required")
    else
      .inr <|
        (loadEffectiveRoleManifestMachine ctx).bind fun rm =>
          (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × List Bytes)) do
            match ← resolveNodeOrWsPathFree ctx fileRaw with
            | .error e => return .error e
            | .ok candAbs =>
              match ← resolveOptionalSpecFree ctx specRaw specGoal with
              | .error e => return .error e
              | .ok specAbs =>
                match ← resolvePathListFree ctx depRaws with
                | .error e => return .error e
                | .ok extraDepAbs =>
                  return .ok (candAbs, specAbs, extraDepAbs)
          ).bind fun pRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match pRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok (candAbs, specAbs, extraDepAbs) =>
                let gate : TypedWorldGateSpec := {
                  mathSysMod        := rm.mathSysMod
                  mathSysDecl       := rm.mathSysDecl
                  worldPreludeFiles := rm.worldPreludeFiles
                  specFile          := specAbs
                  specGoalConst     := specGoal
                  candFile          := candAbs
                  candWitnessConst  := witConst
                  extraDepFiles     := extraDepAbs
                  nodeDir           := ctx.nodeDir
                  autoDeps          := args.autoDeps
                  mode              := .prove
                }
                .inr <|
                  (verifyTypedWorldGate ctx.kernelSock ctx.workspaceDir gate).map fun r =>
                    match r with
                    | .ok mSeal =>
                      ToolOutcome.ok (
                        utf8 "OK_MOD mod=" ++ mSeal.modName ++
                        utf8 " snap=" ++ mSeal.snapHash ++
                        utf8 " world=" ++ rm.mathSysId)
                    | .error e =>
                      ToolOutcome.err (utf8 "VERIFY_REJECTED: " ++ e)

/-- Verify a Lean 4 module over `AF_UNIX` `lojita-kerneld` (`checkModule`) -> `ModSeal`.
    Ambient imports (`LojitaCtx.*`, `Mathlib.<Sub>.*`, `Std.*`, `Batteries.*`), `role.manifest` world preludes, and transitive local `src/`/`spec/`/workspace `import` dependencies resolve automatically (`autoDeps = true` by default).
    When `specGoalConst` and `witnessConst` are provided, also kernel-checks `(<mathSys>).Prove (<specGoalConst>) := <witnessConst>` with full dependent typing and zero raw string splicing. -/
def verifyModTool :=
  NativeToolDef.mk "lojita_verify_mod" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    verifyModRun

/-- Arguments for verifying a typed `MathSystem.Refute` (`Points goal → False`) countermodel or impossibility proof via `lojita-kerneld`. -/
structure VerifyRefuteArgs where
  /-- Safe relative path to the refutation Lean 4 module (e.g. `src/Refute.lean`). -/
  file          : String
  /-- Fully qualified refutation theorem constant proving `(<mathSys>).Refute (<specGoalConst>)` (i.e. witness fiber emptiness `→ False`). -/
  witnessConst  : String
  /-- Automatically resolve transitive local `src/`/`spec/` and workspace `import` dependencies in topological order (default `true`). -/
  autoDeps      : Bool := true
  /-- Optional specification `.lean` file path (e.g. `spec/Goal.lean`) defining `specGoalConst`. -/
  specFile      : String := ""
  /-- Optional fully qualified statement constant of type `(<mathSys>).Stmt` checked via typed `(<mathSys>).Refute (<specGoalConst>) := <witnessConst>`. -/
  specGoalConst : String := ""
  /-- Optional extra dependency `.lean` files in topological order (world prelude files from `role.manifest` and auto-discovered imports are prepended automatically). -/
  deps          : List String := []
  deriving Repr, DecidableEq, Inhabited

private def verifyRefuteRun (ctx : NodeRuntimeCtx) (args : VerifyRefuteArgs) :=
  let fileRaw := utf8 args.file
  let witConst := utf8 args.witnessConst
  let specRaw := utf8 args.specFile
  let specGoal := utf8 args.specGoalConst
  let depRaws := args.deps.map utf8
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fileRaw.isEmpty || witConst.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file and witnessConst are required")
    else
      .inr <|
        (loadEffectiveRoleManifestMachine ctx).bind fun rm =>
          (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × List Bytes)) do
            match ← resolveNodeOrWsPathFree ctx fileRaw with
            | .error e => return .error e
            | .ok candAbs =>
              match ← resolveOptionalSpecFree ctx specRaw specGoal with
              | .error e => return .error e
              | .ok specAbs =>
                match ← resolvePathListFree ctx depRaws with
                | .error e => return .error e
                | .ok extraDepAbs =>
                  return .ok (candAbs, specAbs, extraDepAbs)
          ).bind fun pRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match pRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok (candAbs, specAbs, extraDepAbs) =>
                let gate : TypedWorldGateSpec := {
                  mathSysMod        := rm.mathSysMod
                  mathSysDecl       := rm.mathSysDecl
                  worldPreludeFiles := rm.worldPreludeFiles
                  specFile          := specAbs
                  specGoalConst     := specGoal
                  candFile          := candAbs
                  candWitnessConst  := witConst
                  extraDepFiles     := extraDepAbs
                  nodeDir           := ctx.nodeDir
                  autoDeps          := args.autoDeps
                  mode              := .refute
                }
                .inr <|
                  (verifyTypedWorldGate ctx.kernelSock ctx.workspaceDir gate).map fun r =>
                    match r with
                    | .ok mSeal =>
                      ToolOutcome.ok (
                        utf8 "OK_REFUTE mod=" ++ mSeal.modName ++
                        utf8 " snap=" ++ mSeal.snapHash ++
                        utf8 " world=" ++ rm.mathSysId)
                    | .error e =>
                      ToolOutcome.err (utf8 "REFUTE_REJECTED: " ++ e)

/-- Verify a formal refutation theorem via resident `lojita-kerneld` using the role's typed `(<mathSys>).Refute (<specGoalConst>) := <witnessConst>` gate (`Points goal → False`, zero raw type-string splicing, automatic local `import` resolution). -/
def verifyRefuteTool :=
  NativeToolDef.mk "lojita_verify_refute" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    verifyRefuteRun

/-- Arguments for pure closed-world evaluation of a verified declaration via `lojita-kerneld evalFast`. -/
structure EvalClosedArgs where
  /-- Safe relative path to the Lean 4 module containing `declName` (e.g. `src/Check.lean`). -/
  file     : String
  /-- Fully qualified closed declaration name to evaluate in pure memory (zero host syscalls). -/
  declName : String
  /-- Automatically resolve transitive local `src/`/`spec/` and workspace `import` dependencies in topological order (default `true`). -/
  autoDeps : Bool := true
  /-- Optional extra dependency `.lean` files in topological order. -/
  deps     : List String := []
  deriving Repr, DecidableEq, Inhabited

private def evalClosedRun (ctx : NodeRuntimeCtx) (args : EvalClosedArgs) :=
  let fileRaw := utf8 args.file
  let declBs := utf8 args.declName
  let depRaws := args.deps.map utf8
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fileRaw.isEmpty || declBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file and declName are required")
    else
      .inr <|
        (loadEffectiveRoleManifestMachine ctx).bind fun rm =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            if !rm.enableEvalFast then
              .inl (ToolOutcome.errStr "EVAL_FAST_DISABLED_FOR_WORLD")
            else
              .inr <|
                (PosixMachine.ofFree (A := Except Bytes (Bytes × List Bytes)) do
                  match ← resolveNodeOrWsPathFree ctx fileRaw with
                  | .error e => return .error e
                  | .ok mainAbs =>
                    match ← resolvePathListFree ctx depRaws with
                    | .error e => return .error e
                    | .ok extraDepAbs =>
                      return .ok (mainAbs, extraDepAbs)
                ).bind fun pRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match pRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok (mainAbs, extraDepAbs) =>
                      let preludeAbs := rm.worldPreludeFiles.map (resolveAbs ctx.workspaceDir)
                      .inr <|
                        (resolveAutoDepsForFileMachine ctx.nodeDir ctx.workspaceDir mainAbs extraDepAbs args.autoDeps preludeAbs).bind fun allDeps =>
                          (evalFastMachine ctx.kernelSock allDeps mainAbs declBs).map fun r =>
                            match r with
                            | .ok fe =>
                              ToolOutcome.ok (
                                utf8 "OK_EVAL engine=" ++ fe.engine ++
                                utf8 " value=" ++ fe.value)
                            | .error e =>
                              ToolOutcome.err (utf8 "EVAL_REJECTED: " ++ e)

/-- Evaluate a closed pure Lean 4 declaration inside resident `lojita-kerneld` (`evalFast`, 64 MiB stack + heartbeat guard, 0 host syscalls, automatic local `import` resolution).
    Replaces banned `#eval`: define closed pure test values (`Bool`, `Nat`, `String`, `List ...`, `reprStr (...)`), finite `LojitaCtx.Posix.runPrefix` / `Ownership.ModelFunctor` state-machine traces, or side-by-side mutant-functor comparisons in a `src/*.lean` module and evaluate them here. -/
def evalClosedTool :=
  NativeToolDef.mk "lojita_eval_closed" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    evalClosedRun

/-- Arguments for inspecting the current node's monotonic verified `ModSeal` ledger. -/
structure LedgerShowArgs where
  /-- Whether to include the node session continuity header (`backend`, `session_ref`, `closure_hash`, `role`) alongside solved/refuted rows. -/
  includeSession : Bool := true
  deriving Repr, DecidableEq, Inhabited

private def ledgerShowRun (ctx : NodeRuntimeCtx) (args : LedgerShowArgs) :=
  (loadNodeStateMachine ctx.nodeDir).map fun st =>
    let rows := formatLedger st.ledger
    let ledText := if rows.isEmpty then utf8 "(ledger empty)\n" else rows
    let body :=
      if args.includeSession then
        ledText ++
        utf8 "SESSION\tbackend=" ++ st.backend ++
        utf8 "\tref=" ++ st.sessionRef ++
        utf8 "\tclosure=" ++ st.closureHash ++
        utf8 "\trole=" ++ st.role ++ [10]
      else
        ledText
    ToolOutcome.ok body

/-- Inspect the current node's monotonic solved/refuted `ModSeal` ledger and optional session continuity state. -/
def ledgerShowTool :=
  NativeToolDef.mk "lojita_ledger_show" .metaReferee
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    ledgerShowRun

/-- Arguments for pushing an authenticated milestone or intermediate `ModSeal` checkpoint to the parent's `CheckpointServer`. -/
structure ReportCheckpointArgs where
  /-- Concise milestone summary, verified progress update, or current blocker note. -/
  message        : String
  /-- Optional verified Lean module name (`ModSeal.modName`) to attach to this checkpoint. -/
  modName        : String := ""
  /-- Optional verified 64-hex `ModSeal.snapHash` to attach to this checkpoint. -/
  snapHash       : String := ""
  /-- Optional `AF_UNIX` checkpoint socket path override (defaults to `LOJITA_CHECKPOINT_SOCK`). -/
  checkpointSock : String := ""
  /-- Optional 128-bit worker `reportKey` override (defaults to `LOJITA_CHECKPOINT_REPORT_KEY`). -/
  reportKey      : String := ""
  deriving Repr, DecidableEq, Inhabited

private def sanitizeCheckpointLine (bs : Bytes) : Bytes :=
  bs.map fun b => if b == 10 || b == 13 || b == 0 then 32 else b

private def reportCheckpointRun (ctx : NodeRuntimeCtx) (args : ReportCheckpointArgs) :=
  let msgClean := sanitizeCheckpointLine (utf8 args.message)
  PosixMachine.doneOr (A := ToolOutcome) <|
    if msgClean.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: message is required")
    else
      .inr <|
        (PosixMachine.ofFree (A := Bytes × Bytes × Bytes) do
          let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
          let env : List (Bytes × Bytes) := match eRes with | .ok xs => xs | _ => []
          let sock :=
            if !args.checkpointSock.isEmpty then utf8 args.checkpointSock
            else if !ctx.checkpointSock.isEmpty then ctx.checkpointSock
            else envGet env "LOJITA_CHECKPOINT_SOCK"
          let rKey :=
            if !args.reportKey.isEmpty then utf8 args.reportKey
            else if !ctx.checkpointReportKey.isEmpty then ctx.checkpointReportKey
            else envGet env "LOJITA_CHECKPOINT_REPORT_KEY"
          let tKey :=
            if !ctx.taskKey.isEmpty then ctx.taskKey
            else envGet env "LOJITA_TASK_KEY"
          return (sock, rKey, tKey)
        ).bind fun (effSock, effKey, taskKey) =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            if effSock.isEmpty || effKey.isEmpty then
              .inl (ToolOutcome.ok (utf8 "NO_CHECKPOINT_CHANNEL: LOJITA_CHECKPOINT_SOCK / LOJITA_CHECKPOINT_REPORT_KEY not mounted on this node (progress remains visible via src/ and .node/ledger)\n"))
            else
              let modPart :=
                if args.modName.isEmpty then []
                else utf8 " mod=" ++ sanitizeCheckpointLine (utf8 args.modName)
              let snapPart :=
                if args.snapHash.isEmpty then []
                else utf8 " snap=" ++ sanitizeCheckpointLine (utf8 args.snapHash)
              let taskPart :=
                if taskKey.isEmpty then []
                else utf8 " task=" ++ sanitizeCheckpointLine taskKey
              let entry :=
                utf8 "CKPT role=" ++ sanitizeCheckpointLine ctx.currentRole ++
                taskPart ++ modPart ++ snapPart ++
                utf8 " msg=" ++ msgClean
              .inr <|
                (reportCheckpointMachine effSock effKey entry).map fun r =>
                  match r with
                  | .ok (.inr okBs)  => ToolOutcome.ok (utf8 "OK_CHECKPOINT " ++ okBs ++ [10])
                  | .ok (.inl errBs) => ToolOutcome.err (utf8 "CHECKPOINT_DENIED: " ++ errBs)
                  | .error errBs     => ToolOutcome.err (utf8 "CHECKPOINT_IPC_ERR: " ++ errBs)

/-- Push a concise milestone update or intermediate verified `ModSeal` to the parent's `CheckpointServer` using this worker's append-only 128-bit `reportKey` (`LOJITA_CHECKPOINT_SOCK` / `LOJITA_CHECKPOINT_REPORT_KEY`).
    Holding `reportKey` allows append-only progress reporting without reading or modifying parent `auditKey` state. Use during long-running proofs or multi-module implementations so the parent or an auditor agent can observe steady convergence without interrupting your work. -/
def reportCheckpointTool :=
  NativeToolDef.mk "lojita_report_checkpoint" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    reportCheckpointRun

end LojitaSys.Catalog.RefereeTools
