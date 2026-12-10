import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.Chassis.AsyncJobs

namespace LojitaSys.Catalog.FractalOrchTools
open LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs
open LojitaSys.Closure.Spec LojitaSys.Component.Spec
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine LojitaSys.Chassis.AsyncJobs

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def loopMach {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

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

private def raceOutcomeToToolOutcome (out : SysRaceOutcome) : ToolOutcome :=
  let txt := formatSysRaceOutcome out
  let isErr :=
    match out with
    | .delegationDenied _ => true
    | .timeout _          => true
    | .failed _           => true
    | _                   => false
  { isError := isErr, text := txt }

private def resolveOptNodeOrWsPathFree (ctx : NodeRuntimeCtx) (rawPath : Bytes) :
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
            return .error (utf8 "ORCH_FILE_NOT_FOUND: " ++ rawPath)

private def resolveOptPathListFree (ctx : NodeRuntimeCtx) :
    List Bytes → FreeSys CoreCaps (Except Bytes (List Bytes))
  | [] => return .ok []
  | p :: ps => do
    match ← resolveOptNodeOrWsPathFree ctx p with
    | .error e => return .error e
    | .ok absP =>
      match ← resolveOptPathListFree ctx ps with
      | .error e   => return .error e
      | .ok restPs => return .ok (if absP.isEmpty then restPs else absP :: restPs)

/-- Arguments for waking or resuming a persistent child fractal node under `$LOJITA_NODE_DIR`. -/
structure NodeWakeArgs where
  /-- Safe relative child node directory strictly under `$LOJITA_NODE_DIR` (e.g. `nodes/child_a`; rejects leading `/`, `..`, and hidden segments). -/
  nodeRel       : String
  /-- Monotonic ledger key identifying this subtask. -/
  taskKey       : String
  /-- Natural-language and formal task prompt delivered to the child node. -/
  prompt        : String
  /-- Target closure role ID for the child (defaults to closure `defaultLeafRole`). Must be permitted by parent `role.manifest.allowedChildRoles` (`ROLE_DELEGATION_DENIED` otherwise). -/
  childRole     : String := ""
  /-- Optional 64-hex `SystemClosure` hash to mount onto the child (defaults to parent closure; allows mounting dynamically bootstrapped closures). -/
  closureHash   : String := ""
  /-- Verification gate mode for the child's receipt: `solve` (`Prove`) or `refute` (`Refute`). -/
  branchMode    : String := "solve"
  /-- Session continuity mode: `fresh` or `resume`. -/
  sessionMode   : String := "fresh"
  /-- Optional adapter backend override (`codex` or `mock`; defaults to child role's `defaultBackend`). -/
  backend       : String := ""
  /-- Optional parent-owned immutable specification `.lean` file path (e.g. `spec/Goal.lean`). -/
  specFile      : String := ""
  /-- Optional fully qualified `MathSystem.Stmt` goal constant independently checked by the host. -/
  specGoalConst : String := ""
  /-- Optional default witness declaration constant name. -/
  witnessConst  : String := ""
  /-- Optional dependency `.lean` paths in topological order. -/
  deps          : List String := []
  /-- Upstream ledger keys whose prior refutation immediately short-circuits this wakeup (`BLOCKED_BY_REFUTATION`). -/
  premises      : List String := []
  /-- Optional declarative mock scenario file path (used when `backend = mock`). -/
  scenarioFile  : String := ""
  /-- Optional hard-kill safety cap in milliseconds (`0` or omitted = no automatic hard-kill deadline). -/
  timeoutMs     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def nodeWakeRun (ctx : NodeRuntimeCtx) (args : NodeWakeArgs) :=
  let nodeRelBs := utf8 args.nodeRel
  let taskKeyBs := utf8 args.taskKey
  let promptBs := utf8 args.prompt
  PosixMachine.doneOr (A := ToolOutcome) <|
    if taskKeyBs.isEmpty || promptBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: taskKey and prompt are required")
    else
      match ScopedRelPath.ofBytes nodeRelBs with
      | none =>
        .inl (ToolOutcome.err (utf8 "NODE_REL_DENIED: must be safe relative child dir: " ++ nodeRelBs))
      | some rel =>
        if rel.hasHiddenSegment then
          .inl (ToolOutcome.err (utf8 "NODE_REL_HIDDEN_DENIED: " ++ nodeRelBs))
        else
          let childAbs := joinPath ctx.nodeDir rel.toBytes
          let promptPath := joinPath childAbs (utf8 ".node/wake_prompt.txt")
          .inr <|
            (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × List Bytes)) do
              match ← ensureNodeDirsFree childAbs with
              | .error _ => return .error (utf8 "ENSURE_CHILD_NODE_DIRS_FAILED: " ++ childAbs)
              | .ok () =>
                match ← resolveOptNodeOrWsPathFree ctx (utf8 args.specFile) with
                | .error e => return .error e
                | .ok specAbs =>
                  match ← resolveOptNodeOrWsPathFree ctx (utf8 args.scenarioFile) with
                  | .error e => return .error e
                  | .ok scenAbs =>
                    match ← resolveOptPathListFree ctx (args.deps.map utf8) with
                    | .error e => return .error e
                    | .ok depAbs => return .ok (specAbs, scenAbs, depAbs)
            ).bind fun prepRes =>
              PosixMachine.doneOr (A := ToolOutcome) <|
                match prepRes with
                | .error e => .inl (ToolOutcome.err e)
                | .ok (specAbs, scenAbs, depAbs) =>
                  .inr <|
                    (writeFileBytesMachine promptPath promptBs 0o644).bind fun wRes =>
                      PosixMachine.doneOr (A := ToolOutcome) <|
                        match wRes with
                        | .error _ => .inl (ToolOutcome.errStr "WRITE_WAKE_PROMPT_FAILED")
                        | .ok () =>
                          let cfg := mkOrchCfg ctx args.timeoutMs
                          let effBranchMode := if args.branchMode.isEmpty then "solve" else args.branchMode
                          let effSessionMode := if args.sessionMode.isEmpty then "fresh" else args.sessionMode
                          let br : SysBranchSpec := {
                            name          := rel.toBytes
                            role          := utf8 effBranchMode
                            childRole     := utf8 args.childRole
                            closureHash   := utf8 args.closureHash
                            kind          := utf8 "persist"
                            dir           := childAbs
                            mode          := utf8 effSessionMode
                            backend       := utf8 args.backend
                            promptFile    := promptPath
                            specFile      := specAbs
                            specGoalConst := utf8 args.specGoalConst
                            witness       := utf8 args.witnessConst
                            deps          := depAbs
                            scenarioFile  := scenAbs
                          }
                          .inr <|
                            (wakeChildMachine cfg ctx.nodeDir childAbs taskKeyBs
                              (args.premises.map utf8) depAbs br).map raceOutcomeToToolOutcome

/-- Blocking convenience wrapper that wakes or resumes a single persistent fractal child node under `$LOJITA_NODE_DIR/<nodeRel>` via `OrchEngine` and waits until it finishes.
    **IMPORTANT**: Because the stdio MCP loop serves one request at a time, calling `lojita_node_wake` blocks this node's MCP channel until that child exits. For parallel multi-node delegation, concurrent work alongside verification/probing, or mid-run unsticking ("脱困"), **always prefer `lojita_node_spawn` + `lojita_node_wait` / `lojita_node_poll` / `lojita_node_abort`**.
    - Because `.node/ledger` is strictly monotonic (re-using a `solved` `taskKey` immediately returns `ALREADY_SOLVED`), when revising a child's work allocate a new versioned `taskKey` (e.g. `layer1_v2`) with `sessionMode = "resume"`.
    - Host independently re-verifies the child's witness against `specFile` / `specGoalConst` via `lojita-kerneld`. -/
def nodeWakeTool :=
  NativeToolDef.mk "lojita_node_wake" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    nodeWakeRun

/-- Arguments for non-blocking asynchronous child node spawning (`lojita_node_spawn`). -/
structure NodeSpawnArgs where
  /-- Monotonic ledger key identifying this subtask. Multiple concurrent jobs MAY share the same `taskKey` (using disjoint `nodeRel`s or `kind = "empty"`) to race an unsticking `refute` probe or alternative strategy against an already-running worker. -/
  taskKey       : String
  /-- Natural-language and formal task prompt delivered to the child node. -/
  prompt        : String
  /-- Sandbox mode: `persist` (retains `nodeRel` directory & session; default) or `empty` (ephemeral auto-cleaned sandbox ideal for parallel `refute` probes or exploratory unsticking branches). -/
  kind          : String := "persist"
  /-- Safe relative persistent child directory strictly under `$LOJITA_NODE_DIR` (e.g. `nodes/mdread`). Required when `kind = "persist"`; must not collide with another active job (`NODE_DIR_BUSY`). -/
  nodeRel       : String := ""
  /-- Optional short label identifying this branch in poll/wait reports (defaults to `nodeRel` or `branch`). -/
  branchName    : String := ""
  /-- Target closure role ID for the child (defaults to closure `defaultLeafRole`; enforced against parent `allowedChildRoles`). -/
  childRole     : String := ""
  /-- Optional 64-hex `SystemClosure` hash to mount onto the child (defaults to parent closure). -/
  closureHash   : String := ""
  /-- Verification gate mode: `solve` (`Prove`) or `refute` (`Refute`). -/
  branchMode    : String := "solve"
  /-- Session continuity mode for `kind = "persist"`: `fresh` or `resume`. -/
  sessionMode   : String := "fresh"
  /-- Optional adapter backend override (`codex` or `mock`; defaults to child role `defaultBackend`). -/
  backend       : String := ""
  /-- Optional parent-owned immutable specification `.lean` file path (e.g. `spec/Goal.lean`). -/
  specFile      : String := ""
  /-- Optional fully qualified `MathSystem.Stmt` goal constant independently checked by the host. -/
  specGoalConst : String := ""
  /-- Optional default witness declaration constant name. -/
  witnessConst  : String := ""
  /-- Optional dependency `.lean` paths in topological order. -/
  deps          : List String := []
  /-- Upstream ledger keys whose prior refutation immediately short-circuits this spawn (`BLOCKED_BY_REFUTATION`). -/
  premises      : List String := []
  /-- Optional declarative mock scenario file path (used when `backend = mock`). -/
  scenarioFile  : String := ""
  /-- Optional per-job hard-kill safety cap in milliseconds (`0` or omitted = no automatic hard-kill deadline; prefer bounded `lojita_node_wait` check-ins + explicit `lojita_node_abort`). -/
  timeoutMs     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def nodeSpawnRun (ctx : NodeRuntimeCtx) (args : NodeSpawnArgs) :=
  let taskKeyBs := utf8 args.taskKey
  let promptBs := utf8 args.prompt
  let isEmpty := args.kind == "empty"
  PosixMachine.doneOr (A := ToolOutcome) <|
    if taskKeyBs.isEmpty || promptBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: taskKey and prompt are required")
    else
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
          (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × List Bytes)) do
            match ← resolveOptNodeOrWsPathFree ctx (utf8 args.specFile) with
            | .error e => return .error e
            | .ok specAbs =>
              match ← resolveOptNodeOrWsPathFree ctx (utf8 args.scenarioFile) with
              | .error e => return .error e
              | .ok scenAbs =>
                match ← resolveOptPathListFree ctx (args.deps.map utf8) with
                | .error e => return .error e
                | .ok depAbs => return .ok (specAbs, scenAbs, depAbs)
          ).bind fun prepRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match prepRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok (specAbs, scenAbs, depAbs) =>
                let cfg := mkOrchCfg ctx args.timeoutMs
                let effBranchMode := if args.branchMode.isEmpty then "solve" else args.branchMode
                let effSessionMode := if args.sessionMode.isEmpty then "fresh" else args.sessionMode
                let effKind := if isEmpty then "empty" else "persist"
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
                  promptFile    := []
                  specFile      := specAbs
                  specGoalConst := utf8 args.specGoalConst
                  witness       := utf8 args.witnessConst
                  deps          := depAbs
                  scenarioFile  := scenAbs
                }
                .inr <|
                  spawnAsyncJobMachine cfg ctx.nodeDir taskKeyBs promptBs
                    (args.premises.map utf8) depAbs br

/-- Non-blockingly spawn an isolated child node process group (`adapter` + `codex` + child `mcp-server`) and immediately return a `jobId` handle without blocking this node's MCP channel.
    Use `lojita_node_spawn` as your primary concurrency primitive:
    1. **True multi-module fan-out**: Spawn multiple independent submodules (`taskKey = modA_v1`, `modB_v1`, ...) across disjoint `nodeRel` directories up to `maxConcurrency`; keep working locally (`lojita_verify_mod`, `lojita_read_file`, `lojita_probe_ref_oracle`) while children execute in parallel.
    2. **Dynamic mid-run unsticking**: When `lojita_node_poll` / `lojita_node_wait` shows a running child spinning on a dubious subgoal or stalled approach, keep it alive and call `lojita_node_spawn` on the **same `taskKey`** with `branchMode = "refute"` (or an alternative proof/design strategy in `kind = "empty"` or a disjoint `nodeRel`). The first branch verified by `lojita-kerneld` seals `taskKey` into `.node/ledger` and atomically `-SIGKILL`-preempts its same-`taskKey` siblings.
    3. **Clean shutdown**: Before emitting `LOJITA_RESULT_BEGIN`, collect or abort all spawned jobs via `lojita_node_wait` / `lojita_node_abort`. -/
def nodeSpawnTool :=
  NativeToolDef.mk "lojita_node_spawn" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    nodeSpawnRun

/-- Arguments for non-blocking inspection and opportunistic reaping of asynchronous child jobs (`lojita_node_poll`). -/
structure NodePollArgs where
  /-- Optional subset of `jobId`s to inspect (empty inspects all jobs for this node). -/
  jobIds             : List String := []
  /-- Whether to include already-completed jobs in the report (default `true`). -/
  includeCompleted   : Bool := true
  /-- If a polled job finishes and wins (`WON_SOLVED` / `WON_REFUTED`), atomically `-SIGKILL`-preempt other running sibling jobs sharing the exact same `taskKey` (default `true`). -/
  abortSameTaskOnWin : Bool := true
  deriving Repr, DecidableEq, Inhabited

private def nodePollRun (ctx : NodeRuntimeCtx) (args : NodePollArgs) :=
  let cfg := mkOrchCfg ctx 0
  pollAsyncJobsMachine cfg ctx.nodeDir (args.jobIds.map utf8) args.includeCompleted args.abortSameTaskOnWin

/-- Non-blockingly poll active and completed async child jobs (`timeout = 0`):
    - Immediately reaps, kernel-verifies (`lojita-kerneld`), and seals into `.node/ledger` any child that has already exited (preempting same-`taskKey` siblings on win when `abortSameTaskOnWin = true`).
    - Enforces an optional per-job hard deadline ONLY when that job was explicitly spawned with `timeoutMs > 0` (`timeoutMs = 0` / omitted has no automatic hard-kill deadline).
    - For every still-running child, reports non-intrusive live progress telemetry (`elapsedMs`, `srcFiles`, `ledgerBytes`, `eventsBytes`, latest event tail, and live `checkpointSock` / `auditKey` handles) without disturbing the child. -/
def nodePollTool :=
  NativeToolDef.mk "lojita_node_poll" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    nodePollRun

/-- Arguments for multiplexed `ppoll` waiting over asynchronous child jobs (`lojita_node_wait`). -/
structure NodeWaitArgs where
  /-- Optional list of `jobId`s to wait on (empty waits on all currently running jobs). -/
  jobIds             : List String := []
  /-- Wait policy: `"any"` (default; returns as soon as at least one target job finishes) or `"all"` (waits until all target jobs finish or `timeoutMs` elapses). -/
  waitMode           : String := "any"
  /-- Maximum wait duration in milliseconds (default `60000`, cap `600000`). Expiring `timeoutMs` NEVER kills running children — it returns `WAIT_TIMEOUT_STILL_RUNNING` with live progress telemetry so you can inspect progress, spawn parallel unsticking branches, or explicitly abort. -/
  timeoutMs          : Nat := 60000
  /-- When a awaited job wins its `taskKey`, atomically `-SIGKILL`-preempt any other running sibling jobs sharing that exact same `taskKey` (default `true`; jobs on different `taskKey`s keep running undisturbed). -/
  abortSameTaskOnWin : Bool := true
  deriving Repr, DecidableEq, Inhabited

private def nodeWaitRun (ctx : NodeRuntimeCtx) (args : NodeWaitArgs) :=
  let cfg := mkOrchCfg ctx 0
  let waitAll := args.waitMode == "all"
  waitAsyncJobsMachine cfg ctx.nodeDir (args.jobIds.map utf8) waitAll args.timeoutMs args.abortSameTaskOnWin

/-- Multiplexed kernel `ppoll` wait over async child jobs spawned via `lojita_node_spawn`.
    - Returns the moment any target job completes (`waitMode = "any"`, ideal for reactive fan-out and dynamic unsticking) or when all target jobs finish (`waitMode = "all"`), independently kernel-verifying winners and sealing `.node/ledger`.
    - Acts as a **non-destructive soft check-in timer**: when `timeoutMs` elapses, still-running children stay alive and undisturbed and the tool returns `WAIT_TIMEOUT_STILL_RUNNING` with fresh progress telemetry (and live `checkpointSock` / `auditKey` handles) so you can inspect via `lojita_node_audit` (directly or via an auditor agent), continue waiting, launch a parallel `refute`/alternative `lojita_node_spawn` to unstick a spinning child, or explicitly call `lojita_node_abort`. -/
def nodeWaitTool :=
  NativeToolDef.mk "lojita_node_wait" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    nodeWaitRun

/-- Arguments for explicitly aborting running asynchronous child jobs (`lojita_node_abort`). -/
structure NodeAbortArgs where
  /-- Specific `jobId`(s) to terminate. -/
  jobIds : List String := []
  /-- If `true` (and `jobIds` empty), abort ALL currently running async jobs owned by this node. -/
  all    : Bool := false
  /-- Optional reason recorded in job history (e.g. `"stuck_on_subgoal"` or `"cleanup_before_exit"`). -/
  reason : String := ""
  deriving Repr, DecidableEq, Inhabited

private def nodeAbortRun (ctx : NodeRuntimeCtx) (args : NodeAbortArgs) :=
  let cfg := mkOrchCfg ctx 0
  abortAsyncJobsMachine cfg ctx.nodeDir (args.jobIds.map utf8) args.all (utf8 args.reason)

/-- Explicitly terminate one or more running async child jobs (or all running jobs with `all = true`).
    Atomically sends `-SIGKILL` to each target child's isolated process group (`adapter` + `codex` + child `mcp-server`), reaps its `pidfd`, closes IPC handles, removes ephemeral (`kind = "empty"`) sandboxes, frees `maxConcurrency` slots & `nodeRel` ownership, and reports any salvaged sealed ledger entries in persistent child directories for `Transport` reuse. -/
def nodeAbortTool :=
  NativeToolDef.mk "lojita_node_abort" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    nodeAbortRun

/-- Single branch specification inside a concurrent `lojita_node_race` call. -/
structure RaceBranchArgs where
  /-- Short unique identifier for this concurrent race branch (e.g. `solve_main` or `refute_s3`). -/
  name          : String
  /-- Task instructions for this branch worker. -/
  prompt        : String
  /-- Verification gate mode: `solve` (`Prove`) or `refute` (`Refute`). -/
  branchMode    : String := "solve"
  /-- Target closure role ID (defaults to closure `defaultLeafRole`; enforced against parent `allowedChildRoles`). -/
  childRole     : String := ""
  /-- Optional override 64-hex `SystemClosure` hash for this branch. -/
  closureHash   : String := ""
  /-- Sandbox mode: `empty` (ephemeral auto-cleaned directory) or `persist` (retains `nodeRel`). -/
  kind          : String := "empty"
  /-- Safe relative child directory under `$LOJITA_NODE_DIR` (required when `kind = persist`). -/
  nodeRel       : String := ""
  /-- Session mode: `fresh` or `resume`. -/
  sessionMode   : String := "fresh"
  /-- Optional adapter backend override (`codex` or `mock`). -/
  backend       : String := ""
  /-- Optional parent-owned specification `.lean` file path. -/
  specFile      : String := ""
  /-- Optional typed `MathSystem.Stmt` goal constant. -/
  specGoalConst : String := ""
  /-- Optional default witness declaration constant name. -/
  witnessConst  : String := ""
  /-- Optional branch-specific dependency `.lean` paths. -/
  deps          : List String := []
  /-- Optional declarative mock scenario file path (for `backend = mock`). -/
  scenarioFile  : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for launching concurrent child branches (e.g. forward `solve` vs. countermodel `refute`) with first-verified-winner preemption. -/
structure NodeRaceArgs where
  /-- Monotonic ledger key identifying the raced task. -/
  taskKey   : String
  /-- Concurrent branch specifications to race (subject to closure `maxConcurrency`). -/
  branches  : List RaceBranchArgs
  /-- Shared dependency `.lean` paths passed to all branches in topological order. -/
  deps      : List String := []
  /-- Upstream ledger keys whose refutation immediately short-circuits the race (`BLOCKED_BY_REFUTATION`). -/
  premises  : List String := []
  /-- Optional hard-kill safety cap in milliseconds (`0` or omitted = no automatic hard-kill deadline). -/
  timeoutMs : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def indexBranches (idx : Nat) : List RaceBranchArgs → List (Nat × RaceBranchArgs)
  | []      => []
  | b :: bs => (idx, b) :: indexBranches (idx + 1) bs

private def prepareRaceBranchesMachine (ctx : NodeRuntimeCtx) (stamp : Bytes)
    (items : List (Nat × RaceBranchArgs)) :=
  let StepOut :=
    (List (Nat × RaceBranchArgs) × List SysBranchSpec × List Bytes) ⊕
    Except Bytes (List SysBranchSpec × List Bytes)
  loopMach (items, ([] : List SysBranchSpec), ([] : List Bytes)) fun (rem, accSpecs, accPrompts) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok (accSpecs.reverse, accPrompts.reverse)))
      | (idx, b) :: rest =>
        let bName := if b.name.isEmpty then utf8 "b_" ++ natToBytes idx else utf8 b.name
        let bPrompt := utf8 b.prompt
        let isPersist := b.kind == "persist"
        if bPrompt.isEmpty then
          .inl (.inr (.error (utf8 "RACE_BRANCH_MISSING_PROMPT: " ++ bName)))
        else
          let persistDirRes : Except Bytes Bytes :=
            if !isPersist then .ok []
            else
              match ScopedRelPath.ofString b.nodeRel with
              | none => .error (utf8 "RACE_BRANCH_NODE_REL_DENIED: " ++ utf8 b.nodeRel)
              | some rel =>
                if rel.hasHiddenSegment then
                  .error (utf8 "RACE_BRANCH_HIDDEN_NODE_REL: " ++ utf8 b.nodeRel)
                else
                  .ok (joinPath ctx.nodeDir rel.toBytes)
          match persistDirRes with
          | .error e => .inl (.inr (.error e))
          | .ok bDir =>
            let pFile := joinPath ctx.nodeDir
              (utf8 ".node/tmp/race_prompt_" ++ stamp ++ utf8 "_" ++ natToBytes idx ++ utf8 ".txt")
            .inr <|
              (PosixMachine.ofFree (A := Except Bytes (Bytes × Bytes × List Bytes)) do
                let _ ← ensureNodeDirsFree ctx.nodeDir
                if !bDir.isEmpty then
                  let _ ← ensureNodeDirsFree bDir
                  pure ()
                match ← resolveOptNodeOrWsPathFree ctx (utf8 b.specFile) with
                | .error e => return .error e
                | .ok specAbs =>
                  match ← resolveOptNodeOrWsPathFree ctx (utf8 b.scenarioFile) with
                  | .error e => return .error e
                  | .ok scenAbs =>
                    match ← resolveOptPathListFree ctx (b.deps.map utf8) with
                    | .error e => return .error e
                    | .ok depAbs => return .ok (specAbs, scenAbs, depAbs)
              ).bind fun rRes =>
                PosixMachine.doneOr (A := StepOut) <|
                  match rRes with
                  | .error e => .inl (.inr (.error e))
                  | .ok (specAbs, scenAbs, depAbs) =>
                    .inr <|
                      (writeFileBytesMachine pFile bPrompt 0o644).map fun wRes =>
                        match wRes with
                        | .error _ => Sum.inr (.error (utf8 "WRITE_RACE_PROMPT_FAILED: " ++ bName))
                        | .ok () =>
                          let effMode := if b.branchMode.isEmpty then "solve" else b.branchMode
                          let effSes := if b.sessionMode.isEmpty then "fresh" else b.sessionMode
                          let effKind := if isPersist then "persist" else "empty"
                          let spec : SysBranchSpec := {
                            name          := bName
                            role          := utf8 effMode
                            childRole     := utf8 b.childRole
                            closureHash   := utf8 b.closureHash
                            kind          := utf8 effKind
                            dir           := bDir
                            mode          := utf8 effSes
                            backend       := utf8 b.backend
                            promptFile    := pFile
                            specFile      := specAbs
                            specGoalConst := utf8 b.specGoalConst
                            witness       := utf8 b.witnessConst
                            deps          := depAbs
                            scenarioFile  := scenAbs
                          }
                          Sum.inl (rest, spec :: accSpecs, pFile :: accPrompts)

private def unlinkListFree : List Bytes → FreeSys CoreCaps Unit
  | [] => return ()
  | p :: ps => do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
    unlinkListFree ps

private def nodeRaceRun (ctx : NodeRuntimeCtx) (args : NodeRaceArgs) :=
  let taskKeyBs := utf8 args.taskKey
  PosixMachine.doneOr (A := ToolOutcome) <|
    if taskKeyBs.isEmpty || args.branches.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: taskKey and non-empty branches are required")
    else
      .inr <|
        (PosixMachine.ofFree (A := Except Bytes (Bytes × List Bytes)) do
          let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
          let stamp := match cRes with | .ok n => natToBytes n | _ => utf8 "0"
          match ← resolveOptPathListFree ctx (args.deps.map utf8) with
          | .error e    => return .error e
          | .ok depAbs  => return .ok (stamp, depAbs)
        ).bind fun initRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match initRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok (stamp, globalDeps) =>
              .inr <|
                (prepareRaceBranchesMachine ctx stamp (indexBranches 0 args.branches)).bind fun bRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match bRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok (specs, promptFiles) =>
                      let cfg := mkOrchCfg ctx args.timeoutMs
                      .inr <|
                        (raceBranchesMachine cfg ctx.nodeDir taskKeyBs
                          (args.premises.map utf8) globalDeps specs).bind fun out =>
                          PosixMachine.ofFree (A := ToolOutcome) do
                            unlinkListFree promptFiles
                            return raceOutcomeToToolOutcome out

/-- Launch concurrent child branches (`branchMode = "solve"` vs. `"refute"`, or parallel proof strategies) under `OrchEngine`.
    Whenever a specification appears potentially over-constrained or a `liftTask` commuting square resists alignment, dynamically race a forward construction branch against a `: False` refutation branch. The first branch independently verified by `lojita-kerneld` seals into `.node/ledger`, atomically preempts losing process groups via `posixAbortMany` (`-SIGKILL` + `childReap`), and cleans up temporary sandboxes with zero orphan processes. -/
def nodeRaceTool :=
  NativeToolDef.mk "lojita_node_race" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    nodeRaceRun

/-- Arguments for non-intrusive node ledger, session, and `lazy:200` checkpoint inspection. -/
structure NodeAuditArgs where
  /-- Optional safe relative child node directory under `$LOJITA_NODE_DIR` (empty audits the current node). -/
  nodeRel        : String := ""
  /-- Optional `AF_UNIX` path to a live `CheckpointServer` socket for in-flight worker inspection. -/
  checkpointSock : String := ""
  /-- Optional 128-bit `.dat` `auditKey` paired with `checkpointSock` (held exclusively by parent orchestrator). -/
  auditKey       : String := ""
  deriving Repr, DecidableEq, Inhabited

private def nodeAuditRun (ctx : NodeRuntimeCtx) (args : NodeAuditArgs) :=
  PosixMachine.doneOr (A := ToolOutcome) <|
    if args.nodeRel.isEmpty then
      .inr <|
        eitherMachine <| .inl <|
          (auditNodeMachine ctx.nodeDir (utf8 args.checkpointSock) (utf8 args.auditKey)).map ToolOutcome.ok
    else
      match ScopedRelPath.ofString args.nodeRel with
      | none =>
        .inl (ToolOutcome.err (utf8 "AUDIT_NODE_REL_DENIED: " ++ utf8 args.nodeRel))
      | some rel =>
        if rel.hasHiddenSegment then
          .inl (ToolOutcome.err (utf8 "AUDIT_HIDDEN_NODE_REL_DENIED: " ++ utf8 args.nodeRel))
        else
          let targetDir := joinPath ctx.nodeDir rel.toBytes
          let explicitSock := utf8 args.checkpointSock
          let explicitKey := utf8 args.auditKey
          .inr <|
            eitherMachine <| .inr <|
              if !explicitSock.isEmpty && !explicitKey.isEmpty then
                eitherMachine <| .inl <|
                  (auditNodeMachine targetDir explicitSock explicitKey).map ToolOutcome.ok
              else
                eitherMachine <| .inr <|
                  (lookupActiveJobCheckpointMachine ctx.nodeDir targetDir).bind fun found? =>
                    let (effSock, effKey) :=
                      match found? with
                      | some (s, k) => (s, k)
                      | none        => (explicitSock, explicitKey)
                    (auditNodeMachine targetDir effSock effKey).map ToolOutcome.ok

/-- Non-intrusively inspect a node's monotonic ledger, session metadata, and `CheckpointServer` (`LoopServer` `s_log → s_log` with split `.dat` `reportKey` vs. parent-retained `auditKey`) without disturbing active worker sandboxes.
    - When `nodeRel` names a running async child of this node and `checkpointSock`/`auditKey` are omitted, the host automatically looks up that child's live `(checkpointSock, auditKey)` handle.
    - A delegated auditor agent may also pass explicit `(checkpointSock, auditKey)` directly to inspect a sibling/child worker's live checkpoint stream without touching its working directory.
    When a long-running child runs silently, inspect its checkpoint trail first instead of killing blindly:
    (1) steady convergence -> let it continue and optionally harvest sealed intermediate `ModSeal`s early;
    (2) spinning on a dubious subgoal -> keep it alive and launch a lightweight parallel `refute` probe on that subgoal;
    (3) deadlocked/off-track -> reclaim cleanly, salvage verified seals from the ledger, and re-dispatch on a fresh versioned `taskKey` using `Transport`. -/
def nodeAuditTool :=
  NativeToolDef.mk "lojita_node_audit" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    nodeAuditRun

/-- Arguments for dynamically assembling a new content-addressed `SystemClosure` mid-run via `.lojita/lojita-assembler`. -/
structure AssembleSubsystemArgs where
  /-- Safe relative path to the pure Lean 4 sub-profile `.lean` file (e.g. `.node/profiles/DynProfile.lean` or `src/DynProfile.lean`; rejects leading `/` and `..`). -/
  profileFile         : String
  /-- Fully qualified `SystemProfile` constant name declared in `profileFile` (e.g. `DynProfile.profile`). -/
  profileDecl         : String
  /-- Optional list of external binary `ExeSeal` assertions formatted as `<64-hex-binBlobHash>:<entryQName>`, verified live via `lojita-kerneld verifyExeSeal` before spawning the assembler. -/
  verifyExternalSeals : List String := []
  /-- Whether to materialize the sealed `SystemClosure` into `.lojita/active-closures/<TreeHash>/` immediately (default `true`). -/
  materialize         : Bool := true
  /-- Assembly timeout in milliseconds (default 120000, maximum 600000). -/
  timeoutMs           : Nat := 120000
  deriving Repr, DecidableEq, Inhabited

private def parseSealPair (raw : Bytes) : Option ExeSeal :=
  match splitFirstByte 58 raw with -- ':'
  | some (bh, ent) =>
    if !bh.isEmpty && !ent.isEmpty then
      some { binBlobHash := bh, entry := ent }
    else none
  | none => none

private def verifyExternalSealsMachine (kernelSock : Bytes) (sealSpecs : List Bytes) :=
  let StepOut := List Bytes ⊕ Except Bytes Unit
  loopMach sealSpecs fun rem =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok ()))
      | raw :: rest =>
        match parseSealPair raw with
        | none =>
          .inl (.inr (.error (utf8 "MALFORMED_EXTERNAL_SEAL_SPEC (expected <binBlobHash>:<entry>): " ++ raw)))
        | some es =>
          .inr <|
            (verifySealMachine kernelSock es.binBlobHash es.entry).map fun r =>
              match r with
              | .ok true  => Sum.inl rest
              | .ok false => Sum.inr (.error (utf8 "EXTERNAL_EXE_SEAL_UNVERIFIED: " ++ raw))
              | .error e  => Sum.inr (.error (utf8 "EXTERNAL_EXE_SEAL_CHECK_ERR: " ++ e))

private def resolveSubProfilePathFree (ctx : NodeRuntimeCtx) (rawPath : Bytes) :
    FreeSys CoreCaps (Except Bytes Bytes) := do
  match ScopedRelPath.ofBytes rawPath with
  | none => return .error (utf8 "SUBPROFILE_PATH_DENIED: must be safe relative path without leading / or ..: " ++ rawPath)
  | some rel =>
    if rel.head.bytes == dotLojitaBytes then
      return .error (utf8 "SUBPROFILE_LOJITA_PATH_DENIED: " ++ rawPath)
    else
      let candNode := joinPath ctx.nodeDir rel.toBytes
      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
      match ← FreeSys.call (PolyOp.acquire (.openFile none candNode rFlags 0)).toSys hFs with
      | .ok fd =>
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        return .ok candNode
      | _ =>
        if rel.hasHiddenSegment then
          return .error (utf8 "SUBPROFILE_FILE_NOT_FOUND: " ++ rawPath)
        else
          let candWs := joinPath ctx.workspaceDir rel.toBytes
          match ← FreeSys.call (PolyOp.acquire (.openFile none candWs rFlags 0)).toSys hFs with
          | .ok fd =>
            let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
            return .ok candWs
          | _ =>
            return .error (utf8 "SUBPROFILE_FILE_NOT_FOUND: " ++ rawPath)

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

private def spawnAssemblerMachine (ctx : NodeRuntimeCtx) (assemblerBin profileAbs profileDecl : Bytes)
    (ceilingScopes : List Bytes) (materialize : Bool) (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 120000 else min timeoutMs 600000
  let ceilingCsv := joinComma ceilingScopes
  let argv : List Bytes :=
    [ assemblerBin,
      utf8 "assemble",
      profileAbs,
      profileDecl,
      utf8 "--ceiling-scopes",
      ceilingCsv ] ++
    (if materialize then [utf8 "--materialize"] else [])
  (PosixMachine.ofFree (A := Except Bytes (Fd × Bytes × Bytes × Nat)) do
    let _ ← ensureNodeDirsFree ctx.nodeDir
    let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
    let t0Ns := match cRes with | .ok n => n | _ => 0
    let stamp := natToBytes t0Ns
    let outPath := joinPath ctx.nodeDir (utf8 ".node/tmp/asm_out_" ++ stamp ++ utf8 ".tmp")
    let errPath := joinPath ctx.nodeDir (utf8 ".node/tmp/asm_err_" ++ stamp ++ utf8 ".tmp")
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8 "/dev/null") rFlags 0)).toSys hFs
    let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
    let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
    match iRes, oRes, eRes with
    | .ok ifd, .ok ofd, .ok efd =>
      let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let parentEnv := match envRes with | .ok xs => xs | _ => []
      let fullEnv := mergeEnv parentEnv [
        (utf8 "LOJITA_WORKSPACE",   ctx.workspaceDir),
        (utf8 "LOJITA_KERNEL_SOCK", ctx.kernelSock),
        (utf8 "LOJITA_CAS_DIR",     ctx.casDir),
        (utf8 "LOJITA_NODE_DIR",    ctx.nodeDir)
      ]
      let spec : SpawnSpec := {
        program         := assemblerBin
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
        return .error (utf8 "SPAWN_ASSEMBLER_FAILED: " ++ assemblerBin)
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
        let pollOp : SysOp := (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some capMs) false)).toSys
        .inr <|
          (PosixMachine.unfold (none : Option Bool) fun
            | some doneFlag => .done doneFlag
            | none =>
              .ask pollOp hIo fun (pRes : Ret (List Nat)) =>
                match pRes with
                | .err .EINTR => none
                | .ok (m :: _) => some (m != 0)
                | _ => some false
          ).bind fun finished =>
            (PosixMachine.ofFree (A := Bool × Nat × Nat) do
              if !finished then
                let _ ← FreeSys.call (PolyOp.mutate (.signalChild cfd 9 true)).toSys hProc
                pure ()
              let rRes : Ret (Option ChildReap) ←
                FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let cRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
              let t1Ms := match cRes with | .ok n => n / 1000000 | _ => t0Ms
              let dt := if t1Ms >= t0Ms then t1Ms - t0Ms else 0
              let code :=
                match rRes with
                | .ok (some cr) =>
                  match cr.status with
                  | .exited c   => c
                  | .signaled s => 128 + s
                | _ => 1
              return (finished, code, dt)
            ).bind fun (finished, code, dt) =>
              (readFileBytesMachine outPath).bind fun oRead =>
                (readFileBytesMachine errPath).bind fun eRead =>
                  PosixMachine.ofFree (A := ToolOutcome) do
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                    let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                    let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                    if !finished then
                      return ToolOutcome.err (
                        utf8 "ASSEMBLER_TIMEOUT_KILLED after " ++ natToBytes dt ++ utf8 "ms\n" ++
                        outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs))
                    else if code == 0 then
                      return ToolOutcome.ok (
                        outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs))
                    else
                      return ToolOutcome.err (
                        utf8 "ASSEMBLE_SUBSYSTEM_FAILED exit=" ++ natToBytes code ++
                        utf8 " elapsedMs=" ++ natToBytes dt ++ [10] ++
                        outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs))

private def assembleSubsystemRun (ctx : NodeRuntimeCtx) (args : AssembleSubsystemArgs) :=
  let profRaw := utf8 args.profileFile
  let declBs := utf8 args.profileDecl
  let extSeals := args.verifyExternalSeals.map utf8
  let assemblerBin :=
    if ctx.assemblerBinPath.isEmpty then
      joinPath ctx.workspaceDir (utf8 ".lojita/lojita-assembler")
    else ctx.assemblerBinPath
  PosixMachine.doneOr (A := ToolOutcome) <|
    if profRaw.isEmpty || declBs.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: profileFile and profileDecl are required")
    else
      .inr <|
        (loadParentCeilingScopesMachine ctx).bind fun ceilRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match ceilRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok ceilingScopes =>
              .inr <|
                (verifyExternalSealsMachine ctx.kernelSock extSeals).bind fun sealRes =>
                  PosixMachine.doneOr (A := ToolOutcome) <|
                    match sealRes with
                    | .error e => .inl (ToolOutcome.err e)
                    | .ok () =>
                      .inr <|
                        (PosixMachine.ofFree (resolveSubProfilePathFree ctx profRaw)).bind fun pRes =>
                          PosixMachine.doneOr (A := ToolOutcome) <|
                            match pRes with
                            | .error e => .inl (ToolOutcome.err e)
                            | .ok profAbs =>
                              .inr <|
                                spawnAssemblerMachine ctx assemblerBin profAbs declBs
                                  ceilingScopes args.materialize args.timeoutMs

/-- Dynamically derive and seal a new content-addressed `SystemClosure` mid-run by invoking `ctx.assemblerBinPath` (`execve`, zero shell).
    Enforces strict privilege non-escalation (`--ceiling-scopes` derived from parent `role.manifest.allowedScopeKinds` so `subRole.allowedScopeKinds ⊆ parentAllowedScopeKinds`) and independently verifies any requested external binary `ExeSeal`s via `lojita-kerneld verifyExeSeal`. -/
def assembleSubsystemTool :=
  NativeToolDef.mk "lojita_assemble_subsystem" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    assembleSubsystemRun

end LojitaSys.Catalog.FractalOrchTools
