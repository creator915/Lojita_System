import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedPath
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.ExtOrchCliTool
open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Component.Spec

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def joinPath (dir rel : Bytes) : Bytes :=
  if dir.isEmpty then rel
  else if rel.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ rel
  else dir ++ [47] ++ rel

private def hasPrefixBytes (pfx bs : Bytes) : Bool :=
  bs.take pfx.length == pfx

private def isHexByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)

private def isSafeTokenByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 45 || b == 46 || b == 58 || b == 64 || b == 47

private def isDeclNameByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def validateNodeDir (ctx : NodeRuntimeCtx) (raw : String) : Except Bytes Bytes :=
  if raw.isEmpty then
    .error (ascii "MISSING_ARG: nodeRel is required")
  else
    match ScopedDirPath.ofString raw with
    | none =>
      .error (ascii "INVALID_NODE_REL: nodeRel must be `.` or a safe relative path under $LOJITA_NODE_DIR")
    | some none =>
      .ok ctx.nodeDir
    | some (some rel) =>
      if rel.hasHiddenSegment then
        .error (ascii "HIDDEN_NODE_REL_DENIED: nodeRel must not contain hidden path segments")
      else
        .ok (joinPath ctx.nodeDir rel.toBytes)

private def validateOptChildDir (ctx : NodeRuntimeCtx) (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    match ScopedRelPath.ofString raw with
    | none =>
      .error (ascii "INVALID_CHILD_DIR_REL: childDirRel must be a safe relative path under $LOJITA_NODE_DIR")
    | some rel =>
      if rel.hasHiddenSegment then
        .error (ascii "HIDDEN_CHILD_DIR_DENIED: childDirRel must not contain hidden path segments")
      else
        .ok [ascii "--child-dir", joinPath ctx.nodeDir rel.toBytes]

private def validateNodeRelFile (label : String) (ctx : NodeRuntimeCtx) (raw : String) : Except Bytes Bytes :=
  match ScopedRelPath.ofString raw with
  | none =>
    .error (ascii ("INVALID_" ++ label ++ ": must be a safe relative path without leading / or .."))
  | some rel =>
    if rel.head.bytes == ascii ".lojita" then
      .error (ascii ("DENIED_" ++ label ++ ": path must not traverse .lojita"))
    else
      .ok (joinPath ctx.nodeDir rel.toBytes)

private def validateOptRelFileFlag (flag label : String) (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    match ScopedRelPath.ofString raw with
    | none =>
      .error (ascii ("INVALID_" ++ label ++ ": must be a safe relative path without leading / or .."))
    | some rel =>
      if rel.head.bytes == ascii ".lojita" then
        .error (ascii ("DENIED_" ++ label ++ ": path must not traverse .lojita"))
      else
        .ok [ascii flag, rel.toBytes]

private def validateSafeToken (label : String) (raw : String) : Except Bytes Bytes :=
  let bs := ascii raw
  if bs.isEmpty || bs.head? == some 45 || !bs.all isSafeTokenByte then
    .error (ascii ("INVALID_" ++ label ++ ": must be a non-empty safe token not starting with `-`"))
  else
    .ok bs

private def validateOptTokenFlag (flag label : String) (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    match validateSafeToken label raw with
    | .error e => .error e
    | .ok bs   => .ok [ascii flag, bs]

private def validateOptDeclFlag (flag label : String) (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    let bs := ascii raw
    if bs.head? == some 45 || !bs.all isDeclNameByte then
      .error (ascii ("INVALID_" ++ label ++ ": expected a fully qualified Lean identifier"))
    else
      .ok [ascii flag, bs]

private def validateOptClosureHash (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    let bs := ascii raw
    if bs.length == 64 && bs.all isHexByte then
      .ok [ascii "--closure", bs]
    else
      .error (ascii "INVALID_CLOSURE_HASH: closureHash must be a 64-character hexadecimal SHA-256")

private def validateBranchMode (raw : String) : Except Bytes (List Bytes) :=
  if raw == "solve" || raw == "refute" then
    .ok [ascii "--branch-mode", ascii raw]
  else
    .error (ascii "INVALID_BRANCH_MODE: branchMode must be `solve` or `refute`")

private def validateSessionMode (raw : String) : Except Bytes (List Bytes) :=
  if raw == "fresh" || raw == "resume" then
    .ok [ascii "--mode", ascii raw]
  else
    .error (ascii "INVALID_SESSION_MODE: sessionMode must be `fresh` or `resume`")

private def validateDepsFlags : List String → List Bytes → Except Bytes (List Bytes)
  | [], acc => .ok acc
  | d :: ds, acc =>
    match ScopedRelPath.ofString d with
    | none => .error (ascii "INVALID_DEP: each dep must be a safe relative path without leading / or ..")
    | some rel =>
      if rel.head.bytes == ascii ".lojita" then
        .error (ascii "DENIED_DEP: dep must not traverse .lojita")
      else
        validateDepsFlags ds (acc ++ [ascii "--dep", rel.toBytes])

private def validatePremiseFlags : List String → List Bytes → Except Bytes (List Bytes)
  | [], acc => .ok acc
  | p :: ps, acc =>
    match validateSafeToken "PREMISE" p with
    | .error e => .error e
    | .ok bs   => validatePremiseFlags ps (acc ++ [ascii "--premise", bs])

/-- Supported subcommands of `.lojita/lojita-sys-orch`. -/
inductive OrchCliSubcmd where
  | initNode
  | ledgerShow
  | wake
  | audit
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for invoking `.lojita/lojita-sys-orch` directly via `execve` (zero shell). -/
structure OrchCliArgs where
  /-- Subcommand to run: `initNode`, `ledgerShow` (default), `wake`, or `audit`. -/
  subcmd        : OrchCliSubcmd := .ledgerShow
  /-- Validated relative node directory under `$LOJITA_NODE_DIR` (`.` for the current node or a non-hidden subdir). -/
  nodeRel       : String
  /-- Optional validated relative child node directory under `$LOJITA_NODE_DIR` (`--child-dir` for `wake`). -/
  childDirRel   : String := ""
  /-- Monotonic ledger task key (required for `wake`). -/
  taskKey       : String := ""
  /-- Safe relative prompt file path under `$LOJITA_NODE_DIR` (required for `wake`). -/
  promptFileRel : String := ""
  /-- Optional 64-hex `SystemClosure` hash override (`--closure`). -/
  closureHash   : String := ""
  /-- Optional target child role ID (`--child-role`). -/
  childRole     : String := ""
  /-- Verification gate branch mode for `wake`: `solve` (default) or `refute` (`--branch-mode`). -/
  branchMode    : String := "solve"
  /-- Session continuity mode for `wake`: `fresh` (default) or `resume` (`--mode`). -/
  sessionMode   : String := "fresh"
  /-- Agent adapter backend for `wake` (`--backend`, default `agy`). -/
  backend       : String := "agy"
  /-- Optional model override passed to the child adapter (`--model`). -/
  model         : String := ""
  /-- Optional safe relative specification `.lean` file (`--spec-file`). -/
  specFileRel   : String := ""
  /-- Optional fully qualified `MathSystem.Stmt` goal constant (`--spec-goal`). -/
  specGoal      : String := ""
  /-- Optional fully qualified proof witness declaration (`--witness`). -/
  witness       : String := ""
  /-- Optional safe relative dependency `.lean` files passed via repeated `--dep`. -/
  deps          : List String := []
  /-- Optional upstream ledger premise keys passed via repeated `--premise`. -/
  premises      : List String := []
  /-- Optional hard-kill timeout in milliseconds (`--timeout`; `0` omits the flag for unlimited runtime). -/
  timeoutMs     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Typed external CLI model wrapping `.lojita/lojita-sys-orch` via `spawnChild` (`execve`, zero shell).
    Supports `init-node`, `ledger-show`, `wake`, and `audit` while passing `--sock`, `--cas`, `--parent-closure`, and `--parent-role` automatically from `NodeRuntimeCtx`. -/
def orchCliTool : ExternalCliToolDef OrchCliArgs where
  toolName     := "lojita_orch_cli"
  scopeKind    := .metaOrch
  footprint    := {
    opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
    mutatesOutsideSrc  := true
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := ascii ".lojita/lojita-sys-orch"
  expectedSeal := none
  buildArgv    := fun ctx args => do
    let argv0 : Bytes :=
      if ctx.orchBinPath.isEmpty then
        joinPath ctx.workspaceDir (ascii ".lojita/lojita-sys-orch")
      else
        ctx.orchBinPath
    let ctxFlags : List Bytes := [
      ascii "--sock", ctx.kernelSock,
      ascii "--cas", ctx.casDir,
      ascii "--parent-closure", ctx.closureTreeHash,
      ascii "--parent-role", ctx.currentRole
    ]
    let nodeDirAbs ← validateNodeDir ctx args.nodeRel
    match args.subcmd with
    | .initNode =>
      return ([argv0, ascii "init-node"] ++ ctxFlags ++ [nodeDirAbs], none)
    | .ledgerShow =>
      return ([argv0, ascii "ledger-show"] ++ ctxFlags ++ [nodeDirAbs], none)
    | .audit =>
      return ([argv0, ascii "audit"] ++ ctxFlags ++ [nodeDirAbs], none)
    | .wake =>
      let taskKeyBs ← validateSafeToken "TASK_KEY" args.taskKey
      let promptAbs ← validateNodeRelFile "PROMPT_FILE_REL" ctx args.promptFileRel
      let childDirFlags ← validateOptChildDir ctx args.childDirRel
      let closureFlags ← validateOptClosureHash args.closureHash
      let childRoleFlags ← validateOptTokenFlag "--child-role" "CHILD_ROLE" args.childRole
      let branchFlags ← validateBranchMode args.branchMode
      let sessionFlags ← validateSessionMode args.sessionMode
      let backendFlags ← validateOptTokenFlag "--backend" "BACKEND" args.backend
      let modelFlags ← validateOptTokenFlag "--model" "MODEL" args.model
      let specFileFlags ← validateOptRelFileFlag "--spec-file" "SPEC_FILE_REL" args.specFileRel
      let specGoalFlags ← validateOptDeclFlag "--spec-goal" "SPEC_GOAL" args.specGoal
      let witnessFlags ← validateOptDeclFlag "--witness" "WITNESS" args.witness
      let depFlags ← validateDepsFlags args.deps []
      let premiseFlags ← validatePremiseFlags args.premises []
      let timeoutFlags : List Bytes :=
        if args.timeoutMs == 0 then []
        else [ascii "--timeout", ascii (toString args.timeoutMs)]
      let allFlags :=
        ctxFlags ++ closureFlags ++ childRoleFlags ++ childDirFlags ++
        sessionFlags ++ branchFlags ++ backendFlags ++ modelFlags ++
        specFileFlags ++ specGoalFlags ++ witnessFlags ++
        depFlags ++ premiseFlags ++ timeoutFlags
      return ([argv0, ascii "wake"] ++ allFlags ++ [nodeDirAbs, taskKeyBs, promptAbs], none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then ToolOutcome.okStr "OK" else ToolOutcome.ok outBs
    else if (rc == 2 || rc == 3) &&
            (hasPrefixBytes (ascii "WON_REFUTED") outBs ||
             hasPrefixBytes (ascii "BLOCKED_BY_REFUTATION") outBs) then
      ToolOutcome.ok outBs
    else
      ToolOutcome.err (ascii ("LOJITA_ORCH_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs)

theorem orchCliTool_footprint_ok :
    externalFootprintMatchesScope orchCliTool.scopeKind orchCliTool.footprint = true :=
  rfl

end LojitaSys.Catalog.ExtOrchCliTool
