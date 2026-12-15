import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedPath
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.ExtAssemblerTool
open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Component.Spec

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def joinPath (dir rel : Bytes) : Bytes :=
  if dir.isEmpty then rel
  else if rel.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ rel
  else dir ++ [47] ++ rel

private def isHexByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)

private def isDeclNameByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def validateRelPath (label : String) (requireLean : Bool) (raw : String) : Except Bytes Bytes :=
  match ScopedRelPath.ofString raw with
  | none =>
    .error (ascii ("INVALID_" ++ label ++ ": must be a safe relative path without leading / or .."))
  | some rel =>
    if rel.head.bytes == ascii ".lojita" then
      .error (ascii ("DENIED_" ++ label ++ ": path must not traverse .lojita"))
    else if requireLean && !raw.endsWith ".lean" then
      .error (ascii ("INVALID_" ++ label ++ ": expected a .lean file path"))
    else
      .ok rel.toBytes

private def validateDeclName (raw : String) : Except Bytes Bytes :=
  let bs := ascii raw
  if bs.isEmpty || bs.head? == some 45 || !bs.all isDeclNameByte then
    .error (ascii "INVALID_DECL_NAME: declName must be a non-empty fully qualified Lean identifier")
  else
    .ok bs

private def validateTreeHash (raw : String) : Except Bytes Bytes :=
  let bs := ascii raw
  if bs.length == 64 && bs.all isHexByte then
    .ok bs
  else
    .error (ascii "INVALID_TREE_HASH: treeHash must be a 64-character hexadecimal TreeCAS SHA-256")

private def parseScopeTagsAux : List String → List String → Except Bytes (List String)
  | [], acc => .ok acc.reverse
  | raw :: rest, acc =>
    let tok := raw.trimAscii.toString
    match ToolScopeKind.ofTag tok with
    | some k => parseScopeTagsAux rest (k.toTag :: acc)
    | none   => .error (ascii ("INVALID_CEILING_SCOPE: unknown ToolScopeKind tag `" ++ tok ++ "`"))

private def validateCeilingScopesCsv (raw : String) : Except Bytes (List Bytes) :=
  if raw.isEmpty then
    .ok []
  else
    match parseScopeTagsAux (raw.splitOn ",") [] with
    | .error e => .error e
    | .ok tags => .ok [ascii "--ceiling-scopes", ascii (String.intercalate "," tags)]

private def validateExtraPaths (flag label : String) (requireLean : Bool) :
    List String → List Bytes → Except Bytes (List Bytes)
  | [], acc => .ok acc
  | p :: ps, acc =>
    match validateRelPath label requireLean p with
    | .error e  => .error e
    | .ok relBs => validateExtraPaths flag label requireLean ps (acc ++ [ascii flag, relBs])

/-- Supported subcommands of `.lojita/lojita-assembler`. -/
inductive AssemblerSubcmd where
  | assemble
  | checkCache
  | materialize
  | inspectClosure
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for invoking `.lojita/lojita-assembler` directly via `execve` (zero shell). -/
structure AssemblerCliArgs where
  /-- Subcommand to run: `assemble` (default), `checkCache`, `materialize`, or `inspectClosure`. -/
  subcmd           : AssemblerSubcmd := .assemble
  /-- Safe relative `.lean` recipe or profile file (required for `assemble` and `checkCache`; rejects leading `/` and `..`). -/
  targetFile       : String := ""
  /-- Fully qualified declaration name inside `targetFile` (required for `assemble` and `checkCache`). -/
  declName         : String := ""
  /-- 64-character hexadecimal `TreeCAS` closure hash (required for `materialize` and `inspectClosure`). -/
  treeHash         : String := ""
  /-- Optional comma-separated `ToolScopeKind` ceiling tags (`--ceiling-scopes`). -/
  ceilingScopesCsv : String := ""
  /-- Materialize the sealed closure into `.lojita/active-closures/<hash>/` (default `true`; `false` passes `--no-materialize`). -/
  materialize      : Bool := true
  /-- Optional extra safe relative source directories passed via repeated `--extra-src-dir`. -/
  extraSrcDirs     : List String := []
  /-- Optional extra safe relative `.lean` files passed via repeated `--extra-lean-file`. -/
  extraLeanFiles   : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- Typed external CLI model wrapping `.lojita/lojita-assembler` via `spawnChild` (`execve`, zero shell).
    Supports `assemble`, `check-cache`, `materialize`, and `inspect-closure` while binding `--workspace`, `--sock`, and `--cas` from `NodeRuntimeCtx`. -/
def assemblerCliTool : ExternalCliToolDef AssemblerCliArgs where
  toolName     := "lojita_assembler_cli"
  scopeKind    := .metaOrch
  footprint    := {
    opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
    mutatesOutsideSrc  := true
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := ascii ".lojita/lojita-assembler"
  expectedSeal := none
  buildArgv    := fun ctx args =>
    let argv0 : Bytes :=
      if ctx.assemblerBinPath.isEmpty then
        joinPath ctx.workspaceDir (ascii ".lojita/lojita-assembler")
      else
        ctx.assemblerBinPath
    let ctxFlags : List Bytes := [
      ascii "--workspace", ctx.workspaceDir,
      ascii "--sock", ctx.kernelSock,
      ascii "--cas", ctx.casDir
    ]
    match args.subcmd with
    | .assemble =>
      match validateRelPath "TARGET_FILE" true args.targetFile,
            validateDeclName args.declName,
            validateCeilingScopesCsv args.ceilingScopesCsv,
            validateExtraPaths "--extra-src-dir" "EXTRA_SRC_DIR" false args.extraSrcDirs [],
            validateExtraPaths "--extra-lean-file" "EXTRA_LEAN_FILE" true args.extraLeanFiles [] with
      | .ok tf, .ok dn, .ok ceilFlags, .ok dirFlags, .ok fileFlags =>
        let matFlag := ascii (if args.materialize then "--materialize" else "--no-materialize")
        .ok ([argv0, ascii "assemble", tf, dn, matFlag] ++ ceilFlags ++ dirFlags ++ fileFlags ++ ctxFlags, none)
      | .error e, _, _, _, _ => .error e
      | _, .error e, _, _, _ => .error e
      | _, _, .error e, _, _ => .error e
      | _, _, _, .error e, _ => .error e
      | _, _, _, _, .error e => .error e
    | .checkCache =>
      match validateRelPath "TARGET_FILE" true args.targetFile,
            validateDeclName args.declName,
            validateCeilingScopesCsv args.ceilingScopesCsv,
            validateExtraPaths "--extra-src-dir" "EXTRA_SRC_DIR" false args.extraSrcDirs [],
            validateExtraPaths "--extra-lean-file" "EXTRA_LEAN_FILE" true args.extraLeanFiles [] with
      | .ok tf, .ok dn, .ok ceilFlags, .ok dirFlags, .ok fileFlags =>
        .ok ([argv0, ascii "check-cache", tf, dn] ++ ceilFlags ++ dirFlags ++ fileFlags ++ ctxFlags, none)
      | .error e, _, _, _, _ => .error e
      | _, .error e, _, _, _ => .error e
      | _, _, .error e, _, _ => .error e
      | _, _, _, .error e, _ => .error e
      | _, _, _, _, .error e => .error e
    | .materialize =>
      match validateTreeHash args.treeHash with
      | .error e => .error e
      | .ok th   => .ok ([argv0, ascii "materialize", th] ++ ctxFlags, none)
    | .inspectClosure =>
      match validateTreeHash args.treeHash with
      | .error e => .error e
      | .ok th   => .ok ([argv0, ascii "inspect-closure", th] ++ ctxFlags, none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then ToolOutcome.okStr "OK" else ToolOutcome.ok outBs
    else
      ToolOutcome.err (ascii ("LOJITA_ASSEMBLER_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs)

theorem assemblerCliTool_footprint_ok :
    externalFootprintMatchesScope assemblerCliTool.scopeKind assemblerCliTool.footprint = true :=
  rfl

end LojitaSys.Catalog.ExtAssemblerTool
