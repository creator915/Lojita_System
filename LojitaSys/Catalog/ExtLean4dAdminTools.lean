import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedPath
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.ExtLean4dAdminTools
open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Component.Spec

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def joinPath (dir rel : Bytes) : Bytes :=
  if dir.isEmpty then rel
  else if rel.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ rel
  else dir ++ [47] ++ rel

private def resolveScopedAdminPath (ctx : NodeRuntimeCtx) (rel : ScopedRelPath) : Bytes :=
  if rel.head.bytes == ascii "src" || rel.head.bytes == ascii "spec" then
    joinPath ctx.nodeDir rel.toBytes
  else
    joinPath ctx.workspaceDir rel.toBytes

private def validateAdminPath (ctx : NodeRuntimeCtx) (label : String) (requireLean : Bool)
    (raw : String) : Except Bytes Bytes :=
  match ScopedRelPath.ofString raw with
  | none =>
    .error (ascii ("INVALID_" ++ label ++ ": must be a safe relative path without leading / or .."))
  | some rel =>
    if requireLean && !raw.endsWith ".lean" then
      .error (ascii ("INVALID_" ++ label ++ ": expected a .lean profile file path"))
    else
      .ok (resolveScopedAdminPath ctx rel)

private def validateGenRoot (ctx : NodeRuntimeCtx) (raw : String) : Except Bytes Bytes :=
  if raw.isEmpty then
    .ok (joinPath ctx.workspaceDir (ascii ".lojita/generations"))
  else
    validateAdminPath ctx "GEN_ROOT" false raw

private def validateGenName (raw : String) : Except Bytes Bytes :=
  let eff := if raw.isEmpty then "current" else raw
  match PathSeg.ofString eff with
  | none =>
    .error (ascii "INVALID_GEN_NAME: genName must be a single safe generation name or SHA-256 segment")
  | some seg =>
    if seg.bytes.head? == some 45 then
      .error (ascii "INVALID_GEN_NAME: genName must not start with `-`")
    else
      .ok seg.bytes

/-- Supported subcommands of `.lojita/lojita-lean4d-ctl`. -/
inductive Lean4dCtlSubcmd where
  | initDefault
  | applyConf
  | validate
  | showConfig
  | rollback
  | listGens
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for invoking `.lojita/lojita-lean4d-ctl` directly via `execve` (zero shell). -/
structure Lean4dCtlArgs where
  /-- Subcommand to run: `initDefault`, `applyConf`, `validate`, `showConfig` (default), `rollback`, or `listGens`. -/
  subcmd   : Lean4dCtlSubcmd := .showConfig
  /-- Safe relative path to a `lean4d.conf` file (required for `applyConf` and `validate`; optional for `showConfig`). -/
  confPath : String := ""
  /-- Optional safe relative generations root directory (empty defaults to `<workspace>/.lojita/generations`). -/
  genRoot  : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Typed external CLI model wrapping `.lojita/lojita-lean4d-ctl` via `spawnChild` (`execve`, zero shell).
    Manages `Lean4dNixConfig` validation, activation, inspection, listing, and atomic generation rollback. -/
def lean4dCtlTool : ExternalCliToolDef Lean4dCtlArgs where
  toolName     := "lojita_lean4d_ctl"
  scopeKind    := .metaOrch
  footprint    := {
    opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
    mutatesOutsideSrc  := true
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := ascii ".lojita/lojita-lean4d-ctl"
  expectedSeal := none
  buildArgv    := fun ctx args => do
    let argv0 : Bytes := joinPath ctx.workspaceDir (ascii ".lojita/lojita-lean4d-ctl")
    let effGenRoot ← validateGenRoot ctx args.genRoot
    match args.subcmd with
    | .initDefault =>
      return ([argv0, ascii "init-default", effGenRoot], none)
    | .applyConf =>
      let confAbs ← validateAdminPath ctx "CONF_PATH" false args.confPath
      return ([argv0, ascii "apply-conf", confAbs, effGenRoot], none)
    | .validate =>
      let confAbs ← validateAdminPath ctx "CONF_PATH" false args.confPath
      return ([argv0, ascii "validate", confAbs], none)
    | .showConfig =>
      let confAbs ←
        if args.confPath.isEmpty then
          Except.ok (joinPath effGenRoot (ascii "current/lean4d.conf"))
        else
          validateAdminPath ctx "CONF_PATH" false args.confPath
      return ([argv0, ascii "show-config", confAbs], none)
    | .rollback =>
      return ([argv0, ascii "rollback", effGenRoot], none)
    | .listGens =>
      return ([argv0, ascii "list-gens", effGenRoot], none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then ToolOutcome.okStr "OK" else ToolOutcome.ok outBs
    else
      ToolOutcome.err (ascii ("LOJITA_LEAN4D_CTL_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs)

theorem lean4dCtlTool_footprint_ok :
    externalFootprintMatchesScope lean4dCtlTool.scopeKind lean4dCtlTool.footprint = true :=
  rfl

/-- Supported subcommands of `.lojita/lojita-lean4d-rebuild`. -/
inductive Lean4dRebuildSubcmd where
  | build
  | activate
  | rollback
  | listGens
  | showGen
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for invoking `.lojita/lojita-lean4d-rebuild` directly via `execve` (zero shell). -/
structure Lean4dRebuildArgs where
  /-- Subcommand to run: `build`, `activate`, `rollback`, `listGens` (default), or `showGen`. -/
  subcmd          : Lean4dRebuildSubcmd := .listGens
  /-- Safe relative `.lean` profile module defining `config : Lean4dNixConfig` and `config_valid` (required for `build` and `activate`). -/
  profileLeanFile : String := ""
  /-- Generation identifier for `showGen` (`current`, `last-known-good`, or content-addressed SHA-256 hash; default `current`). -/
  genName         : String := "current"
  /-- Optional safe relative generations root directory (empty defaults to `<workspace>/.lojita/generations`). -/
  genRoot         : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Typed external CLI model wrapping `.lojita/lojita-lean4d-rebuild` via `spawnChild` (`execve`, zero shell).
    Verifies Lean 4 `Lean4dNixConfig` profiles and certified `EvictStrategy` proofs, builds content-addressed daemon generations, and manages atomic activation or rollback. -/
def lean4dRebuildTool : ExternalCliToolDef Lean4dRebuildArgs where
  toolName     := "lojita_lean4d_rebuild"
  scopeKind    := .metaOrch
  footprint    := {
    opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
    mutatesOutsideSrc  := true
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := ascii ".lojita/lojita-lean4d-rebuild"
  expectedSeal := none
  buildArgv    := fun ctx args => do
    let argv0 : Bytes := joinPath ctx.workspaceDir (ascii ".lojita/lojita-lean4d-rebuild")
    let effGenRoot ← validateGenRoot ctx args.genRoot
    match args.subcmd with
    | .build =>
      let profAbs ← validateAdminPath ctx "PROFILE_LEAN_FILE" true args.profileLeanFile
      return ([argv0, ascii "build", profAbs, effGenRoot], none)
    | .activate =>
      let profAbs ← validateAdminPath ctx "PROFILE_LEAN_FILE" true args.profileLeanFile
      return ([argv0, ascii "activate", profAbs, effGenRoot], none)
    | .rollback =>
      return ([argv0, ascii "rollback", effGenRoot], none)
    | .listGens =>
      return ([argv0, ascii "list-gens", effGenRoot], none)
    | .showGen =>
      let genSeg ← validateGenName args.genName
      return ([argv0, ascii "show-gen", genSeg, effGenRoot], none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then ToolOutcome.okStr "OK" else ToolOutcome.ok outBs
    else
      ToolOutcome.err (ascii ("LOJITA_LEAN4D_REBUILD_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs)

theorem lean4dRebuildTool_footprint_ok :
    externalFootprintMatchesScope lean4dRebuildTool.scopeKind lean4dRebuildTool.footprint = true :=
  rfl

end LojitaSys.Catalog.ExtLean4dAdminTools
