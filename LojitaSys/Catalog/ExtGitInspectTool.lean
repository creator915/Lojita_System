import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedPath
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.ExtGitInspectTool
open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Component.Spec

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

/-- Supported read-only Git repository inspection subcommands. -/
inductive GitInspectAction where
  | status
  | diffStat
  | logOneline
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for read-only Git inspection of the active workspace via direct `execve`. -/
structure GitInspectArgs where
  /-- Inspection action to run: `status` (`git status --short`), `diffStat` (`git diff --stat`), or `logOneline` (`git log --oneline -n 10`). -/
  action  : GitInspectAction := .status
  /-- Optional validated relative path inside the workspace (no leading `/` or `..`) to scope the Git query. -/
  subPath : String := ""
  deriving Repr, DecidableEq, Inhabited

private def actionArgs : GitInspectAction → List Bytes
  | .status     => [ascii "status", ascii "--short"]
  | .diffStat   => [ascii "diff", ascii "--stat"]
  | .logOneline => [ascii "log", ascii "--oneline", ascii "-n", ascii "10"]

/-- Read-only Git repository inspection tool wrapping `/usr/bin/git` via `spawnChild` (`execve`, zero shell).
    Supports `status --short`, `diff --stat`, and `log --oneline -n 10` without mutating repository state. -/
def gitInspectTool : ExternalCliToolDef GitInspectArgs where
  toolName     := "lojita_git_inspect"
  scopeKind    := .metaPerception
  footprint    := {
    opClasses          := [.acquire, .observe, .getAttr, .release]
    mutatesOutsideSrc  := false
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := ascii "/usr/bin/git"
  expectedSeal := none
  buildArgv    := fun ctx args =>
    let baseArgv : List Bytes := [ascii "git", ascii "-C", ctx.workspaceDir] ++ actionArgs args.action
    if args.subPath.isEmpty then
      .ok (baseArgv, none)
    else
      match ScopedRelPath.ofString args.subPath with
      | none =>
        .error (ascii "INVALID_SUBPATH: subPath must be a safe relative path without leading / or ..")
      | some rel =>
        .ok (baseArgv ++ [ascii "--", rel.toBytes], none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then
        ToolOutcome.okStr "(clean / no output)"
      else
        ToolOutcome.ok outBs
    else
      ToolOutcome.err (ascii ("GIT_INSPECT_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs)

end LojitaSys.Catalog.ExtGitInspectTool
