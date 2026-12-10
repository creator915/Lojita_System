import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.SrcEditTools
open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs LojitaSys.Component.Spec

private def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

/-- Arguments for atomically writing a source file strictly under `$LOJITA_NODE_DIR/src/`. -/
structure WriteSrcArgs where
  /-- Relative file path strictly inside `$LOJITA_NODE_DIR/src/` (e.g. `Solution.lean` or `src/Solution.lean`). Rejects leading `/`, `..`, `.`, NUL bytes, and hidden segments. -/
  relPath : String
  /-- Complete UTF-8 file content to write atomically via pinned `DirFd` (`O_NOFOLLOW`). -/
  content : String
  deriving Repr, DecidableEq, Inhabited

private def writeSrcRun (ctx : NodeRuntimeCtx) (args : WriteSrcArgs) :=
  let body := utf8Bytes args.content
  (writeSrcFileMachine ctx.nodeDir (utf8Bytes args.relPath) body).map fun
    | .ok writtenRel =>
      ToolOutcome.ok (utf8Bytes "WROTE " ++ writtenRel ++ utf8Bytes " (" ++ natBytes body.length ++ utf8Bytes " bytes)")
    | .error err =>
      ToolOutcome.err err

/-- Atomically create or overwrite a Lean 4 source file strictly inside `$LOJITA_NODE_DIR/src/` via pinned-`DirFd` `O_NOFOLLOW` traversal.
    For multi-file designs, separating concise `*Base.lean` / `*Spec.lean` blueprints (`~80-180` lines: base polycategories, types, functor signatures, theorem statements) from `*Proofs.lean` / `*Impl.lean` keeps interfaces readable. Begin every file with `import ...` followed immediately by `namespace <ExactModName>` ... `end <ExactModName>` (no module doc-comment blocks before `namespace`). -/
def writeSrcTool :=
  NativeToolDef.mk "lojita_write_src" .metaSrcEdit
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    writeSrcRun

/-- Arguments for exact-substring surgical editing of a file strictly under `$LOJITA_NODE_DIR/src/`. -/
structure EditSrcArgs where
  /-- Relative file path strictly inside `$LOJITA_NODE_DIR/src/` (no leading `/`, `..`, or hidden segments). -/
  relPath     : String
  /-- Exact non-empty UTF-8 target text to locate inside the file. -/
  target      : String
  /-- Replacement UTF-8 text substituted for the matched target. -/
  replacement : String
  /-- When `false` (default), requires a unique match; when `true`, replaces every exact occurrence. -/
  replaceAll  : Bool := false
  deriving Repr, DecidableEq, Inhabited

private def editSrcRun (ctx : NodeRuntimeCtx) (args : EditSrcArgs) :=
  (editSrcFileMachine ctx.nodeDir (utf8Bytes args.relPath)
    (utf8Bytes args.target) (utf8Bytes args.replacement) args.replaceAll).map fun
    | .ok (editedRel, cnt) =>
      ToolOutcome.ok (utf8Bytes "EDITED " ++ editedRel ++ utf8Bytes " (" ++ natBytes cnt ++ utf8Bytes " replacements)")
    | .error err =>
      ToolOutcome.err err

/-- Perform exact-match text replacement atomically on a source file strictly inside `$LOJITA_NODE_DIR/src/` via pinned `DirFd` + `O_NOFOLLOW`. -/
def editSrcTool :=
  NativeToolDef.mk "lojita_edit_src" .metaSrcEdit
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    editSrcRun

/-- Arguments for unlinking a file strictly under `$LOJITA_NODE_DIR/src/`. -/
structure DeleteSrcArgs where
  /-- Relative file path strictly inside `$LOJITA_NODE_DIR/src/` to remove (no leading `/`, `..`, or hidden segments). -/
  relPath : String
  deriving Repr, DecidableEq, Inhabited

private def deleteSrcRun (ctx : NodeRuntimeCtx) (args : DeleteSrcArgs) :=
  (deleteSrcFileMachine ctx.nodeDir (utf8Bytes args.relPath)).map fun
    | .ok deletedRel =>
      ToolOutcome.ok (utf8Bytes "DELETED " ++ deletedRel)
    | .error err =>
      ToolOutcome.err err

/-- Delete a regular file strictly inside `$LOJITA_NODE_DIR/src/` using validated `ScopedRelPath` and pinned-`DirFd` `O_NOFOLLOW` traversal. -/
def deleteSrcTool :=
  NativeToolDef.mk "lojita_delete_src" .metaSrcEdit
    { opClasses          := [.acquire, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    deleteSrcRun

end LojitaSys.Catalog.SrcEditTools
