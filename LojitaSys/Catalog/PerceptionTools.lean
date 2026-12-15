import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaSys.Scope.ScopedFs
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.PerceptionTools
open LojitaCtx.Posix LojitaSys.Scope.ScopedFs LojitaSys.Component.Spec

private def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

private def exceptToOutcome : Except Bytes Bytes → ToolOutcome
  | .ok bs   => ToolOutcome.ok bs
  | .error e => ToolOutcome.err e

/-- Arguments for reading a line slice from an authorized node or ambient workspace file. -/
structure ReadFileArgs where
  /-- Relative path under the node (`spec/...`, `src/...`) or read-only ambient workspace (`LojitaCtx/...`, `Ownership/...`, `LojitaKernel/...`, `LojitaSys/...`, `.lake/packages/mathlib/...`). Rejects leading `/`, `..`, `.node`, and `.lojita`. -/
  path      : String
  /-- 1-based inclusive starting line number (`0` or `1` starts at line 1). -/
  startLine : Nat := 1
  /-- 1-based inclusive ending line number (`0` reads up to 800 lines from `startLine`). -/
  endLine   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def exceptBAToOutcome : Except Bytes ByteArray → ToolOutcome
  | .ok ba   => ToolOutcome.okBA ba
  | .error e => ToolOutcome.err e

private def readFileRun (ctx : NodeRuntimeCtx) (args : ReadFileArgs) :=
  (readAllowedFileMachineBA ctx.nodeDir ctx.workspaceDir (utf8Bytes args.path) args.startLine args.endLine).map
    exceptBAToOutcome

/-- Read numbered UTF-8 lines from a file inside `$LOJITA_NODE_DIR/{spec,src}` or read-only `$LOJITA_WORKSPACE` ambient libraries via pinned `DirFd` + `O_NOFOLLOW`.
    Strictly read-only (`nonMutatingClasses_preserve_namespace`) and blocks `.node`/`.lojita` secret paths. -/
def readFileTool :=
  NativeToolDef.mk "lojita_read_file" .metaPerception
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    readFileRun

/-- Arguments for listing directory entries within the authorized node and ambient library view. -/
structure ListDirArgs where
  /-- Relative directory path (`spec`, `src`, `LojitaCtx`, `Ownership`, `LojitaKernel`, `LojitaSys`, or `.lake/packages/mathlib/...`). Empty string lists the top-level authorized roots. -/
  path : String := ""
  deriving Repr, DecidableEq, Inhabited

private def listDirRun (ctx : NodeRuntimeCtx) (args : ListDirArgs) :=
  (listAllowedDirMachine ctx.nodeDir ctx.workspaceDir (utf8Bytes args.path)).map
    exceptToOutcome

/-- List directory entries under `$LOJITA_NODE_DIR/{spec,src}` or read-only `$LOJITA_WORKSPACE` ambient libraries via pinned `DirFd` + `O_NOFOLLOW`.
    Never mutates filesystem state and hides dotfiles and internal `.node`/`.lojita` directories. -/
def listDirTool :=
  NativeToolDef.mk "lojita_list_dir" .metaPerception
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    listDirRun

/-- Arguments for recursive pure frozen-IO substring search across authorized source files. -/
structure SearchTextArgs where
  /-- Non-empty UTF-8 substring to search for across matching files. -/
  query   : String
  /-- Relative directory root to search (`spec`, `src`, `LojitaCtx`, `Ownership`, `LojitaKernel`, `LojitaSys`, or `.lake/packages/mathlib/...`). Defaults to `src`. -/
  dir     : String := "src"
  /-- Optional filename suffix filter (e.g. `.lean`, `.md`, `.prog`). Empty matches standard source and documentation files. -/
  ext     : String := ""
  /-- Maximum number of matching lines to return (default 50, capped at 120). -/
  maxHits : Nat := 50
  deriving Repr, DecidableEq, Inhabited

private def searchTextRun (ctx : NodeRuntimeCtx) (args : SearchTextArgs) :=
  (searchAllowedTextMachine ctx.nodeDir ctx.workspaceDir
    (utf8Bytes args.dir) (utf8Bytes args.query) (utf8Bytes args.ext) args.maxHits).map
    exceptToOutcome

/-- Search UTF-8 text files recursively by substring inside `$LOJITA_NODE_DIR/{spec,src}` or read-only `$LOJITA_WORKSPACE` ambient libraries via pinned `DirFd` + `O_NOFOLLOW`.
    Because `#check`/`#print` are disabled in `lojita-kerneld`, use this and `lojita_read_file` to inspect exact definitions and theorems in source:
    - Categorical core & oracle: `LojitaCtx/ColoredPolycategory/{Core,Functor,Equipment}.lean`, `LojitaCtx/Oracle/{Base,Coalg,Spec,WireFunctor,PosixFunctor}.lean`.
    - POSIX syscalls, `runPrefix`, buffered I/O & kernel frame theorems: `LojitaCtx/Posix/{PolyOp,Types,ExtTypes,Tty,Program,PolyMeta,PolyHandleLaws}.lean`, `LojitaCtx/Io/{Buf,FsLib}.lean`.
    - Ownership, sequents & Mathlib: `Ownership/{Base,Spec,Prog,ModelFunctor,PosixLaws,PosixFunctor}.lean`, `LojitaKernel/{Kernel,ComputableRefute}.lean`, `LojitaSys/*`, `.lake/packages/mathlib/Mathlib/...`. -/
def searchTextTool :=
  NativeToolDef.mk "lojita_search_text" .metaPerception
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    searchTextRun

end LojitaSys.Catalog.PerceptionTools
