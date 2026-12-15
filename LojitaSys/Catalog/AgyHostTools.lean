import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Catalog.AgyHostTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs
open LojitaSys.Closure.Spec LojitaSys.Component.Spec
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/- ## 1. Pure Helpers, Auto-Import DAG Scanner, and Child Execution -/

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBs (n : Nat) : Bytes :=
  utf8 (toString n)

private def isDotOrDotDot (bs : Bytes) : Bool :=
  bs == [46] || bs == [46, 46]

private def hasDotDotSeg (p : Bytes) : Bool :=
  (splitByte 47 p).any (fun seg => seg == [46, 46])

private def isUnderDir (root path : Bytes) : Bool :=
  path == root || hasPrefixBytes (root ++ [47]) path

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

private def loopMach {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def isIdentByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def stripBlockComment (depth : Nat) : Bytes → Nat × Bytes
  | [] => (depth, [])
  | 47 :: 45 :: rest => stripBlockComment (depth + 1) rest
  | 45 :: 47 :: rest =>
    if depth > 0 then stripBlockComment (depth - 1) rest
    else (0, 45 :: 47 :: rest)
  | b :: rest =>
    if depth > 0 then stripBlockComment depth rest
    else (0, b :: rest)

private def parseImportLine (line : Bytes) : Option Bytes :=
  let t0 := trimBytes line
  let t1 :=
    if hasPrefixBytes (utf8 "public ") t0 then trimBytes (t0.drop 7)
    else if hasPrefixBytes (utf8 "private ") t0 then trimBytes (t0.drop 8)
    else t0
  let t2 := if hasPrefixBytes (utf8 "meta ") t1 then trimBytes (t1.drop 5) else t1
  if hasPrefixBytes (utf8 "import ") t2 then
    let r0 := trimBytes (t2.drop 7)
    let r1 := if hasPrefixBytes (utf8 "all ") r0 then trimBytes (r0.drop 4) else r0
    let tok := r1.takeWhile isIdentByte
    if tok.isEmpty then none else some tok
  else none

private def parseLeadingImports (src : Bytes) : List Bytes :=
  let rec go (depth : Nat) (lines : List Bytes) (acc : List Bytes) : List Bytes :=
    match lines with
    | [] => acc.reverse
    | l :: ls =>
      let (d', rem) := stripBlockComment depth l
      if d' > 0 then go d' ls acc
      else
        let t := trimBytes rem
        if t.isEmpty || hasPrefixBytes (utf8 "--") t || t == utf8 "module" || t == utf8 "prelude" then
          go 0 ls acc
        else
          match parseImportLine t with
          | some m =>
            if acc.contains m then go 0 ls acc else go 0 ls (m :: acc)
          | none => acc.reverse
  go 0 (splitByte 10 src) []

private def isAmbientRoot (modName : Bytes) : Bool :=
  let root := modName.takeWhile (fun b => b != 46)
  root == utf8 "LojitaCtx" || root == utf8 "Init" || root == utf8 "Std" ||
  root == utf8 "Batteries" || root == utf8 "Mathlib" || root == utf8 "Lean" ||
  root == utf8 "Lake" || root == utf8 "Aesop" || root == utf8 "Qq" ||
  root == utf8 "Plausible" || root == utf8 "ProofWidgets" ||
  root == utf8 "ImportGraph" || root == utf8 "Cli"

private def modNameToWsLeanPath (workspace modName : Bytes) : Bytes :=
  let rel := modName.map (fun b => if b == 46 then 47 else b) ++ utf8 ".lean"
  joinPath workspace rel

private def inferEntryFromSrc (src : Bytes) : Bytes :=
  let nsPre := utf8 "namespace "
  let rec go : List Bytes → Bytes
    | [] => []
    | l :: ls =>
      let t := trimBytes l
      if hasPrefixBytes nsPre t then
        let rest := trimBytes (t.drop nsPre.length)
        let modName := rest.takeWhile isIdentByte
        if modName.isEmpty then go ls else modName ++ utf8 ".app"
      else go ls
  go (splitByte 10 src)

/-- Recursively discover local workspace `.lean` dependencies of `rootImports` in topological order
    via pure frozen-IO DFS (skips prebuilt ambient roots like `LojitaCtx.*`, `Mathlib.*`, `Std.*`). -/
private def resolveAutoDepsFromImportsMachine (workspace : Bytes) (rootImports : List Bytes) :=
  let initStack : List (Bytes × Bool) :=
    (rootImports.filter (fun m => !isAmbientRoot m)).map (fun m =>
      (modNameToWsLeanPath workspace m, false))
  let State := List (Bytes × Bool) × List Bytes × List Bytes × List Bytes
  -- (workStack, inProgress, visited, topoAccReversed)
  loopMach (initStack, ([] : List Bytes), ([] : List Bytes), ([] : List Bytes)) fun
      (stack, inProg, visited, acc) =>
    PosixMachine.doneOr (A := State ⊕ List Bytes) <|
      match stack with
      | [] => .inl (.inr acc.reverse)
      | (path, true) :: rest =>
        let nextAcc := if acc.contains path then acc else path :: acc
        let nextVis := if visited.contains path then visited else path :: visited
        let nextInP := inProg.filter (fun p => p != path)
        .inl (.inl (rest, nextInP, nextVis, nextAcc))
      | (path, false) :: rest =>
        if visited.contains path || inProg.contains path then
          .inl (.inl (rest, inProg, visited, acc))
        else
          .inr <|
            (readFileBytesMachine path).map fun rRes =>
              match rRes with
              | .error _ =>
                .inl (rest, inProg, path :: visited, acc)
              | .ok raw =>
                let imps := (parseLeadingImports raw).filter (fun m => !isAmbientRoot m)
                let childPaths := imps.map (fun m => modNameToWsLeanPath workspace m)
                let childTasks := childPaths.map (fun cp => (cp, false))
                .inl (childTasks ++ (path, true) :: rest, path :: inProg, visited, acc)

private def resolveAutoDepsForFileMachine (workspace mainPath : Bytes)
    (extraDeps : List Bytes) (autoDeps : Bool) :=
  PosixMachine.doneOr (A := List Bytes) <|
    if !autoDeps then
      .inl (dedupBytes (extraDeps.filter (fun p => p != mainPath)))
    else
      .inr <|
        (readFileBytesMachine mainPath).bind fun rRes =>
          PosixMachine.doneOr (A := List Bytes) <|
            match rRes with
            | .error _ => .inl (dedupBytes (extraDeps.filter (fun p => p != mainPath)))
            | .ok raw =>
              let rootImps := parseLeadingImports raw
              .inr <|
                (resolveAutoDepsFromImportsMachine workspace rootImps).map fun autoList =>
                  dedupBytes ((autoList ++ extraDeps).filter (fun p => p != mainPath))

private def readDirEntriesRawMachine (dirPath : Bytes) :=
  let dFlags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dirPath dFlags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes (List DirEntry)) <|
      match oRes with
      | .ok dfd =>
        .inr <|
          (loopMach ([] : List DirEntry) fun acc =>
            PosixMachine.ofFree (A := List DirEntry ⊕ List DirEntry) do
              let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries dfd 128)).toSys hFs
              match r with
              | .ok [] => return .inr acc.reverse
              | .ok es => return .inl (es.reverse ++ acc)
              | _      => return .inr acc.reverse
          ).bind fun es =>
            PosixMachine.ofFree (A := Except Bytes (List DirEntry)) do
              let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
              return .ok (es.filter (fun e => !isDotOrDotDot e.name))
      | _ => .inl (.error (utf8 "OPEN_DIR_FAILED: " ++ dirPath))

private def searchFileLines (path query : Bytes) (raw : Bytes) (limit : Nat) : List Bytes :=
  let rec go (idx : Nat) (rem : List Bytes) (acc : List Bytes) (cnt : Nat) : List Bytes :=
    if cnt >= limit then acc.reverse
    else
      match rem with
      | [] => acc.reverse
      | l :: ls =>
        if containsSubstr query l then
          let hit := path ++ [58] ++ natBs idx ++ [58] ++ (l.take 240)
          go (idx + 1) ls (hit :: acc) (cnt + 1)
        else
          go (idx + 1) ls acc cnt
  go 1 (splitByte 10 raw) [] 0

private def isDefaultTextExt (extFilter name : Bytes) : Bool :=
  if extFilter.isEmpty then
    endsWithBytes (utf8 ".lean") name ||
    endsWithBytes (utf8 ".prog") name ||
    endsWithBytes (utf8 ".md") name ||
    endsWithBytes (utf8 ".json") name ||
    endsWithBytes (utf8 ".conf") name ||
    endsWithBytes (utf8 ".c") name ||
    endsWithBytes (utf8 ".h") name
  else
    endsWithBytes extFilter name

private def searchWorkspaceTreeMachine (rootDir query extFilter : Bytes) (maxHits : Nat) :=
  let capHits := if maxHits == 0 then 50 else min maxHits 150
  let State := List Bytes × List Bytes × Nat × Nat
  loopMach ([rootDir], ([] : List Bytes), 0, 0) fun (stack, hits, hCnt, fCnt) =>
    PosixMachine.doneOr (A := State ⊕ Bytes) <|
      if hCnt >= capHits || fCnt >= 3000 then
        .inl (.inr (if hits.isEmpty then utf8 "(no matches)" else joinLines hits.reverse))
      else
        match stack with
        | [] =>
          .inl (.inr (if hits.isEmpty then utf8 "(no matches)" else joinLines hits.reverse))
        | cur :: rest =>
          .inr <|
            (readDirEntriesRawMachine cur).bind fun dRes =>
              eitherMachine <|
                match dRes with
                | .ok entries =>
                  let skipDir (n : Bytes) : Bool :=
                    n == utf8 ".git" || n == utf8 ".lake" || n == utf8 ".lojita" ||
                    n == utf8 "build"
                  let subDirs := entries.filterMap fun e =>
                    if e.kind == .directory && !skipDir e.name then some (joinPath cur e.name) else none
                  let matchFiles := entries.filterMap fun e =>
                    if e.kind != .directory && isDefaultTextExt extFilter e.name then
                      some (joinPath cur e.name)
                    else none
                  .inl (PosixMachine.ofFree (A := State ⊕ Bytes)
                    (pure (.inl (matchFiles ++ subDirs ++ rest, hits, hCnt, fCnt))))
                | .error _ =>
                  .inr <|
                    (readFileBytesMachine cur).map fun rRes =>
                      match rRes with
                      | .ok raw =>
                        let found := searchFileLines cur query raw (capHits - hCnt)
                        .inl (rest, found.reverse ++ hits, hCnt + found.length, fCnt + 1)
                      | .error _ =>
                        .inl (rest, hits, hCnt, fCnt + 1)

/-- Spawn a child process in an isolated process group (`newProcessGroup := true`) with bounded
    `poll` timeout and process-group `-SIGKILL` + `childReap` cleanup, capturing stdout & stderr. -/
private def runChildBoundedMachine (ctx : NodeRuntimeCtx) (program : Bytes)
    (argv : List Bytes) (workDir : Bytes) (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 120000 else min timeoutMs 600000
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let stamp := natBs stampNs
    let lojitaDir := joinPath ctx.workspaceDir (utf8 ".lojita")
    let outPath := joinPath lojitaDir (utf8 ".tmp_agy_out_" ++ stamp)
    let errPath := joinPath lojitaDir (utf8 ".tmp_agy_err_" ++ stamp)
    (PosixMachine.ofFree (A := Except Bytes (Fd × Nat)) do
      let _ ← mkdirIfMissingFree lojitaDir
      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
      let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8 "/dev/null") rFlags 0)).toSys hFs
      let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
      let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
      match iRes, oRes, eRes with
      | .ok ifd, .ok ofd, .ok efd =>
        let t0Ns ← clockNsFree
        let spec : SpawnSpec := {
          program         := program
          argv            := program :: argv
          envOverride     := none
          cwd             := some workDir
          fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
          newProcessGroup := true
        }
        let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, t0Ns / 1000000)
        | _       => return .error (utf8 "SPAWN_FAILED: " ++ program)
      | ri, ro, re =>
        match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        return .error (utf8 "OPEN_CHILD_IO_FAILED")
    ).bind fun spRes =>
      eitherMachine <|
        match spRes with
        | .error e =>
          .inl <| PosixMachine.ofFree (A := Except Bytes (Bool × Nat × Nat × Bytes × Bytes)) do
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
            return .error e
        | .ok (cfd, t0Ms) =>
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
                let t1Ns ← clockNsFree
                let t1Ms := t1Ns / 1000000
                let dt := if t1Ms >= t0Ms then t1Ms - t0Ms else 0
                let rc :=
                  match rRes with
                  | .ok (some cr) =>
                    match cr.status with
                    | .exited c   => c
                    | .signaled s => 128 + s
                  | _ => 1
                return (finished, rc, dt)
              ).bind fun (finished, rc, dt) =>
                (readFileBytesMachine outPath).bind fun oRead =>
                  (readFileBytesMachine errPath).bind fun eRead =>
                    PosixMachine.ofFree (A := Except Bytes (Bool × Nat × Nat × Bytes × Bytes)) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                      let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                      let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                      return .ok (finished, rc, dt, outBs, errBs)

private def formatBoundedChildOutcome (r : Except Bytes (Bool × Nat × Nat × Bytes × Bytes)) : ToolOutcome :=
  match r with
  | .error e => ToolOutcome.err e
  | .ok (finished, rc, dt, outBs, errBs) =>
    let hdr :=
      if finished then
        utf8 "EXIT=" ++ natBs rc ++ utf8 " ELAPSED_MS=" ++ natBs dt ++ [10]
      else
        utf8 "TIMEOUT_KILLED after " ++ natBs dt ++ utf8 "ms\n"
    let body := hdr ++ outBs ++ (if errBs.isEmpty then [] else utf8 "\nSTDERR:\n" ++ errBs)
    { isError := (!finished || rc != 0), text := body }

private def buildExeAtomicHostMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
    (mainPath entry outBin : Bytes) :=
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let tmpBin := outBin ++ utf8 ".tmp." ++ natBs stampNs
    (buildExeAndSealMachine sockPath casDir depPaths mainPath entry tmpBin).bind fun r =>
      PosixMachine.ofFree (A := Except Bytes ExeSeal) do
        match r with
        | .error e =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
          return .error e
        | .ok es =>
          let rnRes ← FreeSys.call
            (PolyOp.mutate (.graph (.rename none tmpBin none outBin false false))).toSys hFs
          match rnRes with
          | .ok () => return .ok es
          | _ =>
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpBin false))).toSys hFs
            return .error (utf8 "ATOMIC_RENAME_FAILED: " ++ outBin)

/- ## 2. Workspace Perception & Read-Only Git Tools -/

/-- Arguments for listing directory entries anywhere in the workspace via pure frozen-IO syscalls. -/
structure AgyListDirArgs where
  /-- Directory path (relative to `LOJITA_WORKSPACE` or absolute; empty defaults to `LOJITA_WORKSPACE`). -/
  path : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyListDirRun (ctx : NodeRuntimeCtx) (args : AgyListDirArgs) :=
  let raw := utf8 args.path
  let target := if raw.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir raw
  (readDirEntriesRawMachine target).map fun
    | .error e => ToolOutcome.err e
    | .ok (es : List DirEntry) =>
      let lines : List Bytes := es.map fun (e : DirEntry) => if e.kind == FileKind.directory then e.name ++ [47] else e.name
      ToolOutcome.ok (joinLines lines)

/-- List directory entries anywhere in the workspace using pure frozen-IO `dirEntries` syscalls (zero bash/ls). -/
def agyListDirTool :=
  NativeToolDef.mk "agy_list_dir" .metaPerception
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyListDirRun

/-- Arguments for recursive substring search across workspace source and documentation files. -/
structure AgySearchTextArgs where
  /-- Non-empty UTF-8 substring to search for. -/
  query   : String
  /-- Directory to search (relative to `LOJITA_WORKSPACE` or absolute; empty defaults to `LOJITA_WORKSPACE`). -/
  dir     : String := ""
  /-- Optional filename suffix filter (e.g. `.lean`, `.prog`, `.md`; empty searches common source/doc extensions). -/
  ext     : String := ""
  /-- Maximum number of matching lines to return (default 50, capped at 150). -/
  maxHits : Nat := 50
  deriving Repr, DecidableEq, Inhabited

private def agySearchTextRun (ctx : NodeRuntimeCtx) (args : AgySearchTextArgs) :=
  let q := utf8 args.query
  let dRaw := utf8 args.dir
  let target := if dRaw.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir dRaw
  PosixMachine.doneOr (A := ToolOutcome) <|
    if q.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: query is required")
    else
      .inr <|
        (searchWorkspaceTreeMachine target q (utf8 args.ext) args.maxHits).map ToolOutcome.ok

/-- Recursively search workspace text files by substring using pure frozen-IO syscalls (zero bash/rg/grep; skips `.git`, `.lake`, `.lojita`, `build`). -/
def agySearchTextTool :=
  NativeToolDef.mk "agy_search_text" .metaPerception
    { opClasses          := [.acquire, .observe, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agySearchTextRun

/-- Read-only Git inspection actions executed via direct `execve` (`/usr/bin/git`). -/
inductive AgyGitAction where
  | status
  | diff
  | diffStat
  | diffCached
  | logOneline
  | branch
  | showStat
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for read-only Git repository inspection in `LOJITA_WORKSPACE`. -/
structure AgyGitArgs where
  /-- Read-only Git subcommand: `status`, `diff`, `diffStat`, `diffCached`, `logOneline`, `branch`, or `showStat`. -/
  action  : AgyGitAction := .status
  /-- Optional relative path inside the workspace (no leading `/` or `..`) to scope `diff`/`log`/`status`. -/
  subPath : String := ""
  /-- Optional revision/commit ref (for `showStat` or `logOneline`, e.g. `HEAD~1`; no leading `-`). -/
  rev     : String := ""
  /-- Maximum commit count for `logOneline` (default 15, capped at 50). -/
  limit   : Nat := 15
  deriving Repr, DecidableEq, Inhabited

private def isSafeRev (s : String) : Bool :=
  let bs := utf8 s
  !bs.isEmpty && bs.head? != some 45 &&
  bs.all (fun b =>
    (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
    b == 46 || b == 47 || b == 95 || b == 45 || b == 126 || b == 94 || b == 58)

/-- Read-only Git inspector wrapping `/usr/bin/git` via `spawnChild` (`execve`, zero shell).
    Supports `status`, `diff`, `diffStat`, `diffCached`, `logOneline`, `branch`, and `showStat`. -/
def agyGitTool : ExternalCliToolDef AgyGitArgs where
  toolName     := "agy_git"
  scopeKind    := .metaPerception
  footprint    := {
    opClasses          := [.acquire, .observe, .getAttr, .release]
    mutatesOutsideSrc  := false
    spawnsProcesses    := true
    requiresParentAuth := false
  }
  pinnedBin    := utf8 "/usr/bin/git"
  expectedSeal := none
  buildArgv    := fun ctx args =>
    let capN := if args.limit == 0 then 15 else min args.limit 50
    let base : List Bytes := [utf8 "git", utf8 "-C", ctx.workspaceDir]
    let revCheck : Except Bytes (Option Bytes) :=
      if args.rev.isEmpty then .ok none
      else if isSafeRev args.rev then .ok (some (utf8 args.rev))
      else .error (utf8 "INVALID_REV: revision must not start with `-` or contain unsafe chars")
    let subCheck : Except Bytes (Option Bytes) :=
      if args.subPath.isEmpty then .ok none
      else match ScopedRelPath.ofString args.subPath with
        | some rel => .ok (some rel.toBytes)
        | none     => .error (utf8 "INVALID_SUBPATH: must be a safe relative path without `/` prefix or `..`")
    match revCheck, subCheck with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok rev?, .ok sub? =>
      let cmdArgs : List Bytes :=
        match args.action with
        | .status     => [utf8 "status", utf8 "--short", utf8 "--branch"]
        | .diff       => [utf8 "diff"] ++ (match rev? with | some r => [r] | none => [])
        | .diffStat   => [utf8 "diff", utf8 "--stat"] ++ (match rev? with | some r => [r] | none => [])
        | .diffCached => [utf8 "diff", utf8 "--cached"]
        | .logOneline => [utf8 "log", utf8 "--oneline", utf8 "-n", natBs capN] ++
                         (match rev? with | some r => [r] | none => [])
        | .branch     => [utf8 "branch", utf8 "-vv"]
        | .showStat   => [utf8 "show", utf8 "--stat"] ++ (match rev? with | some r => [r] | none => [utf8 "HEAD"])
      let tail : List Bytes := match sub? with | some p => [utf8 "--", p] | none => []
      .ok (base ++ cmdArgs ++ tail, none)
  formatOutput := fun rc outBs =>
    if rc == 0 then
      if outBs.isEmpty then ToolOutcome.okStr "(clean / no output)"
      else ToolOutcome.ok (outBs.take 1048576)
    else
      ToolOutcome.err (utf8 ("GIT_FAILED exit=" ++ toString rc.toNat ++ "\n") ++ outBs.take 262144)

/- ## 3. Complete 4-Instruction Resident `lojita-kerneld` Referee Tools (with Auto-Deps!) -/

/-- Arguments for pinging the resident `lojita-kerneld` compiler daemon. -/
structure AgyKerneldPingArgs where
  /-- Optional `AF_UNIX` socket path (empty uses `LOJITA_KERNEL_SOCK`). -/
  sock : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyKerneldPingRun (ctx : NodeRuntimeCtx) (args : AgyKerneldPingArgs) :=
  let sRaw := utf8 args.sock
  let effSock := if sRaw.isEmpty then ctx.kernelSock else sRaw
  let pingSrc := utf8 "namespace Gen.AgyPing\ndef ok : Nat := 1\nend Gen.AgyPing\n"
  (oracleCheckMod effSock [] (.inline pingSrc)).map fun
    | .ok mSeal => ToolOutcome.ok (utf8 "OK mod=" ++ mSeal.modName ++ utf8 " snap=" ++ mSeal.snapHash)
    | .error e  => ToolOutcome.err (utf8 "PING_FAILED: " ++ e)

/-- Ping the resident `lojita-kerneld` compiler daemon over `AF_UNIX` and verify it responds with a `ModSeal`. -/
def agyKerneldPingTool :=
  NativeToolDef.mk "agy_kerneld_ping" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyKerneldPingRun

/-- Arguments for verifying any workspace Lean 4 module via `lojita-kerneld` with automatic local `import` resolution. -/
structure AgyVerifyModArgs where
  /-- Path to the target `.lean` file (relative to `cwd`/`LOJITA_WORKSPACE` or absolute). -/
  file          : String
  /-- Automatically resolve transitive local workspace `import` dependencies in topological order (default `true`). -/
  autoDeps      : Bool := true
  /-- Optional additional dependency `.lean` files in topological order (merged after auto-discovered deps). -/
  deps          : List String := []
  /-- Optional specification `.lean` file path when checking a typed `MathSystem.Prove` witness. -/
  specFile      : String := ""
  /-- Optional `MathSystem` module name (defaults to `LojitaSys.MathSystem.ConstructiveSys` when `specGoalConst` is set). -/
  mathSysMod    : String := "LojitaSys.MathSystem.ConstructiveSys"
  /-- Optional `MathSystem` declaration name (defaults to `LojitaSys.MathSystem.ConstructiveSys.constructiveSys0`). -/
  mathSysDecl   : String := "LojitaSys.MathSystem.ConstructiveSys.constructiveSys0"
  /-- Optional fully qualified `MathSystem.Stmt` goal constant to verify via typed `Prove` gate. -/
  specGoalConst : String := ""
  /-- Optional fully qualified witness constant paired with `specGoalConst`. -/
  witnessConst  : String := ""
  /-- Optional base directory for relative paths (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd           : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyVerifyModRun (ctx : NodeRuntimeCtx) (args : AgyVerifyModArgs) :=
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let fRaw := utf8 args.file
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file is required")
    else
      let fAbs := resolveAbs wd fRaw
      let explicitDeps := args.deps.map (fun d => resolveAbs wd (utf8 d))
      let specGoal := utf8 args.specGoalConst
      let witConst := utf8 args.witnessConst
      .inr <|
        (resolveAutoDepsForFileMachine ctx.workspaceDir fAbs explicitDeps args.autoDeps).bind fun allDeps =>
          eitherMachine <|
            if specGoal.isEmpty || witConst.isEmpty then
              .inl <|
                (verifyModuleMachine ctx.kernelSock allDeps fAbs).map fun
                  | .ok ms   => ToolOutcome.ok (utf8 "OK mod=" ++ ms.modName ++ utf8 " snap=" ++ ms.snapHash)
                  | .error e => ToolOutcome.err (utf8 "REJECTED: " ++ e)
            else
              let specAbs := if args.specFile.isEmpty then [] else resolveAbs wd (utf8 args.specFile)
              let gate : TypedWorldGateSpec := {
                mathSysMod        := utf8 args.mathSysMod
                mathSysDecl       := utf8 args.mathSysDecl
                worldPreludeFiles := []
                specFile          := specAbs
                specGoalConst     := specGoal
                candFile          := fAbs
                candWitnessConst  := witConst
                extraDepFiles     := allDeps
                mode              := .prove
              }
              .inr <|
                (verifyTypedWorldGate ctx.kernelSock ctx.workspaceDir gate).map fun
                  | .ok ms   => ToolOutcome.ok (utf8 "OK_PROVE mod=" ++ ms.modName ++ utf8 " snap=" ++ ms.snapHash)
                  | .error e => ToolOutcome.err (utf8 "VERIFY_PROVE_REJECTED: " ++ e)

/-- Verify a Lean 4 module via resident `lojita-kerneld` (`checkModule`) with automatic transitive local `import` dependency resolution.
    Optionally checks a typed `(<mathSys>).Prove (<specGoalConst>) := <witnessConst>` gate with zero raw string splicing. -/
def agyVerifyModTool :=
  NativeToolDef.mk "agy_verify_mod" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyVerifyModRun

/-- Arguments for verifying a formal refutation theorem (`→ False`) via `lojita-kerneld` with automatic local `import` resolution. -/
structure AgyVerifyRefuteArgs where
  /-- Path to the refutation `.lean` file (relative to `cwd`/`LOJITA_WORKSPACE` or absolute). -/
  file          : String
  /-- Fully qualified refutation witness constant proving `(<mathSys>).Refute (<specGoalConst>)` or `... → False`. -/
  witnessConst  : String
  /-- Automatically resolve transitive local workspace `import` dependencies in topological order (default `true`). -/
  autoDeps      : Bool := true
  /-- Optional extra dependency `.lean` files in topological order. -/
  deps          : List String := []
  /-- Optional specification `.lean` file defining `specGoalConst`. -/
  specFile      : String := ""
  /-- Optional `MathSystem` module name (defaults to `LojitaSys.MathSystem.ConstructiveSys`). -/
  mathSysMod    : String := "LojitaSys.MathSystem.ConstructiveSys"
  /-- Optional `MathSystem` declaration name (defaults to `LojitaSys.MathSystem.ConstructiveSys.constructiveSys0`). -/
  mathSysDecl   : String := "LojitaSys.MathSystem.ConstructiveSys.constructiveSys0"
  /-- Optional `MathSystem.Stmt` goal constant checked via typed `Refute` gate (if omitted, verifies `witnessConst` directly as a `→ False` theorem). -/
  specGoalConst : String := ""
  /-- Optional base directory for relative paths (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd           : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyVerifyRefuteRun (ctx : NodeRuntimeCtx) (args : AgyVerifyRefuteArgs) :=
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let fRaw := utf8 args.file
  let wit := utf8 args.witnessConst
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fRaw.isEmpty || wit.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file and witnessConst are required")
    else
      let fAbs := resolveAbs wd fRaw
      let explicitDeps := args.deps.map (fun d => resolveAbs wd (utf8 d))
      let specAbs := if args.specFile.isEmpty then [] else resolveAbs wd (utf8 args.specFile)
      .inr <|
        (resolveAutoDepsForFileMachine ctx.workspaceDir fAbs explicitDeps args.autoDeps).bind fun allDeps =>
          let gate : TypedWorldGateSpec := {
            mathSysMod        := utf8 args.mathSysMod
            mathSysDecl       := utf8 args.mathSysDecl
            worldPreludeFiles := []
            specFile          := specAbs
            specGoalConst     := utf8 args.specGoalConst
            candFile          := fAbs
            candWitnessConst  := wit
            extraDepFiles     := allDeps
            mode              := .refute
          }
          (verifyTypedWorldGate ctx.kernelSock ctx.workspaceDir gate).map fun
            | .ok ms   => ToolOutcome.ok (utf8 "OK_REFUTE mod=" ++ ms.modName ++ utf8 " snap=" ++ ms.snapHash)
            | .error e => ToolOutcome.err (utf8 "REFUTE_REJECTED: " ++ e)

/-- Verify a formal refutation theorem (`Points goal → False`) via resident `lojita-kerneld` with automatic local `import` resolution and typed `MathSystem.Refute` checking. -/
def agyVerifyRefuteTool :=
  NativeToolDef.mk "agy_verify_refute" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyVerifyRefuteRun

/-- Arguments for pure closed-world in-memory evaluation via `lojita-kerneld evalFast`. -/
structure AgyEvalClosedArgs where
  /-- Path to the `.lean` file containing `declName` (relative to `cwd`/`LOJITA_WORKSPACE` or absolute). -/
  file     : String
  /-- Fully qualified closed declaration name to evaluate in pure memory (zero host syscalls). -/
  declName : String
  /-- Automatically resolve transitive local workspace `import` dependencies in topological order (default `true`). -/
  autoDeps : Bool := true
  /-- Optional extra dependency `.lean` files in topological order. -/
  deps     : List String := []
  /-- Optional base directory for relative paths (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd      : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyEvalClosedRun (ctx : NodeRuntimeCtx) (args : AgyEvalClosedArgs) :=
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let fRaw := utf8 args.file
  let decl := utf8 args.declName
  PosixMachine.doneOr (A := ToolOutcome) <|
    if fRaw.isEmpty || decl.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: file and declName are required")
    else
      let fAbs := resolveAbs wd fRaw
      let explicitDeps := args.deps.map (fun d => resolveAbs wd (utf8 d))
      .inr <|
        (resolveAutoDepsForFileMachine ctx.workspaceDir fAbs explicitDeps args.autoDeps).bind fun allDeps =>
          (evalFastMachine ctx.kernelSock allDeps fAbs decl).map fun
            | .ok fe   => ToolOutcome.ok (utf8 "OK_EVAL engine=" ++ fe.engine ++ utf8 " value=" ++ fe.value)
            | .error e => ToolOutcome.err (utf8 "EVAL_REJECTED: " ++ e)

/-- Evaluate a closed pure Lean 4 declaration in memory via resident `lojita-kerneld evalFast` (64 MiB stack + heartbeat guard, 0 host syscalls, automatic local `import` resolution).
    Replaces banned `#eval` for testing pure computations, SHA-256 vectors, `LojitaCtx.Posix.runPrefix`, and `Ownership.ModelFunctor` traces. -/
def agyEvalClosedTool :=
  NativeToolDef.mk "agy_eval_closed" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyEvalClosedRun

/-- Arguments for live `ExeSeal` verification against resident `lojita-kerneld`. -/
structure AgyVerifySealArgs where
  /-- 64-hex SHA-256 `ExeSeal.binBlobHash`. -/
  binBlobHash : String
  /-- Fully qualified entry QName paired with `binBlobHash`. -/
  entry       : String
  /-- Optional `AF_UNIX` socket path (empty uses `LOJITA_KERNEL_SOCK`). -/
  sock        : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyVerifySealRun (ctx : NodeRuntimeCtx) (args : AgyVerifySealArgs) :=
  let bh := utf8 args.binBlobHash
  let ent := utf8 args.entry
  let effSock := if args.sock.isEmpty then ctx.kernelSock else utf8 args.sock
  PosixMachine.doneOr (A := ToolOutcome) <|
    if bh.isEmpty || ent.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: binBlobHash and entry are required")
    else
      .inr <|
        (verifySealMachine effSock bh ent).map fun
          | .ok true  => ToolOutcome.okStr "VALID=true"
          | .ok false => ToolOutcome.errStr "VALID=false"
          | .error e  => ToolOutcome.err (utf8 "VERIFY_SEAL_FAILED: " ++ e)

/-- Verify an `ExeSeal` (`binBlobHash` + `entry`) directly against resident `lojita-kerneld`. -/
def agyVerifySealTool :=
  NativeToolDef.mk "agy_verify_seal" .metaReferee
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyVerifySealRun

/- ## 4. Host Build, Assembler, Ownership Escape Hatch, Sealed ELF & `.prog` Tools -/

/-- Arguments for compiling and atomically sealing a static Linux ELF via `lojita-kerneld`. -/
structure AgyBuildExeArgs where
  /-- Path to the main `.lean` module (relative to `cwd`/`LOJITA_WORKSPACE` or absolute). -/
  mainFile : String
  /-- Fully qualified `PosixMachine CoreCaps S UInt32` entry QName (optional: auto-inferred as `<namespace>.app`). -/
  entry    : String := ""
  /-- Output static ELF path (e.g. `.lojita/my-tool`). Atomically replaced via temp file + `rename`. -/
  outBin   : String
  /-- Automatically resolve transitive local workspace `import` dependencies in topological order (default `true`). -/
  autoDeps : Bool := true
  /-- Optional extra dependency `.lean` files in topological order. -/
  deps     : List String := []
  /-- Optional base directory for relative paths (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd      : String := ""
  deriving Repr, DecidableEq, Inhabited

private def agyBuildExeRun (ctx : NodeRuntimeCtx) (args : AgyBuildExeArgs) :=
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let mRaw := utf8 args.mainFile
  let oRaw := utf8 args.outBin
  let entRaw := utf8 args.entry
  PosixMachine.doneOr (A := ToolOutcome) <|
    if mRaw.isEmpty || oRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: mainFile and outBin are required")
    else
      let mAbs := resolveAbs wd mRaw
      let oAbs := resolveAbs wd oRaw
      let explicitDeps := args.deps.map (fun d => resolveAbs wd (utf8 d))
      .inr <|
        (PosixMachine.doneOr (A := Except Bytes Bytes) <|
          if !entRaw.isEmpty then .inl (.ok entRaw)
          else
            .inr <|
              (readFileBytesMachine mAbs).map fun
                | .ok raw =>
                  let inf := inferEntryFromSrc raw
                  if inf.isEmpty then .error (utf8 "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>`")
                  else .ok inf
                | .error _ => .error (utf8 "READ_MAIN_FILE_FAILED: " ++ mAbs)
        ).bind fun eRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match eRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok effEntry =>
              .inr <|
                (resolveAutoDepsForFileMachine ctx.workspaceDir mAbs explicitDeps args.autoDeps).bind fun allDeps =>
                  (buildExeAtomicHostMachine ctx.kernelSock ctx.casDir allDeps mAbs effEntry oAbs).map fun
                    | .ok es =>
                      ToolOutcome.ok (
                        utf8 "OK_EXE entry=" ++ es.entry ++
                        utf8 " binBlob=" ++ es.binBlobHash ++
                        utf8 " out=" ++ oAbs)
                    | .error e => ToolOutcome.err (utf8 "BUILD_EXE_FAILED: " ++ e)

/-- Compile and seal a static Linux ELF executable via resident `lojita-kerneld` (`buildExe` + `verifyExeSeal` + atomic `rename`), with automatic local `import` resolution and `<namespace>.app` entry inference. -/
def agyBuildExeTool :=
  NativeToolDef.mk "agy_build_exe" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := false
      requiresParentAuth := false }
    agyBuildExeRun

/-- Supported subcommands of `.lojita/lojita-assembler`. -/
inductive AgyAssembleAction where
  | assemble
  | checkCache
  | materialize
  | inspectClosure
  deriving Repr, DecidableEq, Inhabited

/-- Arguments for driving `.lojita/lojita-assembler` (NixOS-style `SystemProfile` reflection, `TreeCAS` closure caching, and inspection). -/
structure AgyAssembleArgs where
  /-- Subcommand: `assemble` (default), `checkCache`, `materialize`, or `inspectClosure`. -/
  action         : AgyAssembleAction := .assemble
  /-- Path to `SystemProfile` `.lean` file (required for `assemble` and `checkCache`, e.g. `LojitaSys/Catalog/Profiles/SelfBootstrapProfile.lean`). -/
  profileFile    : String := ""
  /-- Fully qualified `SystemProfile` declaration name (required for `assemble` and `checkCache`). -/
  profileDecl    : String := ""
  /-- 64-hex `TreeHash` of an existing `SystemClosure` (required for `materialize` and `inspectClosure`). -/
  treeHash       : String := ""
  /-- Materialize assembled closure into `.lojita/active-closures/<hash>/` (default `true`). -/
  materialize    : Bool := true
  /-- Optional destination directory for `materialize` (`--dest`). -/
  destDir        : String := ""
  /-- Optional comma-separated ceiling scopes (`--ceiling-scopes`). -/
  ceilingScopes  : String := ""
  /-- Optional extra dynamic source directories (`--extra-src-dir`). -/
  extraSrcDirs   : List String := []
  /-- Optional extra dynamic `.lean` files (`--extra-lean-file`). -/
  extraLeanFiles : List String := []
  /-- Execution timeout in milliseconds (default 180000, maximum 600000). -/
  timeoutMs      : Nat := 180000
  deriving Repr, DecidableEq, Inhabited

private def agyAssembleRun (ctx : NodeRuntimeCtx) (args : AgyAssembleArgs) :=
  let asmBin :=
    if ctx.assemblerBinPath.isEmpty then
      joinPath ctx.workspaceDir (utf8 ".lojita/lojita-assembler")
    else ctx.assemblerBinPath
  let baseFlags : List Bytes :=
    (if args.ceilingScopes.isEmpty then [] else [utf8 "--ceiling-scopes", utf8 args.ceilingScopes]) ++
    (args.extraSrcDirs.foldl (fun acc d => acc ++ [utf8 "--extra-src-dir", utf8 d]) []) ++
    (args.extraLeanFiles.foldl (fun acc f => acc ++ [utf8 "--extra-lean-file", utf8 f]) []) ++
    [utf8 "--workspace", ctx.workspaceDir, utf8 "--sock", ctx.kernelSock, utf8 "--cas", ctx.casDir]
  let argvRes : Except Bytes (List Bytes) :=
    match args.action with
    | .assemble =>
      if args.profileFile.isEmpty || args.profileDecl.isEmpty then
        .error (utf8 "MISSING_ARG: profileFile and profileDecl are required for assemble")
      else
        .ok ([utf8 "assemble", utf8 args.profileFile, utf8 args.profileDecl,
              utf8 (if args.materialize then "--materialize" else "--no-materialize")] ++ baseFlags)
    | .checkCache =>
      if args.profileFile.isEmpty || args.profileDecl.isEmpty then
        .error (utf8 "MISSING_ARG: profileFile and profileDecl are required for checkCache")
      else
        .ok ([utf8 "check-cache", utf8 args.profileFile, utf8 args.profileDecl] ++ baseFlags)
    | .materialize =>
      if args.treeHash.isEmpty then
        .error (utf8 "MISSING_ARG: treeHash is required for materialize")
      else
        let destFlags := if args.destDir.isEmpty then [] else [utf8 "--dest", utf8 args.destDir]
        .ok ([utf8 "materialize", utf8 args.treeHash] ++ destFlags ++ baseFlags)
    | .inspectClosure =>
      if args.treeHash.isEmpty then
        .error (utf8 "MISSING_ARG: treeHash is required for inspectClosure")
      else
        .ok ([utf8 "inspect-closure", utf8 args.treeHash] ++ baseFlags)
  PosixMachine.doneOr (A := ToolOutcome) <|
    match argvRes with
    | .error e => .inl (ToolOutcome.err e)
    | .ok argv =>
      let effTimeout := if args.timeoutMs == 0 then 180000 else args.timeoutMs
      .inr <|
        (runChildBoundedMachine ctx asmBin argv ctx.workspaceDir effTimeout).map formatBoundedChildOutcome

/-- Invoke `.lojita/lojita-assembler` directly via `execve` (zero shell) to reflect a pure Lean 4 `SystemProfile`, build/cache an immutable `TreeCAS` `SystemClosure`, materialize role binaries & prompts, or inspect an existing closure. -/
def agyAssembleTool :=
  NativeToolDef.mk "agy_assemble" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    agyAssembleRun

/-- Arguments for compiling and running any Lean 4 `Ownership` / `PosixMachine CoreCaps` program (universal POSIX IO escape hatch). -/
structure AgyOwnershipRunArgs where
  /-- Inline Lean 4 module source (mutually exclusive with `mainFile`). -/
  code      : String := ""
  /-- Path to an existing `.lean` file (mutually exclusive with `code`). -/
  mainFile  : String := ""
  /-- Entry `PosixMachine` QName (optional: auto-inferred as `<namespace>.app`). -/
  entry     : String := ""
  /-- Automatically resolve transitive local workspace `import` dependencies in topological order (default `true`). -/
  autoDeps  : Bool := true
  /-- Optional extra dependency `.lean` files in topological order. -/
  deps      : List String := []
  /-- Command-line arguments passed directly to the compiled static ELF via `execve`. -/
  args      : List String := []
  /-- Optional working directory for execution (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd       : String := ""
  /-- Optional path under `.lojita/` to persist the sealed ELF for fast `agy_exe_run` reuse. -/
  keepBin   : String := ""
  /-- Execution timeout in milliseconds (default 120000, maximum 600000). -/
  timeoutMs : Nat := 120000
  deriving Repr, DecidableEq, Inhabited

private def buildAndRunOwnershipHostMachine (ctx : NodeRuntimeCtx)
    (depAbs : List Bytes) (mainPath entry keepBin workDir : Bytes)
    (argv : List Bytes) (timeoutMs : Nat) (cleanupSrc : Bool) :=
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let stamp := natBs stampNs
    let tmpBin := joinPath ctx.workspaceDir (utf8 ".lojita/.tmp_own_" ++ stamp ++ utf8 ".bin")
    let targetBin := if keepBin.isEmpty then tmpBin else resolveAbs ctx.workspaceDir keepBin
    (buildExeAtomicHostMachine ctx.kernelSock ctx.casDir depAbs mainPath entry targetBin).bind fun bRes =>
      eitherMachine <|
        match bRes with
        | .error e =>
          .inl <|
            PosixMachine.ofFree (A := ToolOutcome) do
              if cleanupSrc then
                let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
              return ToolOutcome.err (utf8 "OWNERSHIP_BUILD_FAILED: " ++ e)
        | .ok es =>
          .inr <|
            (runChildBoundedMachine ctx targetBin argv workDir timeoutMs).bind fun rRes =>
              PosixMachine.ofFree (A := ToolOutcome) do
                if cleanupSrc then
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                if keepBin.isEmpty then
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none targetBin false))).toSys hFs
                let baseOut := formatBoundedChildOutcome rRes
                let sealHdr :=
                  utf8 "SEAL=" ++ es.binBlobHash ++
                  utf8 " ENTRY=" ++ es.entry ++
                  (if keepBin.isEmpty then [] else utf8 " BIN=" ++ targetBin) ++ [10]
                return { isError := baseOut.isError, text := sealHdr ++ baseOut.textBytes }

private def agyOwnershipRunExec (ctx : NodeRuntimeCtx) (args : AgyOwnershipRunArgs) :=
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let codeRaw := utf8 args.code
  let fileRaw := utf8 args.mainFile
  let entRaw := utf8 args.entry
  let keepBin := utf8 args.keepBin
  let cliArgv := args.args.map utf8
  let explicitDeps := args.deps.map (fun d => resolveAbs wd (utf8 d))
  PosixMachine.doneOr (A := ToolOutcome) <|
    if codeRaw.isEmpty && fileRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: provide either `code` or `mainFile`")
    else if !codeRaw.isEmpty then
      let effEntry := if entRaw.isEmpty then inferEntryFromSrc codeRaw else entRaw
      if effEntry.isEmpty then
        .inl (ToolOutcome.errStr "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>` with `def app`")
      else
        .inr <|
          eitherMachine <| .inl <|
            (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
              let tmpSrc := joinPath ctx.workspaceDir (utf8 ".lojita/.tmp_own_" ++ natBs stampNs ++ utf8 ".lean")
              (writeFileBytesMachine tmpSrc codeRaw 0o644).bind fun wRes =>
                PosixMachine.doneOr (A := ToolOutcome) <|
                  match wRes with
                  | .error _ => .inl (ToolOutcome.errStr "WRITE_TMP_LEAN_FAILED")
                  | .ok () =>
                    .inr <|
                      (resolveAutoDepsForFileMachine ctx.workspaceDir tmpSrc explicitDeps args.autoDeps).bind fun allDeps =>
                        buildAndRunOwnershipHostMachine ctx allDeps tmpSrc effEntry keepBin wd cliArgv args.timeoutMs true
    else
      let mainAbs := resolveAbs wd fileRaw
      .inr <|
        eitherMachine <| .inr <|
          (PosixMachine.doneOr (A := Except Bytes Bytes) <|
            if !entRaw.isEmpty then .inl (.ok entRaw)
            else
              .inr <|
                (readFileBytesMachine mainAbs).map fun
                  | .ok raw =>
                    let inf := inferEntryFromSrc raw
                    if inf.isEmpty then .error (utf8 "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>`")
                    else .ok inf
                  | .error _ => .error (utf8 "READ_MAIN_FILE_FAILED: " ++ mainAbs)
          ).bind fun eRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match eRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok effEntry =>
                .inr <|
                  (resolveAutoDepsForFileMachine ctx.workspaceDir mainAbs explicitDeps args.autoDeps).bind fun allDeps =>
                    buildAndRunOwnershipHostMachine ctx allDeps mainAbs effEntry keepBin wd cliArgv args.timeoutMs false

/-- Universal `Ownership` / `PosixMachine CoreCaps` compile-and-run tool (zero bash/shell).
    Automatically resolves transitive local workspace `import`s, seals via resident `lojita-kerneld buildExe` + `verifyExeSeal`, and executes directly via `execve` with process-group timeout preemption and cleanup. -/
def agyOwnershipRunTool :=
  NativeToolDef.mk "agy_ownership_run" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    agyOwnershipRunExec

/-- Arguments for executing an already-compiled static ELF under `.lojita/` or `cas:<64-hex-sha256>`. -/
structure AgyExeRunArgs where
  /-- Path under `.lojita/` (e.g. `.lojita/lojita-assembler`, `.lojita/active-closures/<hash>/bin/lojita-sys-orch`) or `cas:<64-hex-sha256>`. -/
  binPath     : String
  /-- Command-line arguments passed directly via `execve`. -/
  args        : List String := []
  /-- Optional working directory (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd         : String := ""
  /-- Optional 64-hex `ExeSeal.binBlobHash` verified live against `lojita-kerneld` before execution. -/
  verifyBlob  : String := ""
  /-- Optional entry QName paired with `verifyBlob`. -/
  verifyEntry : String := ""
  /-- Execution timeout in milliseconds (default 120000, maximum 600000). -/
  timeoutMs   : Nat := 120000
  deriving Repr, DecidableEq, Inhabited

private def agyExeRunExec (ctx : NodeRuntimeCtx) (args : AgyExeRunArgs) :=
  let binRaw := utf8 args.binPath
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  let cliArgv := args.args.map utf8
  let vBlob := utf8 args.verifyBlob
  let vEntry := utf8 args.verifyEntry
  let lojitaDir := joinPath ctx.workspaceDir (utf8 ".lojita")
  PosixMachine.doneOr (A := ToolOutcome) <|
    if binRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: binPath is required")
    else
      .inr <|
        (PosixMachine.doneOr (A := Except Bytes Unit) <|
          if vBlob.isEmpty || vEntry.isEmpty then .inl (.ok ())
          else
            .inr <|
              (verifySealMachine ctx.kernelSock vBlob vEntry).map fun
                | .ok true  => .ok ()
                | .ok false => .error (utf8 "EXE_SEAL_INVALID")
                | .error e  => .error (utf8 "EXE_SEAL_CHECK_FAILED: " ++ e)
        ).bind fun sealRes =>
          PosixMachine.doneOr (A := ToolOutcome) <|
            match sealRes with
            | .error e => .inl (ToolOutcome.err e)
            | .ok () =>
              if hasPrefixBytes (utf8 "cas:") binRaw then
                let hash := binRaw.drop 4
                let blobPath := joinPath (joinPath ctx.casDir (utf8 "blob")) hash
                .inr <|
                  eitherMachine <| .inl <|
                    (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
                      let tmpExe := joinPath lojitaDir (utf8 ".tmp_cas_run_" ++ natBs stampNs)
                      (copyFileStreamMachine blobPath tmpExe 0o755).bind fun cRes =>
                        PosixMachine.doneOr (A := ToolOutcome) <|
                          match cRes with
                          | .error _ => .inl (ToolOutcome.err (utf8 "CAS_BLOB_STAGE_FAILED: " ++ hash))
                          | .ok () =>
                            .inr <|
                              (runChildBoundedMachine ctx tmpExe cliArgv wd args.timeoutMs).bind fun rRes =>
                                PosixMachine.ofFree (A := ToolOutcome) do
                                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpExe false))).toSys hFs
                                  return formatBoundedChildOutcome rRes
              else
                let binAbs := resolveAbs ctx.workspaceDir binRaw
                if hasDotDotSeg binAbs || !isUnderDir lojitaDir binAbs then
                  .inl (ToolOutcome.err (utf8 "EXE_RUN_DENIED: binPath must be under .lojita/ or cas:<sha256>: " ++ binRaw))
                else
                  .inr <|
                    eitherMachine <| .inr <|
                      (runChildBoundedMachine ctx binAbs cliArgv wd args.timeoutMs).map formatBoundedChildOutcome

/-- Directly `execve` any sealed static ELF under `.lojita/` (including `.lojita/active-closures/*`) or `cas:<64-hex-sha256>` with optional live `verifyExeSeal` and timeout preemption (~5 ms cold start, zero shell). -/
def agyExeRunTool :=
  NativeToolDef.mk "agy_exe_run" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    agyExeRunExec

/-- Arguments for running a declarative `.prog` script file via `.lojita/lojita-prog-runner`. -/
structure AgyProgRunArgs where
  /-- Path to the `.prog` script (relative to `cwd`/`LOJITA_WORKSPACE` or absolute). -/
  scriptPath : String
  /-- Optional working directory (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd        : String := ""
  /-- Execution timeout in milliseconds (default 300000, maximum 600000). -/
  timeoutMs  : Nat := 300000
  deriving Repr, DecidableEq, Inhabited

private def agyProgRunExec (ctx : NodeRuntimeCtx) (args : AgyProgRunArgs) :=
  let sp := utf8 args.scriptPath
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  PosixMachine.doneOr (A := ToolOutcome) <|
    if sp.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: scriptPath is required")
    else
      let runner := joinPath ctx.workspaceDir (utf8 ".lojita/lojita-prog-runner")
      let effTimeout := if args.timeoutMs == 0 then 300000 else args.timeoutMs
      .inr <| (runChildBoundedMachine ctx runner [sp] wd effTimeout).map formatBoundedChildOutcome

/-- Execute a declarative `.prog` build/test/verification pipeline via `.lojita/lojita-prog-runner` (zero bash/shell). -/
def agyProgRunTool :=
  NativeToolDef.mk "agy_prog_run" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    agyProgRunExec

/-- Arguments for executing an inline declarative `.prog` script via `.lojita/lojita-prog-runner`. -/
structure AgyProgExecArgs where
  /-- Full `.prog` script body (supports `set`, `echo`, `mkdir`, `rm-tree`, `copy`, `copy-exec`, `write-file`, `assert-exists`, `assert-dir-empty`, `assert-no-proc`, `ping`, `verify`, `verify-refute`, `build-exe`, `verify-seal`, `run-exe`). -/
  script    : String
  /-- Optional working directory (empty defaults to `LOJITA_WORKSPACE`). -/
  cwd       : String := ""
  /-- Execution timeout in milliseconds (default 300000, maximum 600000). -/
  timeoutMs : Nat := 300000
  deriving Repr, DecidableEq, Inhabited

private def agyProgExecRun (ctx : NodeRuntimeCtx) (args : AgyProgExecArgs) :=
  let body := utf8 args.script
  let wd := if args.cwd.isEmpty then ctx.workspaceDir else resolveAbs ctx.workspaceDir (utf8 args.cwd)
  PosixMachine.doneOr (A := ToolOutcome) <|
    if body.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: script is required")
    else
      let runner := joinPath ctx.workspaceDir (utf8 ".lojita/lojita-prog-runner")
      let effTimeout := if args.timeoutMs == 0 then 300000 else args.timeoutMs
      .inr <|
        (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
          let tmpPath := joinPath ctx.workspaceDir (utf8 ".lojita/.tmp_agy_prog_" ++ natBs stampNs ++ utf8 ".prog")
          (writeFileBytesMachine tmpPath body 0o644).bind fun wRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match wRes with
              | .error _ => .inl (ToolOutcome.err (utf8 "WRITE_TMP_PROG_FAILED: " ++ tmpPath))
              | .ok () =>
                .inr <|
                  (runChildBoundedMachine ctx runner [tmpPath] wd effTimeout).bind fun cRes =>
                    PosixMachine.ofFree (A := ToolOutcome) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpPath false))).toSys hFs
                      return formatBoundedChildOutcome cRes

/-- Execute inline `.prog` script statements via `.lojita/lojita-prog-runner` (zero bash/shell, cleans up temp file automatically). -/
def agyProgExecTool :=
  NativeToolDef.mk "agy_prog_exec" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    agyProgExecRun

end LojitaSys.Catalog.AgyHostTools
