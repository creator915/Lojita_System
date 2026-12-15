import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Catalog.WorldRunnerTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Closure.Spec LojitaSys.Component.Spec
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBs (n : Nat) : Bytes :=
  natToBytes n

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

private def modNameToRelLean (modName : Bytes) : Bytes :=
  modName.map (fun b => if b == 46 then 47 else b) ++ utf8 ".lean"

private def resolveModPathFree (nodeDir workspace modName : Bytes) : FreeSys CoreCaps (Option Bytes) := do
  let rel := modNameToRelLean modName
  let candSrc := joinPath (joinPath nodeDir (utf8 "src")) rel
  let r1 : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none candSrc 4 false)).toSys hFs
  match r1 with
  | .ok () => return some candSrc
  | _ =>
    let candNode := joinPath nodeDir rel
    let r2 : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none candNode 4 false)).toSys hFs
    match r2 with
    | .ok () => return some candNode
    | _ =>
      let candWs := joinPath workspace rel
      let r3 : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none candWs 4 false)).toSys hFs
      match r3 with
      | .ok () => return some candWs
      | _      => return none

private def resolveModPathListFree (nodeDir workspace : Bytes) : List Bytes → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | m :: ms => do
    let head? ← resolveModPathFree nodeDir workspace m
    let tail ← resolveModPathListFree nodeDir workspace ms
    return match head? with | some p => p :: tail | none => tail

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

/-- Recursively discover local node `src/` and workspace `.lean` dependencies in topological order. -/
private def resolveAutoDepsFromImportsMachine (nodeDir workspace : Bytes) (rootImports : List Bytes) :=
  let nonAmb := rootImports.filter (fun m => !isAmbientRoot m)
  (PosixMachine.ofFree (resolveModPathListFree nodeDir workspace nonAmb)).bind fun initPaths =>
    let initStack : List (Bytes × Bool) := initPaths.map (fun p => (p, false))
    let State := List (Bytes × Bool) × List Bytes × List Bytes × List Bytes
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
              (readFileBytesMachine path).bind fun rRes =>
                PosixMachine.doneOr (A := State ⊕ List Bytes) <|
                  match rRes with
                  | .error _ =>
                    .inl (.inl (rest, inProg, path :: visited, acc))
                  | .ok raw =>
                    let imps := (parseLeadingImports raw).filter (fun m => !isAmbientRoot m)
                    .inr <|
                      (PosixMachine.ofFree (resolveModPathListFree nodeDir workspace imps)).map fun childPaths =>
                        let childTasks := childPaths.map (fun cp => (cp, false))
                        .inl (childTasks ++ (path, true) :: rest, path :: inProg, visited, acc)

private def resolveAutoDepsForFileMachine (nodeDir workspace mainPath : Bytes)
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
                (resolveAutoDepsFromImportsMachine nodeDir workspace rootImps).map fun autoList =>
                  dedupBytes ((autoList ++ extraDeps).filter (fun p => p != mainPath))

private def ensureParentsUnderFree (root relPath : Bytes) : FreeSys CoreCaps Unit := do
  let segs := (splitByte 47 relPath).filter (fun s => !s.isEmpty)
  let rec go (cur : Bytes) : List Bytes → FreeSys CoreCaps Unit
    | [] => pure ()
    | [_] => pure ()
    | s :: rest => do
      let next := joinPath cur s
      let _ ← mkdirIfMissingFree next
      go next rest
  go root segs

private def formatExeSealKv (es : ExeSeal) : Bytes :=
  utf8 "binBlobHash=" ++ es.binBlobHash ++ [10] ++
  utf8 "entry=" ++ es.entry ++ [10]

private def pollChildUntilExitOrDeadlineMachine (cfd : Fd) (deadlineMs? : Option Nat) :=
  loopMach () fun () =>
    (PosixMachine.ofFree clockNsFree).bind fun nowNs =>
      let nowMs := nowNs / 1000000
      match deadlineMs? with
      | some dl =>
        if nowMs >= dl then
          let pollZero : SysOp :=
            (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some 0) false)).toSys
          PosixMachine.ofFree (A := Unit ⊕ Bool) do
            match (← FreeSys.call pollZero hIo : Ret (List Nat)) with
            | .ok (m :: _) => return .inr (m != 0)
            | _            => return .inr false
        else
          let remMs := dl - nowMs
          let pollRem : SysOp :=
            (PolyOp.await (.poll [{ fd := cfd, events := 1 }] (some remMs) false)).toSys
          PosixMachine.ofFree (A := Unit ⊕ Bool) do
            match (← FreeSys.call pollRem hIo : Ret (List Nat)) with
            | .err .EINTR  => return .inl ()
            | .ok (m :: _) => return .inr (m != 0)
            | _            => return .inr false
      | none =>
        let pollInf : SysOp :=
          (PolyOp.await (.poll [{ fd := cfd, events := 1 }] none false)).toSys
        PosixMachine.ofFree (A := Unit ⊕ Bool) do
          match (← FreeSys.call pollInf hIo : Ret (List Nat)) with
          | .err .EINTR  => return .inl ()
          | .ok (m :: _) => return .inr (m != 0)
          | _            => return .inr false

private def runChildBoundedMachine (ctx : NodeRuntimeCtx) (program : Bytes)
    (argv : List Bytes) (workDir : Bytes) (timeoutMs : Nat) :=
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let stamp := natBs stampNs
    let tmpDir := joinPath ctx.nodeDir (utf8 ".node/tmp")
    let outPath := joinPath tmpDir (utf8 "wr_out_" ++ stamp)
    let errPath := joinPath tmpDir (utf8 "wr_err_" ++ stamp)
    (PosixMachine.ofFree (A := Except Bytes (Fd × Nat)) do
      let _ ← mkdirIfMissingFree (joinPath ctx.nodeDir (utf8 ".node"))
      let _ ← mkdirIfMissingFree tmpDir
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
          let deadlineMs? : Option Nat :=
            if timeoutMs == 0 then none else some (t0Ms + timeoutMs)
          .inr <|
            (pollChildUntilExitOrDeadlineMachine cfd deadlineMs?).bind fun finished =>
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

private def buildExeAtomicNodeMachine (sockPath casDir : Bytes) (depPaths : List Bytes)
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

/- ## 1. `lojita_world_run`: Compile & Execute Any `PosixMachine CoreCaps` via `WorldRunner` -/

/-- Arguments for compiling and executing any pure Lean 4 `Ownership` / `PosixMachine CoreCaps` program via `lojita-kerneld` + `WorldRunner`. -/
structure WorldRunArgs where
  /-- Inline pure Lean 4 module source defining a `PosixMachine CoreCaps S UInt32` entry (mutually exclusive with `mainFile`). -/
  code      : String := ""
  /-- Path to an existing `.lean` module (relative to `$LOJITA_NODE_DIR` or `$LOJITA_WORKSPACE`; mutually exclusive with `code`). -/
  mainFile  : String := ""
  /-- Fully qualified entry QName (optional: auto-inferred as `<namespace>.app`). -/
  entry     : String := ""
  /-- Automatically resolve transitive local `src/` and workspace `import`s in topological order (default `true`). -/
  autoDeps  : Bool := true
  /-- Optional extra dependency `.lean` paths in topological order. -/
  deps      : List String := []
  /-- Command-line arguments passed to the compiled `WorldRunner` ELF via `execve`. -/
  args      : List String := []
  /-- Optional working directory for execution (empty defaults to `$LOJITA_NODE_DIR`). -/
  cwd       : String := ""
  /-- Optional safe relative path under `$LOJITA_NODE_DIR/.node/` (e.g. `bin/diff_runner` or `testbed/executable`) to persist the sealed ELF and its `.seal` file for reuse via `lojita_exe_run`. -/
  keepRel   : String := ""
  /-- When `true`, compile, verify seal, and persist to `keepRel` (+ `.seal`) without executing immediately. -/
  buildOnly : Bool := false
  /-- Optional hard-kill safety deadline in milliseconds (`0` = no automatic blind hard-kill deadline; `> 0` = exact monotonic deadline with no 10-minute cap). -/
  timeoutMs : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def resolveExistingPathFree (nodeDir workspace raw : Bytes) : FreeSys CoreCaps Bytes := do
  let pNode := resolveAbs nodeDir raw
  let r1 : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none pNode 4 false)).toSys hFs
  match r1 with
  | .ok () => return pNode
  | _ =>
    let pWs := resolveAbs workspace raw
    let r2 : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none pWs 4 false)).toSys hFs
    match r2 with
    | .ok () => return pWs
    | _      => return pNode

private def resolveExistingListFree (nodeDir workspace : Bytes) : List Bytes → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | p :: ps => do
    let a ← resolveExistingPathFree nodeDir workspace p
    let rest ← resolveExistingListFree nodeDir workspace ps
    return a :: rest

private def buildAndRunWorldMachine (ctx : NodeRuntimeCtx)
    (depAbs : List Bytes) (mainPath entry keepRel workDir : Bytes)
    (argv : List Bytes) (buildOnly : Bool) (timeoutMs : Nat) (cleanupSrc : Bool) :=
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let stamp := natBs stampNs
    let nodeHidden := joinPath ctx.nodeDir (utf8 ".node")
    let tmpDir := joinPath nodeHidden (utf8 "tmp")
    let tmpBin := joinPath tmpDir (utf8 "wr_bin_" ++ stamp)
    let keepAbs := if keepRel.isEmpty then tmpBin else joinPath nodeHidden keepRel
    let sealAbs := keepAbs ++ utf8 ".seal"
    (PosixMachine.ofFree (A := Unit) do
      let _ ← mkdirIfMissingFree nodeHidden
      let _ ← mkdirIfMissingFree tmpDir
      if !keepRel.isEmpty then
        ensureParentsUnderFree nodeHidden keepRel
      pure ()
    ).bind fun () =>
      (buildExeAtomicNodeMachine ctx.kernelSock ctx.casDir depAbs mainPath entry keepAbs).bind fun bRes =>
        eitherMachine <|
          match bRes with
          | .error e =>
            .inl <|
              PosixMachine.ofFree (A := ToolOutcome) do
                if cleanupSrc then
                  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                return ToolOutcome.err (utf8 "WORLD_BUILD_FAILED: " ++ e)
          | .ok es =>
            .inr <|
              (PosixMachine.doneOr (A := Unit) <|
                if keepRel.isEmpty then .inl ()
                else .inr ((writeFileBytesMachine sealAbs (formatExeSealKv es) 0o644).map fun _ => ())
              ).bind fun () =>
                eitherMachine <|
                  if buildOnly then
                    .inl <|
                      PosixMachine.ofFree (A := ToolOutcome) do
                        if cleanupSrc then
                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                        let msg :=
                          utf8 "OK_SEALED entry=" ++ es.entry ++
                          utf8 " binBlob=" ++ es.binBlobHash ++
                          utf8 " out=" ++ keepAbs ++
                          (if keepRel.isEmpty then [] else utf8 " seal=" ++ sealAbs)
                        return ToolOutcome.ok msg
                  else
                    .inr <|
                      (runChildBoundedMachine ctx keepAbs argv workDir timeoutMs).bind fun rRes =>
                        PosixMachine.ofFree (A := ToolOutcome) do
                          if cleanupSrc then
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none mainPath false))).toSys hFs
                          if keepRel.isEmpty then
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none keepAbs false))).toSys hFs
                          let baseOut := formatBoundedChildOutcome rRes
                          let sealHdr :=
                            utf8 "SEAL=" ++ es.binBlobHash ++
                            utf8 " ENTRY=" ++ es.entry ++
                            (if keepRel.isEmpty then [] else utf8 " BIN=" ++ keepAbs) ++ [10]
                          return { isError := baseOut.isError, text := sealHdr ++ baseOut.textBytes }

private def worldRunExec (ctx : NodeRuntimeCtx) (args : WorldRunArgs) :=
  let wd := if args.cwd.isEmpty then ctx.nodeDir else resolveAbs ctx.nodeDir (utf8 args.cwd)
  let codeRaw := utf8 args.code
  let fileRaw := utf8 args.mainFile
  let entRaw := utf8 args.entry
  let keepRaw := utf8 args.keepRel
  let cliArgv := args.args.map utf8
  PosixMachine.doneOr (A := ToolOutcome) <|
    if codeRaw.isEmpty && fileRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: provide either `code` or `mainFile`")
    else if args.buildOnly && keepRaw.isEmpty then
      .inl (ToolOutcome.errStr "MISSING_ARG: `keepRel` is required when `buildOnly = true`")
    else if !keepRaw.isEmpty && (keepRaw.head? == some 47 || hasDotDotSeg keepRaw) then
      .inl (ToolOutcome.err (utf8 "INVALID_KEEP_REL: must be safe relative path under .node/: " ++ keepRaw))
    else
      .inr <|
        (PosixMachine.ofFree (resolveExistingListFree ctx.nodeDir ctx.workspaceDir (args.deps.map utf8))).bind fun explicitDeps =>
          eitherMachine <|
            if !codeRaw.isEmpty then
              let effEntry := if entRaw.isEmpty then inferEntryFromSrc codeRaw else entRaw
              .inl <|
                PosixMachine.doneOr (A := ToolOutcome) <|
                  if effEntry.isEmpty then
                    .inl (ToolOutcome.errStr "MISSING_ENTRY: specify `entry` or declare `namespace <Mod>` with `def app`")
                  else
                    .inr <|
                      (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
                        let tmpDir := joinPath ctx.nodeDir (utf8 ".node/tmp")
                        let tmpSrc := joinPath tmpDir (utf8 "wr_src_" ++ natBs stampNs ++ utf8 ".lean")
                        (PosixMachine.ofFree (do
                          let _ ← mkdirIfMissingFree (joinPath ctx.nodeDir (utf8 ".node"))
                          let _ ← mkdirIfMissingFree tmpDir
                          pure ())).bind fun () =>
                          (writeFileBytesMachine tmpSrc codeRaw 0o644).bind fun wRes =>
                            PosixMachine.doneOr (A := ToolOutcome) <|
                              match wRes with
                              | .error _ => .inl (ToolOutcome.errStr "WRITE_TMP_LEAN_FAILED")
                              | .ok () =>
                                .inr <|
                                  (resolveAutoDepsForFileMachine ctx.nodeDir ctx.workspaceDir tmpSrc explicitDeps args.autoDeps).bind fun allDeps =>
                                    buildAndRunWorldMachine ctx allDeps tmpSrc effEntry keepRaw wd cliArgv args.buildOnly args.timeoutMs true
            else
              .inr <|
                (PosixMachine.ofFree (resolveExistingPathFree ctx.nodeDir ctx.workspaceDir fileRaw)).bind fun mainAbs =>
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
                          (resolveAutoDepsForFileMachine ctx.nodeDir ctx.workspaceDir mainAbs explicitDeps args.autoDeps).bind fun allDeps =>
                            buildAndRunWorldMachine ctx allDeps mainAbs effEntry keepRaw wd cliArgv args.buildOnly args.timeoutMs false

/-- Compile and run any pure Lean 4 `Ownership` / `PosixMachine CoreCaps` program via resident `lojita-kerneld` + `WorldRunner` (zero shell).
    Auto-resolves transitive local `src/` and workspace `import`s, verifies `ExeSeal`, and executes directly via `execve` with process-group cleanup.
    Set `keepRel` (e.g. `bin/tool` or `testbed/executable`) to persist the sealed ELF + `.seal` under `$LOJITA_NODE_DIR/.node/` for fast `lojita_exe_run` reuse or deliverable staging. -/
def worldRunTool :=
  NativeToolDef.mk "lojita_world_run" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    worldRunExec

/- ## 2. `lojita_exe_run`: Direct `execve` of Any Sealed Static ELF -/

/-- Arguments for executing an already-sealed static ELF under `$LOJITA_NODE_DIR/.node/`, `$LOJITA_WORKSPACE/.lojita/`, or `cas:<64-hex-sha256>`. -/
structure ExeRunArgs where
  /-- Path under `$LOJITA_NODE_DIR/.node/` (e.g. `.node/bin/diff_runner`, `.node/testbed/executable`), under `$LOJITA_WORKSPACE/.lojita/` (e.g. `.lojita/lojita-assembler`, `.lojita/lojita-sys-orch`), or `cas:<64-hex-sha256>`. -/
  binPath     : String
  /-- Command-line arguments passed directly via `execve`. -/
  args        : List String := []
  /-- Optional working directory (empty defaults to `$LOJITA_NODE_DIR`). -/
  cwd         : String := ""
  /-- Optional 64-hex `ExeSeal.binBlobHash` verified live against `lojita-kerneld` before execution. -/
  verifyBlob  : String := ""
  /-- Optional entry QName paired with `verifyBlob`. -/
  verifyEntry : String := ""
  /-- Optional hard-kill safety deadline in milliseconds (`0` = no automatic blind hard-kill deadline; `> 0` = exact monotonic deadline with no 10-minute cap). -/
  timeoutMs   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

private def exeRunExec (ctx : NodeRuntimeCtx) (args : ExeRunArgs) :=
  let binRaw := utf8 args.binPath
  let wd := if args.cwd.isEmpty then ctx.nodeDir else resolveAbs ctx.nodeDir (utf8 args.cwd)
  let cliArgv := args.args.map utf8
  let vBlob := utf8 args.verifyBlob
  let vEntry := utf8 args.verifyEntry
  let nodeHidden := joinPath ctx.nodeDir (utf8 ".node")
  let wsLojita := joinPath ctx.workspaceDir (utf8 ".lojita")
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
                      let tmpDir := joinPath nodeHidden (utf8 "tmp")
                      let tmpExe := joinPath tmpDir (utf8 "cas_run_" ++ natBs stampNs)
                      (PosixMachine.ofFree (do
                        let _ ← mkdirIfMissingFree nodeHidden
                        let _ ← mkdirIfMissingFree tmpDir
                        pure ())).bind fun () =>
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
                let candNode := resolveAbs ctx.nodeDir binRaw
                let candWs := resolveAbs ctx.workspaceDir binRaw
                let allowedAbs? : Option Bytes :=
                  if !hasDotDotSeg candNode && isUnderDir nodeHidden candNode then some candNode
                  else if !hasDotDotSeg candWs && isUnderDir wsLojita candWs then some candWs
                  else if !hasDotDotSeg candNode && isUnderDir wsLojita candNode then some candNode
                  else none
                match allowedAbs? with
                | none =>
                  .inl (ToolOutcome.err (utf8 "EXE_RUN_DENIED: binPath must be under .node/, .lojita/, or cas:<sha256>: " ++ binRaw))
                | some binAbs =>
                  .inr <|
                    eitherMachine <| .inr <|
                      (runChildBoundedMachine ctx binAbs cliArgv wd args.timeoutMs).map formatBoundedChildOutcome

/-- Directly `execve` any sealed static ELF under `$LOJITA_NODE_DIR/.node/`, `$LOJITA_WORKSPACE/.lojita/`, or `cas:<64-hex-sha256>` (~5 ms cold start, zero shell). -/
def exeRunTool :=
  NativeToolDef.mk "lojita_exe_run" .metaOrch
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := true
      spawnsProcesses    := true
      requiresParentAuth := false }
    exeRunExec

end LojitaSys.Catalog.WorldRunnerTools
