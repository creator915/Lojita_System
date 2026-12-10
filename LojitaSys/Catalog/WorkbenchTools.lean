import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs
import LojitaSys.Scope.HostWrapper
import LojitaSys.Component.Spec

namespace LojitaSys.Catalog.WorkbenchTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs LojitaSys.Scope.HostWrapper
open LojitaSys.Component.Spec

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def utf8Bytes (s : String) : Bytes :=
  s.toUTF8.data.toList

private def natBytes (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

private def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

private def joinPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some 47 then dir ++ sub
  else dir ++ [47] ++ sub

private def eitherMach {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inl s'))
          | .inr a  => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inr s'))
          | .inr a  => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def loopMach {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def ensureWorkbenchDirsFree (nodeDir : Bytes) : FreeSys CoreCaps Unit := do
  let _ ← mkdirIfMissingFree nodeDir
  let _ ← mkdirIfMissingFree (joinPath nodeDir (utf8Bytes "spec"))
  let _ ← mkdirIfMissingFree (joinPath nodeDir (utf8Bytes "src"))
  let _ ← mkdirIfMissingFree (joinPath nodeDir (utf8Bytes ".node"))
  let _ ← mkdirIfMissingFree (joinPath nodeDir (utf8Bytes ".node/scratch"))
  return ()

private def clockNsFree : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok ns => return ns
  | _      => return 0

private def readFileRawMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (readAll hIo { fd := fd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok bs => return .ok bs
              | _      => return .error (utf8Bytes "READ_FAILED: " ++ path)
      | _ => .inl (.error (utf8Bytes "OPEN_READ_FAILED: " ++ path))

private def readFileListAsModRefsMachine (paths : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  loopMach (paths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | p :: ps =>
        .inr <|
          (readFileRawMachine p).map fun r =>
            match r with
            | .ok bs   => Sum.inl (ps, ModRef.inline bs :: acc)
            | .error e => Sum.inr (.error e)

private def loadTriagedExtraDepsMachine (nodeDir : Bytes) (depPaths : List Bytes) :=
  let StepOut := (List Bytes × List ModRef) ⊕ Except Bytes (List ModRef)
  loopMach (depPaths, ([] : List ModRef)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok acc.reverse))
      | rawP :: ps =>
        match resolveAllowedReadPath rawP with
        | some (.nodeSrc (some rel)) =>
          let fullP := joinPath (joinPath nodeDir (utf8Bytes "src")) rel.toBytes
          .inr <|
            (readFileRawMachine fullP).map fun r =>
              match r with
              | .error e => Sum.inr (.error e)
              | .ok bs =>
                match triageWorkbenchBytes bs with
                | .error te => Sum.inr (.error (utf8Bytes "EXTRA_DEP_TRIAGE_REJECTED (" ++ rawP ++ utf8Bytes "): " ++ te))
                | .ok _     => Sum.inl (ps, ModRef.inline bs :: acc)
        | some (.nodeSpec (some rel)) =>
          let fullP := joinPath (joinPath nodeDir (utf8Bytes "spec")) rel.toBytes
          .inr <|
            (readFileRawMachine fullP).map fun r =>
              match r with
              | .error e => Sum.inr (.error e)
              | .ok bs =>
                match triageWorkbenchBytes bs with
                | .error te => Sum.inr (.error (utf8Bytes "EXTRA_DEP_TRIAGE_REJECTED (" ++ rawP ++ utf8Bytes "): " ++ te))
                | .ok _     => Sum.inl (ps, ModRef.inline bs :: acc)
        | _ =>
          .inl (.inr (.error (utf8Bytes "WORKBENCH_EXTRA_DEP_DENIED: must be under src/ or spec/: " ++ rawP)))

private def selectWorkbenchPreludePaths (workspaceDir : Bytes) (imports : List Bytes) : List Bytes :=
  let needOwn := imports.any (fun m => hasPrefixBytes (utf8Bytes "Ownership.") m)
  let needMath := imports.any (fun m => hasPrefixBytes (utf8Bytes "LojitaSys.MathSystem.") m)
  let needScopeBase := imports.any (fun m => m == utf8Bytes "LojitaSys.Scope.Base" || m == utf8Bytes "LojitaSys.Scope.Proofs")
  let needScopeProofs := imports.any (fun m => m == utf8Bytes "LojitaSys.Scope.Proofs")
  let needClosure := imports.any (fun m => hasPrefixBytes (utf8Bytes "LojitaSys.Closure.") m)
  let rels : List String :=
    (if needOwn then ["Ownership/Base.lean", "Ownership/Spec.lean", "Ownership/Prog.lean"] else []) ++
    (if needMath then ["LojitaKernel/Kernel.lean", "LojitaSys/MathSystem/Base.lean"] else []) ++
    (if needScopeBase then ["LojitaSys/Scope/Base.lean"] else []) ++
    (if needScopeProofs then ["LojitaSys/Scope/Proofs.lean"] else []) ++
    (if needClosure then ["LojitaSys/Closure/Sha256.lean", "LojitaSys/Closure/Spec.lean", "LojitaSys/Closure/CodecImpl.lean"] else []) ++
    [ "LojitaSys/Scope/ScopedPath.lean",
      "LojitaSys/Scope/ScopedFs.lean",
      "LojitaSys/Scope/HostWrapper.lean" ]
  rels.map (fun r => joinPath workspaceDir (utf8Bytes r))

private def writeChunkAllMachine (fd : Fd) (chunk : ByteArray) :=
  loopMach (0 : Nat) fun off =>
    PosixMachine.doneOr (A := Nat ⊕ Except Errno Unit) <|
      if off >= chunk.size then .inl (.inr (.ok ()))
      else
        let slice := if off == 0 then chunk else chunk.extract off chunk.size
        let act : FreeSys CoreCaps (Ret Nat) :=
          FreeSys.call (PolyOp.mutate (.stream fd slice none)).toSys hIo
        .inr <|
          (PosixMachine.ofFree act).map fun r =>
            match r with
            | .ok n =>
              if n == 0 then .inr (.error .EIO)
              else .inl (off + n)
            | .err .EINTR   => .inl off
            | .err e        => .inr (.error e)
            | .wouldBlock _ => .inr (.error .EAGAIN)

private def copyFileStreamMachine (srcPath dstPath : Bytes) (mode : FileMode := 0o755) :=
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let openSrc : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none srcPath rFlags 0)).toSys hFs
  let openDst : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none dstPath wFlags mode)).toSys hFs
  (PosixMachine.ofFree openSrc).bind fun sRes =>
    PosixMachine.doneOr (A := Except Errno Unit) <|
      match sRes with
      | .err e        => .inl (.error e)
      | .wouldBlock _ => .inl (.error .EAGAIN)
      | .ok sfd       =>
        .inr <|
          (PosixMachine.ofFree openDst).bind fun dRes =>
            eitherMach <|
              match dRes with
              | .err e =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error e
              | .wouldBlock _ =>
                .inl <| PosixMachine.ofFree (A := Except Errno Unit) do
                  let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                  return .error .EAGAIN
              | .ok dfd =>
                .inr <|
                  (loopMach () fun () =>
                    let readAct : FreeSys CoreCaps (Ret ByteArray) :=
                      FreeSys.call (PolyOp.observe (.stream sfd 65536 none)).toSys hIo
                    (PosixMachine.ofFree readAct).bind fun rRes =>
                      PosixMachine.doneOr (A := Unit ⊕ Except Errno Unit) <|
                        match rRes with
                        | .err .EINTR   => .inl (.inl ())
                        | .err e        => .inl (.inr (.error e))
                        | .wouldBlock _ => .inl (.inr (.error .EAGAIN))
                        | .ok chunk     =>
                          if chunk.size == 0 then .inl (.inr (.ok ()))
                          else
                            .inr <|
                              (writeChunkAllMachine dfd chunk).map fun wRes =>
                                match wRes with
                                | .ok ()   => .inl ()
                                | .error e => .inr (.error e)
                  ).bind fun copyRes =>
                    PosixMachine.ofFree (A := Except Errno Unit) do
                      let _ ← FreeSys.call (PolyOp.release (.fd sfd)).toSys hIo
                      let _ ← FreeSys.call (PolyOp.release (.fd dfd)).toSys hIo
                      return copyRes

private abbrev OracleRunState (k : KernelRetKind) : Type :=
  Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply k) ⊕ IpcCallState k ⊕ (UnixOracleConn × KernelReply k) × Unit)

private def oracleBuildExe (sockPath : Bytes) (mods : List ModRef) (entry : Bytes) :
    PosixMachine CoreCaps (OracleRunState .exeSeal) (Except Bytes ExeSeal) :=
  (runOverUnixOracle hIo hNet sockPath (.buildExe mods entry)).map fun r =>
    match r with
    | .ok (.ok eSeal) => Except.ok eSeal
    | .ok (.error e)  => Except.error e
    | .error e        => Except.error e

private def oracleVerifyExe (sockPath : Bytes) (eSeal : ExeSeal) :
    PosixMachine CoreCaps (OracleRunState .sealValid) (Except Bytes Bool) :=
  (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
    match r with
    | .ok (.ok b)    => Except.ok b
    | .ok (.error e) => Except.error e
    | .error e       => Except.error e

private def runSandboxedWorkbenchElfMachine
    (nodeDir scratchDir binPath : Bytes) (cliArgs : List Bytes)
    (sealHash modName : Bytes) (timeoutMs : Nat) :=
  let capMs := if timeoutMs == 0 then 30000 else min timeoutMs 120000
  (PosixMachine.ofFree clockNsFree).bind fun stampNs =>
    let stamp := natBytes stampNs
    let outPath := joinPath scratchDir (utf8Bytes ".wb_out_" ++ stamp ++ utf8Bytes ".tmp")
    let errPath := joinPath scratchDir (utf8Bytes ".wb_err_" ++ stamp ++ utf8Bytes ".tmp")
    (PosixMachine.ofFree (A := Except Bytes (Fd × Nat)) do
      let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
      let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") rFlags 0)).toSys hFs
      let oRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none outPath wFlags 0o600)).toSys hFs
      let eRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none errPath wFlags 0o600)).toSys hFs
      match iRes, oRes, eRes with
      | .ok ifd, .ok ofd, .ok efd =>
        let t0Ns ← clockNsFree
        let spec : SpawnSpec := {
          program         := binPath
          argv            := binPath :: cliArgs
          envOverride     := some [
            (utf8Bytes "LOJITA_NODE_DIR", nodeDir),
            (utf8Bytes "PATH", utf8Bytes "/usr/bin:/bin")
          ]
          cwd             := some scratchDir
          fdMap           := [(ifd, 0), (ofd, 1), (efd, 2)]
          newProcessGroup := true
        }
        let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, t0Ns / 1000000)
        | _       => return .error (utf8Bytes "WORKBENCH_SPAWN_FAILED")
      | ri, ro, re =>
        match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
        return .error (utf8Bytes "WORKBENCH_OPEN_IO_FAILED")
    ).bind fun spRes =>
      eitherMach <|
        match spRes with
        | .error e =>
          .inl <| PosixMachine.ofFree (A := ToolOutcome) do
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none binPath false))).toSys hFs
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
            return ToolOutcome.err e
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
                let code :=
                  match rRes with
                  | .ok (some cr) =>
                    match cr.status with
                    | .exited c   => c
                    | .signaled s => 128 + s
                  | _ => 1
                return (finished, code, dt)
              ).bind fun (finished, code, dt) =>
                (readFileRawMachine outPath).bind fun oRead =>
                  (readFileRawMachine errPath).bind fun eRead =>
                    PosixMachine.ofFree (A := ToolOutcome) do
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none binPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none outPath false))).toSys hFs
                      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none errPath false))).toSys hFs
                      let outBs := (match oRead with | .ok b => b | _ => []).take 1048576
                      let errBs := (match eRead with | .ok b => b | _ => []).take 1048576
                      let hdr :=
                        if finished then
                          utf8Bytes "EXIT=" ++ natBytes code ++
                          utf8Bytes " ELAPSED_MS=" ++ natBytes dt ++
                          utf8Bytes " SEAL=" ++ sealHash ++
                          utf8Bytes " MOD=" ++ modName ++ [10]
                        else
                          utf8Bytes "WORKBENCH_TIMEOUT_KILLED after " ++ natBytes dt ++
                          utf8Bytes "ms SEAL=" ++ sealHash ++ [10]
                      let body := hdr ++ utf8Bytes "STDOUT:\n" ++ outBs ++
                        (if errBs.isEmpty then [] else utf8Bytes "\nSTDERR:\n" ++ errBs)
                      return { isError := (!finished || code != 0), text := body }

/-- Arguments for compiling and executing a capability-sandboxed Lean 4 workbench script. -/
structure WorkbenchRunArgs where
  /-- Pure closed-world Lean 4 module defining `def tool (ws : ScopedWorkspace) : WorkbenchM S UInt32`. Screened by `HostWrapper.WorkbenchTriage` (rejects raw POSIX/IO imports and tokens). -/
  code      : String
  /-- Entry function name inside the module namespace accepting `ws : ScopedWorkspace` (defaults to `tool`). -/
  entryFn   : String := "tool"
  /-- Optional extra dependency `.lean` paths under `src/` or `spec/` in topological order (also screened by `WorkbenchTriage`). -/
  extraDeps : List String := []
  /-- Optional command-line arguments passed to the sandboxed workbench executable. -/
  args      : List String := []
  /-- Execution timeout in milliseconds (default 30000, maximum 120000). -/
  timeoutMs : Nat := 30000
  deriving Repr, DecidableEq, Inhabited

private def workbenchRunExec (ctx : NodeRuntimeCtx) (args : WorkbenchRunArgs) :=
  let userSrc := utf8Bytes args.code
  let effEntry := utf8Bytes (if args.entryFn.isEmpty then "tool" else args.entryFn)
  let wrapperMod := utf8Bytes "Assembled.WorkbenchMain"
  let wrapperEntry := utf8Bytes "Assembled.WorkbenchMain.app"
  PosixMachine.doneOr (A := ToolOutcome) <|
    if userSrc.isEmpty then
      .inl (ToolOutcome.errStr "WORKBENCH_EMPTY_CODE")
    else
      match prepareWorkbenchRun userSrc effEntry wrapperMod with
      | .error triageErr =>
        .inl (ToolOutcome.err triageErr)
      | .ok (rep, wrapperSrc) =>
        let preludePaths := selectWorkbenchPreludePaths ctx.workspaceDir rep.imports
        let extraDepPaths := args.extraDeps.map utf8Bytes
        .inr <|
          (readFileListAsModRefsMachine preludePaths).bind fun preRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match preRes with
              | .error e => .inl (ToolOutcome.err (utf8Bytes "WORKBENCH_PRELUDE_ERROR: " ++ e))
              | .ok preMods =>
                .inr <|
                  (loadTriagedExtraDepsMachine ctx.nodeDir extraDepPaths).bind fun depRes =>
                    PosixMachine.doneOr (A := ToolOutcome) <|
                      match depRes with
                      | .error e => .inl (ToolOutcome.err e)
                      | .ok extraMods =>
                        let allMods := preMods ++ extraMods ++ [.inline userSrc, .inline wrapperSrc]
                        .inr <|
                          (oracleBuildExe ctx.kernelSock allMods wrapperEntry).bind fun bRes =>
                            PosixMachine.doneOr (A := ToolOutcome) <|
                              match bRes with
                              | .error ke => .inl (ToolOutcome.err (utf8Bytes "WORKBENCH_BUILD_REJECTED: " ++ ke))
                              | .ok eSeal =>
                                .inr <|
                                  (oracleVerifyExe ctx.kernelSock eSeal).bind fun vRes =>
                                    PosixMachine.doneOr (A := ToolOutcome) <|
                                      match vRes with
                                      | .ok true =>
                                        .inr <|
                                          (PosixMachine.ofFree (A := Bytes × Bytes) do
                                            ensureWorkbenchDirsFree ctx.nodeDir
                                            let ns ← clockNsFree
                                            let scratchDir := joinPath ctx.nodeDir (utf8Bytes ".node/scratch")
                                            let binPath := joinPath scratchDir (utf8Bytes ".wb_" ++ natBytes ns ++ utf8Bytes ".elf")
                                            return (scratchDir, binPath)
                                          ).bind fun (scratchDir, binPath) =>
                                            let blobPath := joinPath (joinPath ctx.casDir (utf8Bytes "blob")) eSeal.binBlobHash
                                            (copyFileStreamMachine blobPath binPath 0o755).bind fun cRes =>
                                              PosixMachine.doneOr (A := ToolOutcome) <|
                                                match cRes with
                                                | .error _ =>
                                                  .inl (ToolOutcome.err (utf8Bytes "WORKBENCH_CAS_STAGE_FAILED: " ++ eSeal.binBlobHash))
                                                | .ok () =>
                                                  .inr <|
                                                    (PosixMachine.ofFree (A := Unit) do
                                                      let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none binPath) 0o755)).toSys hFs
                                                      return ()
                                                    ).bind fun () =>
                                                      runSandboxedWorkbenchElfMachine ctx.nodeDir scratchDir binPath
                                                        (args.args.map utf8Bytes) eSeal.binBlobHash rep.modName args.timeoutMs
                                      | _ =>
                                        .inl (ToolOutcome.errStr "WORKBENCH_EXE_SEAL_INVALID")

/-- Compile and execute a language-sandboxed Lean 4 workbench script (`def tool (ws : ScopedWorkspace) := ...` returning `WorkbenchM S UInt32`) inside `$LOJITA_NODE_DIR/.node/scratch/`.
    - **Allowed imports**: `LojitaSys.Scope.{ScopedPath,ScopedFs,Base,Proofs}`, `LojitaCtx.Posix.{Types,Errno}`, `LojitaCtx.ColoredPolycategory.*`, `LojitaCtx.Oracle.{Base,Coalg,Spec}`, `Ownership.{Base,Spec,Prog}`, `LojitaKernel.*`, `LojitaSys.MathSystem.*`, `Std.*`, `Batteries.*`, `Mathlib.<Sub>.*` (raw `PolyOp`/`PosixMachine`/`FsLib` are replaced by `ScopedFs`).
    - **`ScopedWorkspace` capabilities**: `ws.specCap : ReadOnlyDirCap` (`spec/`), `ws.srcCap : ReadWriteDirCap` (`src/`), `ws.scratchCap : ReadWriteDirCap` (`.node/scratch/`). Build safe paths via `ScopedRelPath.ofString`.
    - **`WorkbenchM` combinators (`LojitaSys.Scope.ScopedFs`)**: `wbPure`, `wbMap`, `wbBind`, `wbAndThen`, `wbDoneOr`, `wbEither`, `wbLoop`, `wbPrintLine`, `wbEprintLine`, `wbReadFile`/`wbReadFileRW`, `wbWriteFileAtomic`, `wbEditExact`, `wbMkdirPath`, `wbUnlinkFile`, `wbListDir`/`wbListDirRW`, `wbSearchText`/`wbSearchTextRW`.
    - **Minimal skeleton**:
      ```lean
      import LojitaCtx.Posix.Types
      import LojitaSys.Scope.ScopedPath
      import LojitaSys.Scope.ScopedFs
      namespace Wb.Probe
      open LojitaCtx.Posix LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs
      def tool (ws : ScopedWorkspace) :=
        match ScopedRelPath.ofString "Spec.lean" with
        | some rel => wbDoneOr <| .inr <| wbBind (wbReadFile ws.specCap rel) fun
          | .ok bs   => wbAndThen (wbPrintLine ("Bytes: " ++ toString bs.length)) (wbPure (0 : UInt32))
          | .error _ => wbPure (1 : UInt32)
        | none => wbDoneOr (.inl (1 : UInt32))
      end Wb.Probe
      ``` -/
def workbenchRunTool :=
  NativeToolDef.mk "lojita_workbench_run" .metaWorkbench
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := true
      requiresParentAuth := false }
    workbenchRunExec

end LojitaSys.Catalog.WorkbenchTools
