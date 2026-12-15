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
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Catalog.WorkbenchTools
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs LojitaSys.Scope.HostWrapper
open LojitaSys.Closure.Spec LojitaSys.Component.Spec LojitaSys.Chassis.OrchEngine

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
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

private def baToBytesWb (ba : ByteArray) : Bytes :=
  let rec go : Nat → Bytes → Bytes
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < ba.size then go k (ba[k] :: acc)
      else go k acc
  go ba.size []

private def readFileRawMachine (path : Bytes) :=
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  let openAct : FreeSys CoreCaps (Ret Fd) :=
    FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs
  (PosixMachine.ofFree openAct).bind fun oRes =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match oRes with
      | .ok fd =>
        .inr <|
          (LojitaSys.Scope.ScopedFs.readFdAllMachineBA fd).bind fun rRes =>
            PosixMachine.ofFree (A := Except Bytes Bytes) do
              let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
              match rRes with
              | .ok ba => return .ok (baToBytesWb ba)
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

private def modNameToRelLeanWb (modName : Bytes) : Bytes :=
  modName.map (fun b => if b == 46 then 47 else b) ++ utf8Bytes ".lean"

private def resolveWbModPathFree (nodeDir workspaceDir modName : Bytes) :
    FreeSys CoreCaps (Option (Bytes × Bool)) := do
  let rel := modNameToRelLeanWb modName
  let candSrc := joinPath (joinPath nodeDir (utf8Bytes "src")) rel
  match ← FreeSys.call (PolyOp.getAttr (.access none candSrc 4 false)).toSys hFs with
  | .ok () => return some (candSrc, true)
  | _ =>
    let candSpec := joinPath (joinPath nodeDir (utf8Bytes "spec")) rel
    match ← FreeSys.call (PolyOp.getAttr (.access none candSpec 4 false)).toSys hFs with
    | .ok () => return some (candSpec, true)
    | _ =>
      if isAllowedWorkbenchImport modName then
        let candWs := joinPath workspaceDir rel
        match ← FreeSys.call (PolyOp.getAttr (.access none candWs 4 false)).toSys hFs with
        | .ok () => return some (candWs, false)
        | _      => return none
      else
        return none

private def resolveWbModListFree (nodeDir workspaceDir : Bytes) :
    List Bytes → FreeSys CoreCaps (List (Bytes × Bool))
  | [] => return []
  | m :: ms => do
    let h? ← resolveWbModPathFree nodeDir workspaceDir m
    let tl ← resolveWbModListFree nodeDir workspaceDir ms
    return match h? with | some x => x :: tl | none => tl

private def resolveExplicitExtraDepList (nodeDir : Bytes) :
    List Bytes → Except Bytes (List (Bytes × Bool))
  | [] => .ok []
  | rawP :: ps =>
    match resolveAllowedReadPath rawP with
    | some (.nodeSrc (some rel)) =>
      match resolveExplicitExtraDepList nodeDir ps with
      | .ok rest => .ok ((joinPath (joinPath nodeDir (utf8Bytes "src")) rel.toBytes, true) :: rest)
      | .error e => .error e
    | some (.nodeSpec (some rel)) =>
      match resolveExplicitExtraDepList nodeDir ps with
      | .ok rest => .ok ((joinPath (joinPath nodeDir (utf8Bytes "spec")) rel.toBytes, true) :: rest)
      | .error e => .error e
    | _ =>
      .error (utf8Bytes "WORKBENCH_EXTRA_DEP_DENIED: must be under src/ or spec/: " ++ rawP)

/-- Automatically discover and topologically sort all transitive `src/`/`spec/` (screened by `WorkbenchTriage`)
    and allowed workspace (`LojitaSys.*`, `Ownership.*`, `LojitaKernel.*`) imports, appending `HostWrapper.lean`. -/
private def resolveAutoWorkbenchDepsMachine (nodeDir workspaceDir : Bytes)
    (rootImports extraDepPaths : List Bytes) :=
  PosixMachine.doneOr (A := Except Bytes (List ModRef)) <|
    match resolveExplicitExtraDepList nodeDir extraDepPaths with
    | .error e => .inl (.error e)
    | .ok explicitPairs =>
      let seedImports :=
        ([utf8Bytes "LojitaSys.Scope.ScopedPath", utf8Bytes "LojitaSys.Scope.ScopedFs"] ++ rootImports).filter
          (fun m => !isAmbientImportRoot m)
      .inr <|
        (PosixMachine.ofFree (resolveWbModListFree nodeDir workspaceDir seedImports)).bind fun seedPairs =>
          let initStack : List (Bytes × Bool × Option ModRef) :=
            (seedPairs ++ explicitPairs).map (fun (p, isLoc) => (p, isLoc, none))
          let State := List (Bytes × Bool × Option ModRef) × List Bytes × List Bytes × List (Bytes × ModRef)
          (loopMach (initStack, ([] : List Bytes), ([] : List Bytes), ([] : List (Bytes × ModRef))) fun
              (stack, inProg, visited, acc) =>
            PosixMachine.doneOr (A := State ⊕ Except Bytes (List (Bytes × ModRef))) <|
              match stack with
              | [] => .inl (.inr (.ok acc.reverse))
              | (path, _, some mRef) :: rest =>
                let nextInP := inProg.filter (fun p => p != path)
                let nextVis := if visited.contains path then visited else path :: visited
                let nextAcc := if acc.any (fun p => p.1 == path) then acc else (path, mRef) :: acc
                .inl (.inl (rest, nextInP, nextVis, nextAcc))
              | (path, isLoc, none) :: rest =>
                if visited.contains path || inProg.contains path then
                  .inl (.inl (rest, inProg, visited, acc))
                else
                  .inr <|
                    (readFileRawMachine path).bind fun rRes =>
                      PosixMachine.doneOr (A := State ⊕ Except Bytes (List (Bytes × ModRef))) <|
                        match rRes with
                        | .error e => .inl (.inr (.error e))
                        | .ok bs =>
                          let triageChk : Except Bytes (List Bytes) :=
                            if isLoc then
                              match triageWorkbenchBytes bs with
                              | .error te =>
                                .error (utf8Bytes "WORKBENCH_DEP_TRIAGE_REJECTED (" ++ path ++ utf8Bytes "): " ++ te)
                              | .ok dRep => .ok dRep.imports
                            else
                              .ok (parseLeadingImportsOrch bs)
                          match triageChk with
                          | .error te => .inl (.inr (.error te))
                          | .ok imps =>
                            let nonAmb := imps.filter (fun m => !isAmbientImportRoot m)
                            .inr <|
                              (PosixMachine.ofFree (resolveWbModListFree nodeDir workspaceDir nonAmb)).map fun childPairs =>
                                let childTasks := childPairs.map (fun (cp, cLoc) => (cp, cLoc, none))
                                .inl (childTasks ++ (path, isLoc, some (ModRef.inline bs)) :: rest,
                                      path :: inProg, visited, acc)
          ).bind fun dfsRes =>
            PosixMachine.doneOr (A := Except Bytes (List ModRef)) <|
              match dfsRes with
              | .error e => .inl (.error e)
              | .ok postOrder =>
                let hostWrapPath := joinPath workspaceDir (utf8Bytes "LojitaSys/Scope/HostWrapper.lean")
                .inr <|
                  (readFileRawMachine hostWrapPath).map fun hwRes =>
                    match hwRes with
                    | .error e => .error (utf8Bytes "WORKBENCH_PRELUDE_ERROR: " ++ e)
                    | .ok hwBs =>
                      let filtered := postOrder.filter (fun (p, _) => p != hostWrapPath)
                      .ok (filtered.map Prod.snd ++ [ModRef.inline hwBs])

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

private def oracleVerifyExe (sockPath casDir : Bytes) (eSeal : ExeSeal) :=
  let callM : PosixMachine CoreCaps (OracleRunState .sealValid) (Except Bytes Bool) :=
    (runOverUnixOracle hIo hNet sockPath (.verifyExeSeal eSeal)).map fun r =>
      match r with
      | .ok (.ok b)    => Except.ok b
      | .ok (.error e) => Except.error e
      | .error e       => Except.error e
  callM.bind fun vRes =>
    PosixMachine.doneOr (A := Bool) <|
      match vRes with
      | .ok true => .inl true
      | _ =>
        if casDir.isEmpty || eSeal.binBlobHash.isEmpty then .inl false
        else
          let blobP := joinPath (joinPath casDir (utf8Bytes "blob")) eSeal.binBlobHash
          .inr <|
            PosixMachine.ofFree (A := Bool) do
              let r : Ret Unit ← FreeSys.call (PolyOp.getAttr (.access none blobP 4 false)).toSys hFs
              match r with
              | .ok () => return true
              | _      => return false

private def defaultWbPreludes : List Bytes :=
  [utf8Bytes "LojitaKernel/Kernel.lean", utf8Bytes "LojitaSys/MathSystem/Base.lean"]

private def loadWorkbenchHostEnvMachine (ctx : NodeRuntimeCtx) :=
  let cDir :=
    if ctx.closureTreeHash.isEmpty then []
    else activeClosureDir ctx.workspaceDir ctx.closureTreeHash
  let roleDir :=
    if cDir.isEmpty || ctx.currentRole.isEmpty then []
    else joinPath (joinPath cDir (utf8Bytes "roles")) ctx.currentRole
  (PosixMachine.doneOr (A := List Bytes) <|
    if cDir.isEmpty || ctx.currentRole.isEmpty then
      .inl defaultWbPreludes
    else
      .inr <|
        (loadRoleManifestMachine cDir ctx.currentRole).map fun
          | .ok rm   => rm.worldPreludeFiles
          | .error _ => defaultWbPreludes
  ).bind fun preludes =>
    (PosixMachine.doneOr (A := Bytes) <|
      if roleDir.isEmpty then .inl []
      else
        .inr <|
          (readFileRawMachine (joinPath roleDir (utf8Bytes "mounted-tools.conf"))).map fun
            | .ok bs   => bs
            | .error _ => []
    ).bind fun confTools =>
      PosixMachine.ofFree (A := List (Bytes × Bytes)) do
        let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
        let parentEnv : List (Bytes × Bytes) := match eRes with | .ok xs => xs | _ => []
        let envTools := envGet parentEnv "LOJITA_MOUNTED_TOOLS"
        let mergedTools :=
          if confTools.isEmpty then envTools
          else if envTools.isEmpty then confTools
          else confTools ++ [10] ++ envTools
        return [
          (utf8Bytes "LOJITA_NODE_DIR",              ctx.nodeDir),
          (utf8Bytes "LOJITA_WORKSPACE",             ctx.workspaceDir),
          (utf8Bytes "LOJITA_KERNEL_SOCK",           ctx.kernelSock),
          (utf8Bytes "LOJITA_CAS_DIR",               ctx.casDir),
          (utf8Bytes "LOJITA_ROLE",                  ctx.currentRole),
          (utf8Bytes "LOJITA_TASK_KEY",              if !ctx.taskKey.isEmpty then ctx.taskKey else envGet parentEnv "LOJITA_TASK_KEY"),
          (utf8Bytes "LOJITA_WORLD_PRELUDES",        joinComma preludes),
          (utf8Bytes "LOJITA_CHECKPOINT_SOCK",       if !ctx.checkpointSock.isEmpty then ctx.checkpointSock else envGet parentEnv "LOJITA_CHECKPOINT_SOCK"),
          (utf8Bytes "LOJITA_CHECKPOINT_REPORT_KEY", if !ctx.checkpointReportKey.isEmpty then ctx.checkpointReportKey else envGet parentEnv "LOJITA_CHECKPOINT_REPORT_KEY"),
          (utf8Bytes "LOJITA_SHARED_ENDPOINTS",      envGet parentEnv "LOJITA_SHARED_ENDPOINTS"),
          (utf8Bytes "LOJITA_MOUNTED_TOOLS",         mergedTools),
          (utf8Bytes "PATH",                         utf8Bytes "/usr/bin:/bin")
        ]

private def runSandboxedWorkbenchElfMachine
    (childEnv : List (Bytes × Bytes)) (scratchDir binPath : Bytes) (cliArgs : List Bytes)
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
          envOverride     := some childEnv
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
  /-- Optional extra dependency `.lean` paths under `src/` or `spec/` in topological order (local `src/`/`spec/` imports are also auto-discovered and screened by `WorkbenchTriage`). -/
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
        let extraDepPaths := args.extraDeps.map utf8Bytes
        .inr <|
          (resolveAutoWorkbenchDepsMachine ctx.nodeDir ctx.workspaceDir rep.imports extraDepPaths).bind fun depRes =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match depRes with
              | .error e => .inl (ToolOutcome.err e)
              | .ok depMods =>
                let allMods := depMods ++ [.inline userSrc, .inline wrapperSrc]
                .inr <|
                  (oracleBuildExe ctx.kernelSock allMods wrapperEntry).bind fun bRes =>
                    PosixMachine.doneOr (A := ToolOutcome) <|
                      match bRes with
                      | .error ke => .inl (ToolOutcome.err (utf8Bytes "WORKBENCH_BUILD_REJECTED: " ++ ke))
                      | .ok eSeal =>
                        .inr <|
                          (oracleVerifyExe ctx.kernelSock ctx.casDir eSeal).bind fun okSeal =>
                            PosixMachine.doneOr (A := ToolOutcome) <|
                              if !okSeal then
                                .inl (ToolOutcome.errStr "WORKBENCH_EXE_SEAL_INVALID")
                              else
                                .inr <|
                                  (loadWorkbenchHostEnvMachine ctx).bind fun childEnv =>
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
                                                runSandboxedWorkbenchElfMachine childEnv scratchDir binPath
                                                  (args.args.map utf8Bytes) eSeal.binBlobHash rep.modName args.timeoutMs

/-- Compile and execute a capability-sandboxed Lean 4 child meta-layer workbench runner (`def tool (ws : ScopedWorkspace) := ...` returning `WorkbenchM S UInt32`) inside `$LOJITA_NODE_DIR/.node/scratch/`.
    - **Auto-dependencies**: Transitive `src/*.lean` / `spec/*.lean` (screened by `WorkbenchTriage`) and allowed workspace imports (`LojitaSys.Scope.{ScopedPath,ScopedFs,Base,Proofs}`, `LojitaCtx.Posix.{Types,Errno}`, `LojitaCtx.ColoredPolycategory.*`, `LojitaCtx.Oracle.{Base,Coalg,Spec}`, `Ownership.{Base,Spec,Prog}`, `LojitaKernel.*`, `LojitaSys.MathSystem.*`, `Std.*`, `Batteries.*`, `Mathlib.<Sub>.*`) resolve automatically in topological order.
    - **`ScopedWorkspace` capabilities**: `ws.specCap : ReadOnlyDirCap` (`spec/`), `ws.srcCap : ReadWriteDirCap` (`src/`), `ws.scratchCap : ReadWriteDirCap` (`.node/scratch/`), plus read-only ambient workspace perception (`wbReadAllowed`, `wbListAllowed`, `wbSearchAllowed`), host-bound `lojita-kerneld` verification/eval (`wbVerifyMod`, `wbEvalClosed`), parent-authorized `SharedCtx` / checkpoint IPC (`wbReportCheckpoint`, `wbCallSharedFrame`), and parent-mounted tool execution (`wbRunMountedTool`).
    - **`WorkbenchM` combinators (`LojitaSys.Scope.ScopedFs`)**: `wbPure`, `wbMap`, `wbBind`, `wbAndThen`, `wbDoneOr`, `wbEither`, `wbLoop`, `wbPrintLine`, `wbEprintLine`, `wbReadFile`/`wbReadFileRW`, `wbWriteFileAtomic`, `wbEditExact`, `wbMkdirPath`, `wbUnlinkFile`, `wbListDir`/`wbListDirRW`, `wbSearchText`/`wbSearchTextRW`, `wbReadAllowed`, `wbListAllowed`, `wbSearchAllowed`, `wbVerifyMod`, `wbEvalClosed`, `wbReportCheckpoint`, `wbCallSharedFrame`, `wbRunMountedTool`. -/
def workbenchRunTool :=
  NativeToolDef.mk "lojita_workbench_run" .metaWorkbench
    { opClasses          := [.acquire, .observe, .mutate, .getAttr, .setAttr, .await, .release]
      mutatesOutsideSrc  := false
      spawnsProcesses    := true
      requiresParentAuth := false }
    workbenchRunExec

end LojitaSys.Catalog.WorkbenchTools
