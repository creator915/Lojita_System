import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine
import LojitaSys.ProgramBench.TaskOps

namespace LojitaSys.ProgramBench.DriverMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.ProtocolSpec LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine
open LojitaSys.ProgramBench.TaskOps

/- ## 1. Queue Parsing & CLI Flags -/

structure QueueItem where
  rank   : Nat   := 0
  iid    : Bytes := []
  tier   : Nat   := 1
  slots  : Nat   := 1
  cached : Bool  := false
  deriving Repr, DecidableEq, Inhabited

structure RunOpts where
  minTier     : Nat   := 0
  maxTier     : Nat   := 4
  maxSlots    : Nat   := 4
  evalSlots   : Nat   := 2
  maxTasks    : Nat   := 0
  maxNewTasks : Nat   := 0
  onlyIid     : Bytes := []
  closureHash : Bytes := b "df9ab2a433b4ca191e582c940dac7c092c6db681da8617ba152c6cad08d5333f"
  backend     : Bytes := b "codex"
  model       : Bytes := b "gpt-6.3-astra"
  keepImage   : Bool  := false
  deriving Repr, DecidableEq, Inhabited

private def parseQueueTsv (raw : Bytes) : List QueueItem :=
  let lines := splitByte 10 raw
  lines.filterMap fun l =>
    let t := trimBytes l
    if t.isEmpty || hasPrefixBytes (b "rank\t") t || t.head? == some 35 then none
    else
      match splitByte 9 t with
      | rankB :: iidB :: tierB :: slotsB :: _ :: _ :: _ :: _ :: cachedB :: _ =>
        some {
          rank   := (LojitaSys.Chassis.JsonRpc.parseNatBytes (trimBytes rankB)).getD 0
          iid    := trimBytes iidB
          tier   := (LojitaSys.Chassis.JsonRpc.parseNatBytes (trimBytes tierB)).getD 1
          slots  := max 1 ((LojitaSys.Chassis.JsonRpc.parseNatBytes (trimBytes slotsB)).getD 1)
          cached := trimBytes cachedB == b "1"
        }
      | _ => none

private def parseRunOptsAux (acc : RunOpts) : (xs : List Bytes) → RunOpts
  | [] => acc
  | k :: tl =>
    if k == b "--keep-image" then
      parseRunOptsAux { acc with keepImage := true } tl
    else
      match tl with
      | v :: tl2 =>
        if k == b "--min-tier" then
          parseRunOptsAux { acc with minTier := (LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.minTier } tl2
        else if k == b "--max-tier" then
          parseRunOptsAux { acc with maxTier := (LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.maxTier } tl2
        else if k == b "--slots" then
          parseRunOptsAux { acc with maxSlots := max 1 ((LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.maxSlots) } tl2
        else if k == b "--eval-slots" then
          parseRunOptsAux { acc with evalSlots := max 1 ((LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.evalSlots) } tl2
        else if k == b "--max-tasks" then
          parseRunOptsAux { acc with maxTasks := (LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.maxTasks } tl2
        else if k == b "--max-new-tasks" then
          parseRunOptsAux { acc with maxNewTasks := (LojitaSys.Chassis.JsonRpc.parseNatBytes v).getD acc.maxNewTasks } tl2
        else if k == b "--only" then
          parseRunOptsAux { acc with onlyIid := v } tl2
        else if k == b "--closure" then
          parseRunOptsAux { acc with closureHash := v } tl2
        else if k == b "--backend" then
          parseRunOptsAux { acc with backend := v } tl2
        else if k == b "--model" then
          parseRunOptsAux { acc with model := v } tl2
        else
          parseRunOptsAux acc (v :: tl2)
      | [] => acc
termination_by xs => xs.length

/- ## 2. Live Resource & Circuit-Breaker Telemetry -/

private def readDiskFreeMBFree (ws : Bytes) : FreeSys CoreCaps Nat := do
  let r : Ret FsStats ← FreeSys.call (PolyOp.getAttr (.fsStat (.path ws))).toSys hFs
  match r with
  | .ok st => return (st.bavail * st.bsize) / 1048576
  | _      => return 99999

private def readMemAvailMBFree : FreeSys CoreCaps Nat := do
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none (b "/proc/meminfo") flags 0)).toSys hFs with
  | .ok fd =>
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 4096 none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match r with
    | .ok ba =>
      let lines := splitByte 10 ba.data.toList
      match lines.find? (fun l => hasPrefixBytes (b "MemAvailable:") l) with
      | some l =>
        let rest := trimBytes (l.drop 13)
        let numTok := rest.takeWhile fun c => c >= 48 && c <= 57
        let kb := (LojitaSys.Chassis.JsonRpc.parseNatBytes numTok).getD 0
        return kb / 1024
      | none => return 99999
    | _ => return 99999
  | _ => return 99999

private def readStopReasonFree (ws : Bytes) : FreeSys CoreCaps (Option Bytes) := do
  let sp := stopSentinelPath ws
  let flags : OpenFlags := { access := .readOnly, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none sp flags 0)).toSys hFs with
  | .ok fd =>
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 512 none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    let txt := match r with | .ok ba => sanitizeSingleLine (trimBytes ba.data.toList) | _ => []
    return some (if txt.isEmpty then b "STOP_FILE_PRESENT" else txt)
  | _ => return none

private def triggerStopFree (ws reason : Bytes) : FreeSys CoreCaps Unit := do
  let sp := stopSentinelPath ws
  let flags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none sp flags 0o644)).toSys hFs with
  | .ok fd =>
    let data : Bytes := reason ++ [10]
    let ba : ByteArray := ByteArray.mk data.toArray
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd ba none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    pure ()
  | _ => pure ()

/- ## 3. Non-Blocking Child Spawners for Stage 1 (Pull), Stage 2 (Solve), Stage 3 (Eval), Stage 4 (Publish) -/

structure LiveSubJob where
  item    : QueueItem
  childFd : Fd
  startS  : Nat
  logPath : Bytes
  deriving Repr, DecidableEq, Inhabited

private def spawnDetachedLoggedFree (prog : Bytes) (args : List Bytes) (cwd : Bytes)
    (logPath : Bytes) : FreeSys CoreCaps (Except Bytes Fd) := do
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let nRes ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") rFlags 0)).toSys hFs
  let lRes ← FreeSys.call (PolyOp.acquire (.openFile none logPath wFlags 0o644)).toSys hFs
  match nRes, lRes with
  | .ok nfd, .ok lfd =>
    let spec : SpawnSpec := {
      program         := prog
      argv            := prog :: args
      envOverride     := none
      cwd             := some cwd
      fdMap           := [(nfd, 0), (lfd, 1), (lfd, 2)]
      newProcessGroup := true
    }
    let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd nfd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
    match ch with
    | .ok cfd => return .ok cfd
    | _       => return .error (b "SPAWN_FAILED: " ++ prog)
  | rn, rl =>
    match rn with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    match rl with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    return .error (b "OPEN_LOG_FAILED: " ++ logPath)

private def spawnStageChildFree (ws driverBin : Bytes) (it : QueueItem) :
    FreeSys CoreCaps (Except Bytes LiveSubJob) := do
  let _ ← mkdirIfMissingFree (runRootDir ws)
  let _ ← mkdirIfMissingFree (joinPath (runRootDir ws) (b "runs"))
  let tDir := taskRunDir ws it.iid
  let _ ← mkdirIfMissingFree tDir
  let logP := joinPath tDir (b "stage.log")
  let t0 ← readClockSecFree
  match ← spawnDetachedLoggedFree driverBin [b "stage", it.iid, natToBytes it.tier] ws logP with
  | .ok cfd  => return .ok { item := it, childFd := cfd, startS := t0, logPath := logP }
  | .error e => return .error e

private def spawnPkgEvalChildFree (ws driverBin : Bytes) (it : QueueItem) :
    FreeSys CoreCaps (Except Bytes LiveSubJob) := do
  let tDir := taskRunDir ws it.iid
  let logP := joinPath tDir (b "pkg_eval.log")
  let t0 ← readClockSecFree
  match ← spawnDetachedLoggedFree driverBin [b "pkg-eval", it.iid] ws logP with
  | .ok cfd  => return .ok { item := it, childFd := cfd, startS := t0, logPath := logP }
  | .error e => return .error e

private def spawnPublishChildFree (ws driverBin : Bytes) (keepImage : Bool) (it : QueueItem) :
    FreeSys CoreCaps (Except Bytes LiveSubJob) := do
  let tDir := taskRunDir ws it.iid
  let logP := joinPath tDir (b "publish.log")
  let args :=
    if keepImage then [b "publish", it.iid, b "--keep-image"]
    else [b "publish", it.iid]
  let t0 ← readClockSecFree
  match ← spawnDetachedLoggedFree driverBin args ws logP with
  | .ok cfd  => return .ok { item := it, childFd := cfd, startS := t0, logPath := logP }
  | .error e => return .error e

private def spawnSolveChildFree (ws : Bytes) (opts : RunOpts) (it : QueueItem) :
    FreeSys CoreCaps (Except Bytes LiveSubJob) := do
  let tDir := taskRunDir ws it.iid
  let refExe := joinPath tDir (b "ref/executable")
  let taskImg := imageNameForIid it.iid
  let nodeDir := joinPath tDir (b "node")
  let promptP := joinPath nodeDir (b "spec/prompt.txt")
  let logP := joinPath tDir (b "solve_orch.log")
  let wrapOracle := joinPath ws (b ".lojita/lojita-run-with-oracle")
  let orchBin := joinPath (activeClosureDir ws opts.closureHash) (b "bin/lojita-sys-orch")
  let taskKey := b "pb_" ++ (it.iid.map fun c => if (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) then c else 95)
  -- Pass `--image <task_cleanroom_v6>` so both `lojita_probe_ref_oracle` and `lojita_test_sealed_exe`
  -- run inside the task's exact cleanroom container (all .so libs, runtimes, PTY, and zero-shell fixtures)!
  let args : List Bytes := [
    b "--image", taskImg,
    ws, refExe, orchBin, b "wake",
    b "--sock", joinPath ws (b ".lojita/kerneld.sock"),
    b "--cas", joinPath ws (b ".lojita/cas"),
    b "--closure", opts.closureHash,
    b "--child-role", b "root",
    b "--backend", opts.backend,
    b "--mode", b "fresh",
    b "--model", opts.model,
    b "--dep", b "Ownership/Base.lean",
    b "--dep", b "Ownership/Spec.lean",
    b "--dep", b "Ownership/Prog.lean",
    b "--dep", b "Ownership/ModelFunctor.lean",
    b "--dep", b "Ownership/PosixLaws.lean",
    b "--dep", b "Ownership/PosixFunctor.lean",
    nodeDir, taskKey, promptP
  ]
  let t0 ← readClockSecFree
  match ← spawnDetachedLoggedFree wrapOracle args ws logP with
  | .ok cfd  => return .ok { item := it, childFd := cfd, startS := t0, logPath := logP }
  | .error e => return .error e

private def tryReapNonBlockFree (j : LiveSubJob) : FreeSys CoreCaps (Option (Nat × Nat)) := do
  let r : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap j.childFd true)).toSys hProc
  match r with
  | .ok (some cr) =>
    let _ ← FreeSys.call (PolyOp.release (.fd j.childFd)).toSys hIo
    let now ← readClockSecFree
    let dt := if now >= j.startS then now - j.startS else 0
    let rc := match cr.status with | .exited c => c | .signaled s => 128 + s
    return some (rc, dt)
  | _ => return none

private def sweepLiveListFree :
    List LiveSubJob → FreeSys CoreCaps (List LiveSubJob × List (LiveSubJob × Nat × Nat))
  | [] => return ([], [])
  | j :: rest => do
    match ← tryReapNonBlockFree j with
    | some (rc, dt) =>
      let (still, doneRest) ← sweepLiveListFree rest
      return (still, (j, rc, dt) :: doneRest)
    | none =>
      let (still, doneRest) ← sweepLiveListFree rest
      return (j :: still, doneRest)

private def abortLiveListFree : List LiveSubJob → FreeSys CoreCaps Unit
  | [] => return ()
  | j :: rest => do
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild j.childFd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap j.childFd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd j.childFd)).toSys hIo
    abortLiveListFree rest

/- ## 4. Composite Single-Task Commands (`pkg-eval` & `finish`) -/

private def runPkgEvalTaskMachine (ws iid : Bytes) :=
  (loadTaskStateMachine ws iid).bind fun st0 =>
  (packageTaskMachine ws iid).bind fun pRes =>
    eitherMachine <|
      match pRes with
      | .error pe =>
        .inl <|
          (saveTaskStateMachine ws { st0 with status := b "FAILED", errorCode := sanitizeSingleLine pe }).map fun _ =>
            (Except.error (b "PKG_FAILED: " ++ pe) : Except Bytes Bytes)
      | .ok _ =>
        .inr <| evalTaskMachine ws iid

private def runFinishTaskMachine (ws iid : Bytes) (keepImage : Bool) :=
  (runPkgEvalTaskMachine ws iid).bind fun eRes =>
    (publishTaskMachine ws iid (!keepImage)).map fun pubRes =>
      (match eRes, pubRes with
      | .ok em, .ok pm => Except.ok (em ++ b " | " ++ pm)
      | .error ee, _   => Except.error ee
      | .ok em, .error pe => Except.ok (em ++ b " | PUB_WARN: " ++ pe) : Except Bytes Bytes)

/- ## 5. Filter Queue Against Already-Persisted State (`DONE` / `DEFERRED` / `STAGED`) -/

private def partitionQueueByStateMachine (ws : Bytes) (items : List QueueItem) :=
  PosixMachine.loop (items, ([] : List QueueItem), ([] : List QueueItem), (0 : Nat))
    fun (rem, pendingAcc, stagedAcc, skippedDone) =>
      PosixMachine.doneOr (A := (List QueueItem × List QueueItem × List QueueItem × Nat) ⊕
                                (List QueueItem × List QueueItem × Nat)) <|
        match rem with
        | [] => .inl (.inr (pendingAcc.reverse, stagedAcc.reverse, skippedDone))
        | it :: rest =>
          .inr <|
            (loadTaskStateMachine ws it.iid).map fun st =>
              if st.status == b "DONE" || st.status == b "DEFERRED" then
                .inl (rest, pendingAcc, stagedAcc, skippedDone + 1)
              else if st.status == b "STAGED" then
                .inl (rest, pendingAcc, it :: stagedAcc, skippedDone)
              else
                .inl (rest, it :: pendingAcc, stagedAcc, skippedDone)

/- ## 6. Decoupled 4-Stage Bounded Async Pipeline Loop (`run`: Pull | Solve | Parallel Eval | Serial Publish) -/

structure PipeState where
  pending          : List QueueItem := []
  pulling?         : Option LiveSubJob := none
  staged           : List QueueItem := []
  solving          : List LiveSubJob := []
  evalQueue        : List QueueItem := []
  evaluating       : List LiveSubJob := []
  publishQueue     : List QueueItem := []
  publishing?      : Option LiveSubJob := none
  consecPullFails  : Nat := 0
  consecInfraFails : Nat := 0
  doneCount        : Nat := 0
  failCount        : Nat := 0
  lowMemTicks      : Nat := 0
  stopped          : Bool := false
  stopReason       : Bytes := []
  deriving Repr, Inhabited

private def usedSlots (xs : List LiveSubJob) : Nat :=
  xs.foldl (fun acc j => acc + j.item.slots) 0

private def takeNextFitting (avail : Nat) : List QueueItem → Option (QueueItem × List QueueItem)
  | [] => none
  | it :: rest =>
    if it.slots <= avail then some (it, rest)
    else
      match takeNextFitting avail rest with
      | some (picked, rem) => some (picked, it :: rem)
      | none => none

private def formatLiveDashboard (ps : PipeState) (opts : RunOpts) (nowS diskMB memMB : Nat) : Bytes :=
  let pullLine :=
    match ps.pulling? with
    | some j => j.item.iid ++ b " (" ++ natToBytes (if nowS >= j.startS then nowS - j.startS else 0) ++ b "s)"
    | none   => b "(idle)"
  let pubLine :=
    match ps.publishing? with
    | some j => j.item.iid ++ b " (" ++ natToBytes (if nowS >= j.startS then nowS - j.startS else 0) ++ b "s)"
    | none   => b "(idle)"
  let solveLines :=
    ps.solving.map fun j =>
      let dt := if nowS >= j.startS then nowS - j.startS else 0
      b "  - " ++ j.item.iid ++ b " (T" ++ natToBytes j.item.tier ++
      b ", slots=" ++ natToBytes j.item.slots ++ b ", elapsed=" ++ natToBytes dt ++ b "s)"
  let evalLines :=
    ps.evaluating.map fun j =>
      let dt := if nowS >= j.startS then nowS - j.startS else 0
      b "  - " ++ j.item.iid ++ b " (T" ++ natToBytes j.item.tier ++ b ", elapsed=" ++ natToBytes dt ++ b "s)"
  let stagedIds := ps.staged.map (·.iid)
  let evalQIds := ps.evalQueue.map (·.iid)
  let pubQIds := ps.publishQueue.map (·.iid)
  b "=== PROGRAMBENCH 4-STAGE PIPELINE STATUS (PARALLEL EVAL + SERIAL PUBLISH) ===\n" ++
  b "solveSlots=" ++ natToBytes (usedSlots ps.solving) ++ b "/" ++ natToBytes opts.maxSlots ++
  b " evalSlots=" ++ natToBytes ps.evaluating.length ++ b "/" ++ natToBytes opts.evalSlots ++
  b " done=" ++ natToBytes ps.doneCount ++
  b " failed=" ++ natToBytes ps.failCount ++
  b " pending=" ++ natToBytes ps.pending.length ++
  b " consecPullFails=" ++ natToBytes ps.consecPullFails ++
  b " consecInfraFails=" ++ natToBytes ps.consecInfraFails ++ [10] ++
  b "diskFreeMB=" ++ natToBytes diskMB ++
  b " memAvailMB=" ++ natToBytes memMB ++
  b " stopped=" ++ (if ps.stopped then b "true (" ++ ps.stopReason ++ b ")" else b "false") ++ [10] ++
  b "pulling: " ++ pullLine ++ [10] ++
  b "staged (" ++ natToBytes ps.staged.length ++ b "): " ++ joinComma stagedIds ++ [10] ++
  b "solving (" ++ natToBytes ps.solving.length ++ b "):\n" ++
  (if solveLines.isEmpty then b "  (none)\n" else joinLines solveLines ++ [10]) ++
  b "evaluating (" ++ natToBytes ps.evaluating.length ++ b "):\n" ++
  (if evalLines.isEmpty then b "  (none)\n" else joinLines evalLines ++ [10]) ++
  b "evalQueue (" ++ natToBytes ps.evalQueue.length ++ b "): " ++ joinComma evalQIds ++ [10] ++
  b "publishing: " ++ pubLine ++ [10] ++
  b "publishQueue (" ++ natToBytes ps.publishQueue.length ++ b "): " ++ joinComma pubQIds ++ [10]

private def recordSolveDoneStatesMachine (ws : Bytes) (finished : List (LiveSubJob × Nat × Nat)) :=
  PosixMachine.loop finished fun rem =>
    PosixMachine.doneOr (A := List (LiveSubJob × Nat × Nat) ⊕ Unit) <|
      match rem with
      | [] => .inl (.inr ())
      | (j, rc, dt) :: rest =>
        .inr <|
          (loadTaskStateMachine ws j.item.iid).bind fun st =>
            let st1 : TaskState := {
              st with
              tier     := j.item.tier
              status   := if rc == 0 then b "SOLVED" else b "SOLVE_EXIT_" ++ natToBytes rc
              solveSec := dt
            }
            (saveTaskStateMachine ws st1).map fun _ => .inl rest

private def buildPollFds (ps : PipeState) : List PollReq :=
  let p1 := match ps.pulling? with | some j => [{ fd := j.childFd, events := 1 }] | none => []
  let p2 := ps.solving.map fun j => { fd := j.childFd, events := 1 }
  let p3 := ps.evaluating.map fun j => { fd := j.childFd, events := 1 }
  let p4 := match ps.publishing? with | some j => [{ fd := j.childFd, events := 1 }] | none => []
  p1 ++ p2 ++ p3 ++ p4

private def capNewTasks (limit : Nat) (staged pend : List QueueItem) : List QueueItem × List QueueItem :=
  if limit == 0 then (staged, pend)
  else
    let stKeep := staged.take limit
    let remBudget := if limit >= stKeep.length then limit - stKeep.length else 0
    (stKeep, pend.take remBudget)

private def runPipelineMachine (ws driverBin : Bytes) (opts : RunOpts) :=
  let qPath := joinPath (benchPubDir ws) (b "queue.tsv")
  let dashPath := joinPath (runRootDir ws) (b "live_status.txt")
  (PosixMachine.ofFree (mkdirIfMissingFree (runRootDir ws))).bind fun _ =>
  (readFileBytesMachine qPath).bind fun qRes =>
    eitherMachine <|
      match qRes with
      | .error _ => .inl ((writeErr (b "MISSING_QUEUE_TSV: " ++ qPath ++ [10])).map fun () => (2 : UInt32))
      | .ok qRaw =>
        let allItems := parseQueueTsv qRaw
        let filtered0 := allItems.filter fun it =>
          if !opts.onlyIid.isEmpty then it.iid == opts.onlyIid
          else it.tier >= opts.minTier && it.tier <= opts.maxTier
        let oversizedCount := (filtered0.filter fun it => !admitItemSlot opts.maxSlots it.slots).length
        let admissible := filtered0.filter fun it => admitItemSlot opts.maxSlots it.slots
        let filtered := if opts.maxTasks > 0 then admissible.take opts.maxTasks else admissible
        .inr <|
          (partitionQueueByStateMachine ws filtered).bind fun (pendRaw, stagedRaw, alreadyDone) =>
            let (staged0, pend0) := capNewTasks opts.maxNewTasks stagedRaw pendRaw
            let initBanner :=
              b "=== ProgramBench Driver START === matched=" ++ natToBytes filtered.length ++
              b " pending=" ++ natToBytes pend0.length ++
              b " alreadyStaged=" ++ natToBytes staged0.length ++
              b " alreadyDone=" ++ natToBytes alreadyDone ++
              (if oversizedCount > 0 then b " skippedOversized=" ++ natToBytes oversizedCount else b "") ++
              b " slots=" ++ natToBytes opts.maxSlots ++
              b " evalSlots=" ++ natToBytes opts.evalSlots ++
              b " tiers=" ++ natToBytes opts.minTier ++ b ".." ++ natToBytes opts.maxTier ++ [10]
            let ps0 : PipeState := {
              pending   := pend0
              staged    := staged0
              doneCount := alreadyDone
            }
            (writeOut initBanner).bind fun () =>
            (PosixMachine.loop ps0 fun ps =>
              -- Step A: Reap finished Stage 1 / Stage 2 / Stage 3 (eval) / Stage 4 (publish) children
              (PosixMachine.ofFree (A := PipeState × List (LiveSubJob × Nat × Nat) × Bytes) do
                let mut cur := ps
                let mut logMsg : Bytes := []
                -- A1. Stage 1 (pulling)
                match cur.pulling? with
                | none => pure ()
                | some pj =>
                  match ← tryReapNonBlockFree pj with
                  | none => pure ()
                  | some (rc, dt) =>
                    cur := { cur with pulling? := none }
                    if rc == 0 then
                      cur := { cur with staged := cur.staged ++ [pj.item], consecPullFails := 0 }
                      logMsg := logMsg ++ b "[STAGE_OK] " ++ pj.item.iid ++ b " (" ++ natToBytes dt ++ b "s)\n"
                    else
                      let cf := cur.consecPullFails + 1
                      cur := { cur with consecPullFails := cf, failCount := cur.failCount + 1 }
                      logMsg := logMsg ++ b "[STAGE_FAIL] " ++ pj.item.iid ++ b " rc=" ++ natToBytes rc ++ b " consec=" ++ natToBytes cf ++ [10]
                      if cf >= 3 then
                        triggerStopFree ws (b "CIRCUIT_BREAKER: CONSECUTIVE_PULL_FAILURES")
                -- A2. Stage 2 (solving) -> evalQueue
                let (stillSolving, doneSolving) ← sweepLiveListFree cur.solving
                cur := { cur with solving := stillSolving }
                for (sj, rc, dt) in doneSolving do
                  cur := { cur with evalQueue := cur.evalQueue ++ [sj.item] }
                  logMsg := logMsg ++ b "[SOLVE_DONE] " ++ sj.item.iid ++ b " rc=" ++ natToBytes rc ++ b " (" ++ natToBytes dt ++ b "s) -> evalQueue\n"
                -- A3. Stage 3 (parallel package + eval) -> publishQueue
                let (stillEval, doneEval) ← sweepLiveListFree cur.evaluating
                cur := { cur with evaluating := stillEval }
                for (ej, rc, dt) in doneEval do
                  cur := { cur with publishQueue := cur.publishQueue ++ [ej.item] }
                  if rc == 0 then
                    cur := { cur with consecInfraFails := 0 }
                    logMsg := logMsg ++ b "[EVAL_DONE] " ++ ej.item.iid ++ b " (" ++ natToBytes dt ++ b "s) -> publishQueue\n"
                  else
                    let cf := cur.consecInfraFails + 1
                    cur := { cur with consecInfraFails := cf }
                    logMsg := logMsg ++ b "[EVAL_FAIL] " ++ ej.item.iid ++ b " rc=" ++ natToBytes rc ++ b " (" ++ natToBytes dt ++ b "s) consec=" ++ natToBytes cf ++ b " -> publishQueue\n"
                    if ej.item.tier == 0 then
                      triggerStopFree ws (b "CIRCUIT_BREAKER: TIER0_INFRA_FAILURE:" ++ ej.item.iid)
                    else if cf >= 3 then
                      triggerStopFree ws (b "CIRCUIT_BREAKER: CONSECUTIVE_INFRA_FAILURES")
                -- A4. Stage 4 (strictly serial publish: logs + git commit/push + docker rmi)
                match cur.publishing? with
                | none => pure ()
                | some pubJ =>
                  match ← tryReapNonBlockFree pubJ with
                  | none => pure ()
                  | some (rc, dt) =>
                    cur := { cur with publishing? := none }
                    if rc == 0 then
                      cur := { cur with doneCount := cur.doneCount + 1 }
                      logMsg := logMsg ++ b "[PUBLISHED] " ++ pubJ.item.iid ++ b " (" ++ natToBytes dt ++ b "s)\n"
                    else
                      cur := { cur with failCount := cur.failCount + 1 }
                      logMsg := logMsg ++ b "[PUBLISH_FAIL] " ++ pubJ.item.iid ++ b " rc=" ++ natToBytes rc ++ b " (" ++ natToBytes dt ++ b "s)\n"
                return (cur, doneSolving, logMsg)
              ).bind fun (ps1, doneSolving, reapLog) =>
                (PosixMachine.doneOr (A := Unit) <|
                  if doneSolving.isEmpty then .inl ()
                  else .inr (recordSolveDoneStatesMachine ws doneSolving)
                ).bind fun () =>
                (PosixMachine.doneOr (A := Unit) <|
                  if reapLog.isEmpty then .inl () else .inr (writeOut reapLog)
                ).bind fun () =>
                -- Step B: Health check + dispatch new work (always drains evalQueue & publishQueue even when stopped!)
                (PosixMachine.ofFree (A := PipeState × Nat × Nat × Nat × Bytes) do
                  let mut cur := ps1
                  let mut spawnLog : Bytes := []
                  let nowS ← readClockSecFree
                  let diskMB ← readDiskFreeMBFree ws
                  let memMB ← readMemAvailMBFree
                  match ← readStopReasonFree ws with
                  | some r =>
                    if !cur.stopped then
                      spawnLog := spawnLog ++ b "[STOP_DETECTED] " ++ r ++ [10]
                    cur := { cur with stopped := true, stopReason := r }
                    if containsSubstr (b "KILL_ACTIVE") r then
                      abortLiveListFree cur.solving
                      cur := { cur with solving := [] }
                  | none =>
                    if diskMB < 2500 then
                      let r := b "CIRCUIT_BREAKER: LOW_DISK_MB=" ++ natToBytes diskMB
                      triggerStopFree ws r
                      cur := { cur with stopped := true, stopReason := r }
                      spawnLog := spawnLog ++ b "[STOP_TRIGGERED] " ++ r ++ [10]
                    else if memMB < 4096 then
                      let r := b "CIRCUIT_BREAKER: LOW_MEM_MB=" ++ natToBytes memMB ++ b " KILL_ACTIVE"
                      triggerStopFree ws r
                      abortLiveListFree cur.solving
                      cur := { cur with stopped := true, stopReason := r, solving := [] }
                      spawnLog := spawnLog ++ b "[STOP_TRIGGERED_AND_ABORTED] " ++ r ++ [10]
                  -- B1. Strictly serial Stage 4 publish (`ProtocolSpec.canStartPublish`, zero `.git/index.lock` race!)
                  if canStartPublish cur.publishing?.isSome (!cur.publishQueue.isEmpty) then
                    match cur.publishQueue with
                    | pi :: restPub =>
                      match ← spawnPublishChildFree ws driverBin opts.keepImage pi with
                      | .ok pj =>
                        cur := { cur with publishing? := some pj, publishQueue := restPub }
                        spawnLog := spawnLog ++ b "[PUBLISH_START] " ++ pi.iid ++ [10]
                      | .error e =>
                        cur := { cur with publishQueue := restPub, failCount := cur.failCount + 1 }
                        spawnLog := spawnLog ++ b "[PUBLISH_SPAWN_ERR] " ++ pi.iid ++ b " " ++ e ++ [10]
                    | [] => pure ()
                  -- B2. Parallel Stage 3 package+eval (`ProtocolSpec.admitEvalSlot`, up to `opts.evalSlots`)
                  let mut evalDispatchSteps : Nat := 0
                  while evalDispatchSteps < opts.evalSlots &&
                        admitEvalSlot opts.evalSlots cur.evaluating.length (!cur.evalQueue.isEmpty) do
                    evalDispatchSteps := evalDispatchSteps + 1
                    match cur.evalQueue with
                    | ei :: restE =>
                      match ← spawnPkgEvalChildFree ws driverBin ei with
                      | .ok ej =>
                        cur := { cur with evaluating := cur.evaluating ++ [ej], evalQueue := restE }
                        spawnLog := spawnLog ++ b "[EVAL_START] " ++ ei.iid ++
                          b " (evalSlots=" ++ natToBytes cur.evaluating.length ++ b "/" ++ natToBytes opts.evalSlots ++ b ")\n"
                      | .error e =>
                        cur := { cur with evalQueue := restE, failCount := cur.failCount + 1 }
                        spawnLog := spawnLog ++ b "[EVAL_SPAWN_ERR] " ++ ei.iid ++ b " " ++ e ++ [10]
                    | [] => break
                  -- B3. Stage 1 prefetch (single-lane, window <= 2) when not stopped
                  if !cur.stopped && cur.pulling?.isNone && cur.staged.length < 2 then
                    match cur.pending with
                    | pi :: restP =>
                      match ← spawnStageChildFree ws driverBin pi with
                      | .ok pj =>
                        cur := { cur with pulling? := some pj, pending := restP }
                        spawnLog := spawnLog ++ b "[STAGE_START] " ++ pi.iid ++ b " (T" ++ natToBytes pi.tier ++ b ")\n"
                      | .error e =>
                        cur := { cur with pending := restP, consecPullFails := cur.consecPullFails + 1 }
                        spawnLog := spawnLog ++ b "[STAGE_SPAWN_ERR] " ++ pi.iid ++ b " " ++ e ++ [10]
                    | [] => pure ()
                  -- B4. Stage 2 weighted solve pool when not stopped and RAM >= 4096 MB
                  if !cur.stopped && memMB >= 4096 then
                    let avail := if opts.maxSlots >= usedSlots cur.solving then opts.maxSlots - usedSlots cur.solving else 0
                    if avail > 0 then
                      match takeNextFitting avail cur.staged with
                      | some (si, restStaged) =>
                        match ← spawnSolveChildFree ws opts si with
                        | .ok sj =>
                          cur := { cur with solving := cur.solving ++ [sj], staged := restStaged }
                          spawnLog := spawnLog ++ b "[SOLVE_START] " ++ si.iid ++
                            b " (T" ++ natToBytes si.tier ++ b ", slots=" ++ natToBytes (usedSlots cur.solving) ++
                            b "/" ++ natToBytes opts.maxSlots ++ b ")\n"
                        | .error e =>
                          cur := { cur with staged := restStaged, failCount := cur.failCount + 1 }
                          spawnLog := spawnLog ++ b "[SOLVE_SPAWN_ERR] " ++ si.iid ++ b " " ++ e ++ [10]
                      | none => pure ()
                  return (cur, nowS, diskMB, memMB, spawnLog)
                ).bind fun (ps2, nowS, diskMB, memMB, spawnLog) =>
                  (PosixMachine.doneOr (A := Unit) <|
                    if spawnLog.isEmpty then .inl () else .inr (writeOut spawnLog)
                  ).bind fun () =>
                  let dash := formatLiveDashboard ps2 opts nowS diskMB memMB
                  (writeFileAtomicMachine dashPath dash).bind fun _ =>
                    let allIdle :=
                      ps2.pulling?.isNone && ps2.solving.isEmpty &&
                      ps2.evaluating.isEmpty && ps2.evalQueue.isEmpty &&
                      ps2.publishing?.isNone && ps2.publishQueue.isEmpty
                    let noMoreWork :=
                      ps2.stopped || (ps2.pending.isEmpty && ps2.staged.isEmpty)
                    let reqs := buildPollFds ps2
                    let lowMem := memMB < 4096
                    PosixMachine.doneOr (A := PipeState ⊕ PipeState) <|
                      match classifyDriverLoop allIdle noMoreWork (!reqs.isEmpty) lowMem ps2.lowMemTicks 60 with
                      | .done => .inl (.inr ps2)
                      | .lowMemAbort =>
                        .inl (.inr { ps2 with stopped := true, stopReason := b "CIRCUIT_BREAKER: SUSTAINED_LOW_MEM" })
                      | .pollActive =>
                        .inr <|
                          PosixMachine.ofFree (A := PipeState ⊕ PipeState) do
                            let _ ← FreeSys.call (PolyOp.await (.poll reqs (some 5000) false)).toSys hIo
                            return .inl { ps2 with lowMemTicks := 0 }
                      | .lowMemWait =>
                        .inr <|
                          PosixMachine.ofFree (A := PipeState ⊕ PipeState) do
                            let _ ← FreeSys.call (PolyOp.await (.sleep 1000000000)).toSys hClock
                            let nextTicks := if lowMem then ps2.lowMemTicks + 1 else 0
                            return .inl { ps2 with lowMemTicks := nextTicks }
            ).bind fun psEnd =>
              let summary :=
                b "=== ProgramBench Driver END === done=" ++ natToBytes psEnd.doneCount ++
                b " failed=" ++ natToBytes psEnd.failCount ++
                (if psEnd.stopped then b " STOPPED=" ++ psEnd.stopReason else b " COMPLETED") ++ [10]
              (writeOut summary).map fun () =>
                if psEnd.stopped then (4 : UInt32) else (0 : UInt32)

/- ## 7. CLI Dispatch -/

private def printOutcome (r : Except Bytes Bytes) :=
  match r with
  | .ok msg  => (writeOut (msg ++ [10])).map fun () => (0 : UInt32)
  | .error e => (writeErr (e ++ [10])).map fun () => (1 : UInt32)

private def usageMsg : Bytes := b <| String.intercalate "\n" [
  "Usage: lojita-pb-driver <cmd> [args...]",
  "Commands:",
  "  stage    <iid> [tier]         Pull image + sync blobs + extract ref/docs + generate prompt",
  "  package  <iid>                Auto-generate compile.sh + src/Main.lean + submission.tar.gz",
  "  eval     <iid>                Run programbench eval (-b 4, dynamic timeout + leak sweep)",
  "  pkg-eval <iid>                Run package -> eval without touching git/summary (parallel-safe)",
  "  publish  <iid> [--keep-image] Append results.jsonl, push full logs to github, reclaim image",
  "  finish   <iid> [--keep-image] Run pkg-eval -> publish sequentially",
  "  run      [--min-tier N] [--max-tier N] [--slots N] [--eval-slots E] [--max-tasks K] [--max-new-tasks K] [--only IID] [--closure H] [--backend B] [--model M] [--keep-image]",
  ""
]

private def parseStageArgs : List Bytes → Option (Bytes × Nat)
  | [iid] => some (iid, 1)
  | [iid, tierB] => some (iid, (LojitaSys.Chassis.JsonRpc.parseNatBytes tierB).getD 1)
  | _ => none

private def parsePubArgs : List Bytes → Option (Bytes × Bool)
  | [iid] => some (iid, false)
  | [iid, fl] => some (iid, fl == b "--keep-image")
  | _ => none

def app :=
  (PosixMachine.ofFree (A := Bytes × Bytes × List Bytes) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cwdRes with | .ok p => p | _ => b "."
    let a0Res : Ret Bytes ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
    let selfBin := match a0Res with | .ok p => resolveAbs cwd p | _ => joinPath cwd (b ".lojita/lojita-pb-driver")
    let argsRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match argsRes with | .ok xs => xs | _ => []
    return (cwd, selfBin, args)
  ).bind fun (ws, selfBin, args) =>
    eitherMachine <|
      match args with
      | cmd :: rest =>
        if cmd == b "stage" then
          match parseStageArgs rest with
          | some (iid, t) => .inl <| eitherMachine <| .inl <| (stageTaskMachine ws iid t).bind printOutcome
          | none => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "package" then
          match rest with
          | [iid] => .inl <| eitherMachine <| .inr <| eitherMachine <| .inl <| (packageTaskMachine ws iid).bind printOutcome
          | _ => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "eval" then
          match rest with
          | [iid] => .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <| (evalTaskMachine ws iid).bind printOutcome
          | _ => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "pkg-eval" then
          match rest with
          | [iid] => .inl <| eitherMachine <| .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (runPkgEvalTaskMachine ws iid).bind printOutcome
          | _ => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "publish" then
          match parsePubArgs rest with
          | some (iid, keepImg) => .inr <| eitherMachine <| .inl <| eitherMachine <| .inl <| (publishTaskMachine ws iid (!keepImg)).bind printOutcome
          | none => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "finish" then
          match parsePubArgs rest with
          | some (iid, keepImg) => .inr <| eitherMachine <| .inl <| eitherMachine <| .inr <| (runFinishTaskMachine ws iid keepImg).bind printOutcome
          | none => .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <| (writeErr usageMsg).map fun () => (2 : UInt32)
        else if cmd == b "run" then
          .inr <| eitherMachine <| .inr <| eitherMachine <| .inl <|
            runPipelineMachine ws selfBin (parseRunOptsAux {} rest)
        else
          .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
            (writeErr usageMsg).map fun () => (2 : UInt32)
      | [] =>
        .inr <| eitherMachine <| .inr <| eitherMachine <| .inr <|
          (writeErr usageMsg).map fun () => (2 : UInt32)

end LojitaSys.ProgramBench.DriverMain
