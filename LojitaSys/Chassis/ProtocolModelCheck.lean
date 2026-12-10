import LojitaSys.Chassis.ProtocolSpec

namespace LojitaSys.Chassis.ProtocolModelCheck
open LojitaSys.Chassis.ProtocolSpec

/- ## 1. Exhaustive Finite BFS State-Space Explorer (Pure Closed Lean 4 for `evalFast`) -/

inductive McOutcome (S : Type) where
  | exhausted     (statesExplored : Nat)
  | budgetReached (statesExplored : Nat)
  | deadlock      (statesExplored : Nat) (witness : S)
  deriving Repr, DecidableEq, Inhabited

private def bfsExploreAux {S : Type} [DecidableEq S]
    (isTerminal : S → Bool) (nextStates : S → List S) :
    Nat → List S → List S → McOutcome S
  | _, [], visited => .exhausted visited.length
  | 0, _ :: _, visited => .budgetReached visited.length
  | fuel + 1, cur :: rest, visited =>
    if isTerminal cur then
      bfsExploreAux isTerminal nextStates fuel rest visited
    else
      let succs := nextStates cur
      if succs.isEmpty then
        .deadlock visited.length cur
      else
        let fresh := succs.filter (fun s => !(visited.contains s))
        bfsExploreAux isTerminal nextStates fuel (rest ++ fresh) (fresh ++ visited)

def runBfs {S : Type} [DecidableEq S] (maxSteps : Nat) (init : S)
    (isTerminal : S → Bool) (nextStates : S → List S) : McOutcome S :=
  bfsExploreAux isTerminal nextStates maxSteps [init] [init]

/- ## 2. Model 1: `OrchEngine` × 2 Workers × `LazyCheckpointServer` Interleaving Explorer -/

inductive WorkerPhase where
  | running (ckptsLeft : Nat)
  | blockedCkpt (ckptsLeft : Nat)
  | partialIpc
  | exited (ipcClosed : Bool)
  | reaped
  deriving Repr, DecidableEq, Inhabited

structure OrchSimState where
  nowMs      : Nat
  sup        : SrvSupervisor
  srvAlive   : Bool
  srvExited  : Bool
  listenOpen : Bool
  listenQ    : Nat
  cursor     : Nat
  w0         : WorkerPhase
  w1         : WorkerPhase
  deriving Repr, DecidableEq, Inhabited

/-- Epoch-normalize relative clock when server is dormant/broken so state space is strictly finite. -/
private def normClock (st : OrchSimState) : OrchSimState :=
  match st.sup.phase with
  | .dormant | .broken => { st with nowMs := 0 }
  | .awake t0 =>
    let rel := if st.nowMs >= t0 then min 200 (st.nowMs - t0) else 0
    { st with nowMs := rel, sup := { st.sup with phase := .awake 0 } }
  | .backoff u =>
    let rem := if u > st.nowMs then u - st.nowMs else 0
    { st with nowMs := 0, sup := { st.sup with phase := .backoff rem } }

private def workerIsLive : WorkerPhase → Bool
  | .reaped => false
  | _       => true

private def workerIpcOpen : WorkerPhase → Bool
  | .exited false => true
  | .exited true  => false
  | .reaped       => false
  | _             => true

private def workerIpcReady : WorkerPhase → Bool
  | .partialIpc  => true
  | .exited true => true
  | _            => false

private def workerChildReady : WorkerPhase → Bool
  | .exited _ => true
  | _         => false

private def orchTerminal (st : OrchSimState) : Bool :=
  !workerIsLive st.w0 && !workerIsLive st.w1

private def wakeBlockedWorkers (w : WorkerPhase) : WorkerPhase :=
  match w with
  | .blockedCkpt k => .running k
  | other          => other

private def stepWorkerEnv (idx : Nat) (w : WorkerPhase) (st : OrchSimState) : List OrchSimState :=
  let setW (w' : WorkerPhase) (s : OrchSimState) : OrchSimState :=
    normClock (if idx == 0 then { s with w0 := w' } else { s with w1 := w' })
  match w with
  | .running (k + 1) =>
    if st.listenOpen then
      [setW (.blockedCkpt k) { st with listenQ := st.listenQ + 1 }]
    else
      [setW (.running k) st]
  | .running 0 =>
    [setW .partialIpc st, setW (.exited true) st, setW (.exited false) st]
  | .partialIpc =>
    [setW (.exited true) st]
  | .blockedCkpt _ => []
  | .exited _ => []
  | .reaped => []

private def evalMaskForTarget (st : OrchSimState) : PollTarget → Nat
  | .ckptListen    => if st.listenOpen && st.listenQ > 0 then 1 else 0
  | .ckptChild     => if st.srvExited then 1 else 0
  | .workerIpc 0   => if workerIpcReady st.w0 then 1 else 0
  | .workerIpc 1   => if workerIpcReady st.w1 then 1 else 0
  | .workerChild 0 => if workerChildReady st.w0 then 1 else 0
  | .workerChild 1 => if workerChildReady st.w1 then 1 else 0
  | _              => 0

private def orchNextStates (useFixedPlan : Bool) (allowCrash : Bool) (st : OrchSimState) : List OrchSimState :=
  if orchTerminal st then []
  else
    let envW0 := stepWorkerEnv 0 st.w0 st
    let envW1 := stepWorkerEnv 1 st.w1 st
    let envSrvServe : List OrchSimState :=
      if st.srvAlive && st.listenQ > 0 then
        let st1 := { st with listenQ := st.listenQ - 1 }
        match st.w0, st.w1 with
        | .blockedCkpt _, _ => [normClock { st1 with w0 := wakeBlockedWorkers st.w0 }]
        | _, .blockedCkpt _ => [normClock { st1 with w1 := wakeBlockedWorkers st.w1 }]
        | _, _ => [normClock st1]
      else []
    let envSrvExit : List OrchSimState :=
      if st.srvAlive then
        let idleTime := normClock { st with nowMs := st.nowMs + 200, srvAlive := false, srvExited := true }
        if allowCrash then
          let crashTime := normClock { st with nowMs := st.nowMs + 10, srvAlive := false, srvExited := true }
          [idleTime, crashTime]
        else [idleTime]
      else []
    let liveWs : List (Nat × Bool) :=
      (if workerIsLive st.w0 then [(0, workerIpcOpen st.w0)] else []) ++
      (if workerIsLive st.w1 then [(1, workerIpcOpen st.w1)] else [])
    let hostMoves : List OrchSimState :=
      if useFixedPlan then
        let sup1 := stepSrvBackoffTick st.sup st.nowMs
        let plan := buildOrchPollPlan (some sup1) (liveWs.map Prod.snd) st.nowMs none
        let realTargets := plan.targets.map fun
          | .workerIpc j   => match liveWs[j]? with | some (rid, _) => .workerIpc rid | none => .workerIpc j
          | .workerChild j => match liveWs[j]? with | some (rid, _) => .workerChild rid | none => .workerChild j
          | t              => t
        let masks := realTargets.map (evalMaskForTarget st)
        match selectReadyFair st.cursor masks with
        | some (pos, nextCur) =>
          match realTargets[pos]? with
          | some .ckptListen =>
            let (supOk, closeOk) := stepSrvWake sup1 st.nowMs true
            let okSt := normClock { st with
              sup := supOk, srvAlive := true, srvExited := false,
              listenOpen := st.listenOpen && !closeOk, cursor := nextCur }
            if allowCrash then
              let (supFail, closeFail) := stepSrvWake sup1 st.nowMs false
              let failSt :=
                if closeFail then
                  normClock { st with
                    sup := supFail, srvAlive := false, srvExited := false,
                    listenOpen := false, listenQ := 0, cursor := nextCur,
                    w0 := wakeBlockedWorkers st.w0, w1 := wakeBlockedWorkers st.w1 }
                else
                  normClock { st with sup := supFail, cursor := nextCur }
              [okSt, failSt]
            else [okSt]
          | some .ckptChild =>
            let (supEx, closeEx) := stepSrvExit sup1 st.nowMs
            if closeEx then
              [normClock { st with
                sup := supEx, srvAlive := false, srvExited := false,
                listenOpen := false, listenQ := 0, cursor := nextCur,
                w0 := wakeBlockedWorkers st.w0, w1 := wakeBlockedWorkers st.w1 }]
            else
              [normClock { st with sup := supEx, srvAlive := false, srvExited := false, cursor := nextCur }]
          | some (.workerChild rid) =>
            if rid == 0 then [normClock { st with w0 := .reaped, cursor := nextCur }]
            else [normClock { st with w1 := .reaped, cursor := nextCur }]
          | some (.workerIpc rid) =>
            let w := if rid == 0 then st.w0 else st.w1
            match w with
            | .exited true =>
              if rid == 0 then [normClock { st with w0 := .reaped, cursor := nextCur }]
              else [normClock { st with w1 := .reaped, cursor := nextCur }]
            | _ => [normClock { st with cursor := nextCur }]
          | none => []
        | none =>
          match plan.timeoutMs? with
          | some dt =>
            let t' := st.nowMs + max 1 dt
            [normClock { st with nowMs := t', sup := stepSrvBackoffTick sup1 t' }]
          | none => []
      else
        -- OLD BUGGY pre-`ad2f114` logic: omits `ckptChild` when awake & ignores `workerChild`!
        let oldTargets : List PollTarget :=
          (match st.sup.phase with | .dormant => [.ckptListen] | _ => []) ++
          (liveWs.map fun (rid, _) => .workerIpc rid)
        let masks := oldTargets.map (evalMaskForTarget st)
        match selectReadyFair 0 masks with
        | some (pos, _) =>
          match oldTargets[pos]? with
          | some .ckptListen =>
            [normClock { st with sup := { st.sup with phase := .awake st.nowMs }, srvAlive := true, srvExited := false }]
          | some (.workerIpc rid) =>
            let w := if rid == 0 then st.w0 else st.w1
            match w with
            | .exited true =>
              if rid == 0 then [normClock { st with w0 := .reaped }] else [normClock { st with w1 := .reaped }]
            | _ => []
          | _ => []
        | none => []
    envW0 ++ envW1 ++ envSrvServe ++ envSrvExit ++ hostMoves

def initOrchMultiWake : OrchSimState :=
  { nowMs := 0, sup := { maxFailures := 2, rapidWindowMs := 120, backoffStepMs := 100 },
    srvAlive := false, srvExited := false, listenOpen := true, listenQ := 0,
    cursor := 0, w0 := .running 2, w1 := .reaped }

def initOrchTwoWorkers : OrchSimState :=
  { nowMs := 0, sup := { maxFailures := 2, rapidWindowMs := 120, backoffStepMs := 100 },
    srvAlive := false, srvExited := false, listenOpen := true, listenQ := 0,
    cursor := 0, w0 := .running 2, w1 := .running 1 }

def mcOrchFixedClean : McOutcome OrchSimState :=
  runBfs 4000 initOrchMultiWake orchTerminal (orchNextStates true false)

def mcOrchFixedAdversarial : McOutcome OrchSimState :=
  runBfs 12000 initOrchTwoWorkers orchTerminal (orchNextStates true true)

def mcOrchOldBuggy : McOutcome OrchSimState :=
  runBfs 4000 initOrchMultiWake orchTerminal (orchNextStates false false)

/- ## 3. Model 2: `McpLoop` / `TaskOps` Duplex Pipe Buffer-Full & Timeout-Bypass Explorer -/

structure PipeSimState where
  nowMs        : Nat
  dup          : DuplexState
  inBuf        : Nat
  outBuf       : Nat
  childWantIn  : Nat
  childWantOut : Nat
  grandchild   : Bool
  done         : Bool
  deriving Repr, DecidableEq, Inhabited

private def pipeCap : Nat := 1

private def pipeNextStates (useFixed : Bool) (st : PipeSimState) : List PipeSimState :=
  if st.done then []
  else
    let childWrite : List PipeSimState :=
      if !st.dup.childExited && st.childWantOut > 0 && st.outBuf < pipeCap then
        [{ st with childWantOut := st.childWantOut - 1, outBuf := st.outBuf + 1 }]
      else []
    let childRead : List PipeSimState :=
      if !st.dup.childExited && st.childWantOut == 0 && st.childWantIn > 0 && st.inBuf > 0 then
        [{ st with childWantIn := st.childWantIn - 1, inBuf := st.inBuf - 1 }]
      else []
    let childExit : List PipeSimState :=
      if !st.dup.childExited && st.childWantOut == 0 && st.childWantIn == 0 then
        let outStillOpen := st.grandchild || st.outBuf > 0
        [{ st with dup := { st.dup with childExited := true, stdoutOpen := outStillOpen } }]
      else []
    let hostMoves : List PipeSimState :=
      if useFixed then
        match stepDuplexPlan st.dup st.nowMs 100 with
        | .killTimeout  => [{ st with done := true }]
        | .finishReaped => [{ st with done := true }]
        | .pollNow wIn wOut _ slice =>
          let canWrite := wIn && st.inBuf < pipeCap
          let canRead  := wOut && (st.outBuf > 0 || (st.dup.childExited && !st.grandchild))
          let mWrite :=
            if canWrite then
              let rem' := st.dup.stdinRem - 1
              [{ st with
                inBuf := st.inBuf + 1,
                dup := { st.dup with stdinRem := rem', stdinOpen := rem' > 0 } }]
            else []
          let mRead :=
            if canRead then
              if st.outBuf > 0 then
                let ob' := st.outBuf - 1
                let open' := ob' > 0 || !st.dup.childExited || st.grandchild
                [{ st with outBuf := ob', dup := { st.dup with stdoutOpen := open' } }]
              else
                [{ st with dup := { st.dup with stdoutOpen := false } }]
            else []
          let mTick :=
            if mWrite.isEmpty && mRead.isEmpty then
              [{ st with nowMs := st.nowMs + slice }]
            else []
          mWrite ++ mRead ++ mTick
      else
        if st.dup.stdinRem > 0 then
          if st.inBuf < pipeCap then
            let rem' := st.dup.stdinRem - 1
            [{ st with inBuf := st.inBuf + 1, dup := { st.dup with stdinRem := rem', stdinOpen := rem' > 0 } }]
          else []
        else if st.dup.stdoutOpen then
          if st.outBuf > 0 then
            let ob' := st.outBuf - 1
            [{ st with outBuf := ob', dup := { st.dup with stdoutOpen := ob' > 0 || !st.dup.childExited || st.grandchild } }]
          else if st.dup.childExited && !st.grandchild then
            [{ st with dup := { st.dup with stdoutOpen := false } }]
          else []
        else if st.dup.childExited then
          [{ st with done := true }]
        else []
    childWrite ++ childRead ++ childExit ++ hostMoves

def initPipeMutualLock : PipeSimState :=
  { nowMs := 0,
    dup := { stdinRem := 2, stdinOpen := true, stdoutOpen := true, childExited := false, deadlineMs := 300 },
    inBuf := 0, outBuf := 0, childWantIn := 2, childWantOut := 2, grandchild := false, done := false }

def initPipeGrandchildHang : PipeSimState :=
  { nowMs := 0,
    dup := { stdinRem := 0, stdinOpen := false, stdoutOpen := true, childExited := false, deadlineMs := 300 },
    inBuf := 0, outBuf := 0, childWantIn := 0, childWantOut := 1, grandchild := true, done := false }

def mcPipeFixedMutual : McOutcome PipeSimState :=
  runBfs 2000 initPipeMutualLock (fun s => s.done) (pipeNextStates true)

def mcPipeFixedGrandchild : McOutcome PipeSimState :=
  runBfs 2000 initPipeGrandchildHang (fun s => s.done) (pipeNextStates true)

def mcPipeOldBuggyB2 : McOutcome PipeSimState :=
  runBfs 2000 initPipeMutualLock (fun s => s.done) (pipeNextStates false)

def mcPipeOldBuggyB3 : McOutcome PipeSimState :=
  runBfs 2000 initPipeGrandchildHang (fun s => s.done) (pipeNextStates false)

/- ## 4. Model 3: `AsyncJobs` `alwaysOn` CheckpointServer Crash Explorer (B4) -/

structure AsyncSimState where
  srvAlive      : Bool
  listenOpen    : Bool
  restartsLeft  : Nat
  workerBlocked : Bool
  workerDone    : Bool
  auditBlocked  : Bool
  deriving Repr, DecidableEq, Inhabited

private def asyncNextStates (useFixed : Bool) (st : AsyncSimState) : List AsyncSimState :=
  if st.workerDone && !st.auditBlocked then []
  else
    let srvCrash : List AsyncSimState :=
      if st.srvAlive then [{ st with srvAlive := false }] else []
    let workerCall : List AsyncSimState :=
      if !st.workerDone && !st.workerBlocked then
        if st.srvAlive then
          [{ st with workerDone := true }]
        else if st.listenOpen then
          [{ st with workerBlocked := true }]
        else
          -- `listenFd` closed -> immediate ECONNREFUSED, worker completes!
          [{ st with workerDone := true }]
      else []
    let hostSupervise : List AsyncSimState :=
      if useFixed then
        if !st.srvAlive && st.listenOpen then
          if st.restartsLeft > 0 then
            -- Respawn `alwaysOn` server -> unblocks queued worker/audit!
            [{ st with srvAlive := true, restartsLeft := st.restartsLeft - 1,
                       workerBlocked := false, auditBlocked := false }]
          else
            -- Circuit breaker closes `listenFd` -> unblocks queued worker/audit with ECONNREFUSED!
            [{ st with listenOpen := false, workerBlocked := false, auditBlocked := false }]
        else if st.workerBlocked && st.srvAlive then
          [{ st with workerBlocked := false }]
        else if st.auditBlocked && st.srvAlive then
          [{ st with auditBlocked := false }]
        else []
      else
        -- OLD BUGGY B4: ignores `ckptChildFd`, never respawns or closes `listenFd`, unbounded client RPC!
        []
    srvCrash ++ workerCall ++ hostSupervise

def initAsyncCrash : AsyncSimState :=
  { srvAlive := true, listenOpen := true, restartsLeft := 2,
    workerBlocked := false, workerDone := false, auditBlocked := true }

def mcAsyncFixedB4 : McOutcome AsyncSimState :=
  runBfs 1000 initAsyncCrash (fun s => s.workerDone && !s.auditBlocked) (asyncNextStates true)

def mcAsyncOldBuggyB4 : McOutcome AsyncSimState :=
  runBfs 1000 initAsyncCrash (fun s => s.workerDone && !s.auditBlocked) (asyncNextStates false)

/- ## 5. Model 4: `DriverMain` 4-Stage Pipeline Slot-Admission & Low-Mem Explorer (B5) -/

structure DriverSimState where
  maxSlots    : Nat
  stagedSlots : List Nat
  solving     : List Nat
  lowMem      : Bool
  lowMemTicks : Nat
  stopped     : Bool
  deriving Repr, DecidableEq, Inhabited

private def driverNextStates (useFixed : Bool) (st : DriverSimState) : List DriverSimState :=
  let allIdle := st.solving.isEmpty
  let noMoreWork := st.stopped || st.stagedSlots.isEmpty
  if allIdle && noMoreWork then []
  else
    let finishOne : List DriverSimState :=
      match st.solving with
      | _ :: rest => [{ st with solving := rest }]
      | [] => []
    let dispatchOrWait : List DriverSimState :=
      let used := st.solving.foldl (· + ·) 0
      let avail := st.maxSlots - used
      let fitting :=
        if !st.stopped && !st.lowMem then
          st.stagedSlots.find? (fun s => s <= avail)
        else none
      match fitting with
      | some s =>
        [{ st with stagedSlots := st.stagedSlots.erase s, solving := s :: st.solving }]
      | none =>
        if useFixed then
          match classifyDriverLoop allIdle noMoreWork (!st.solving.isEmpty) st.lowMem st.lowMemTicks 2 with
          | .done        => []
          | .pollActive  => []
          | .lowMemAbort => [{ st with stopped := true }]
          | .lowMemWait  =>
            if st.lowMem then [{ st with lowMemTicks := st.lowMemTicks + 1 }]
            else []
        else
          -- OLD BUGGY B5: no low-mem abort and oversized slot stuck forever in `staged`!
          []
    finishOne ++ dispatchOrWait

def initDriverOversized (useFixed : Bool) : DriverSimState :=
  let raw := [5, 2] -- 5 > maxSlots=4!
  let staged := if useFixed then raw.filter (admitItemSlot 4) else raw
  { maxSlots := 4, stagedSlots := staged, solving := [], lowMem := false, lowMemTicks := 0, stopped := false }

def initDriverLowMem : DriverSimState :=
  { maxSlots := 4, stagedSlots := [2], solving := [], lowMem := true, lowMemTicks := 0, stopped := false }

def mcDriverFixedOversized : McOutcome DriverSimState :=
  runBfs 500 (initDriverOversized true) (fun s => s.solving.isEmpty && (s.stopped || s.stagedSlots.isEmpty)) (driverNextStates true)

def mcDriverOldBuggyOversized : McOutcome DriverSimState :=
  runBfs 500 (initDriverOversized false) (fun s => s.solving.isEmpty && (s.stopped || s.stagedSlots.isEmpty)) (driverNextStates false)

def mcDriverFixedLowMem : McOutcome DriverSimState :=
  runBfs 500 initDriverLowMem (fun s => s.solving.isEmpty && (s.stopped || s.stagedSlots.isEmpty)) (driverNextStates true)

def mcDriverOldBuggyLowMem : McOutcome DriverSimState :=
  runBfs 500 initDriverLowMem (fun s => s.solving.isEmpty && (s.stopped || s.stagedSlots.isEmpty)) (driverNextStates false)

/- ## 6. Closed `evalFast` Master Gate Report -/

private def fmtMc {S : Type} (name : String) : McOutcome S → String
  | .exhausted n     => s!"{name}=EXHAUSTED_0_DEADLOCKS({n} states)"
  | .budgetReached n => s!"{name}=BUDGET_OK({n} states)"
  | .deadlock n _    => s!"{name}=DEADLOCK_FOUND({n} states)"

private def isExhaustedOk {S : Type} : McOutcome S → Bool
  | .exhausted _ => true
  | _            => false

private def isDeadlockFound {S : Type} : McOutcome S → Bool
  | .deadlock _ _ => true
  | _             => false

/-- Master Boolean verdict evaluated via `lojita-kerneld evalFast`:
    ALL 6 fixed models MUST reach `.exhausted` with 0 deadlocks, AND ALL 5 old buggy models MUST catch a deadlock! -/
def allModelChecksPass : Bool :=
  isExhaustedOk mcOrchFixedClean &&
  isExhaustedOk mcOrchFixedAdversarial &&
  isExhaustedOk mcPipeFixedMutual &&
  isExhaustedOk mcPipeFixedGrandchild &&
  isExhaustedOk mcAsyncFixedB4 &&
  isExhaustedOk mcDriverFixedOversized &&
  isExhaustedOk mcDriverFixedLowMem &&
  isDeadlockFound mcOrchOldBuggy &&
  isDeadlockFound mcPipeOldBuggyB2 &&
  isDeadlockFound mcPipeOldBuggyB3 &&
  isDeadlockFound mcAsyncOldBuggyB4 &&
  isDeadlockFound mcDriverOldBuggyOversized &&
  isDeadlockFound mcDriverOldBuggyLowMem

def deepModelCheckSummary : String :=
  let verdict := if allModelChecksPass then "ALL_13_MODEL_CHECKS_PASSED" else "MODEL_CHECK_FAILED"
  String.intercalate "\n" [
    verdict,
    fmtMc "FIXED_orch_multi_wake" mcOrchFixedClean,
    fmtMc "FIXED_orch_2w_adversarial" mcOrchFixedAdversarial,
    fmtMc "FIXED_pipe_mutual_cap1" mcPipeFixedMutual,
    fmtMc "FIXED_pipe_grandchild" mcPipeFixedGrandchild,
    fmtMc "FIXED_async_b4_crash" mcAsyncFixedB4,
    fmtMc "FIXED_driver_b5_slot" mcDriverFixedOversized,
    fmtMc "FIXED_driver_b5_lowmem" mcDriverFixedLowMem,
    fmtMc "OLD_BUG_ad2f114" mcOrchOldBuggy,
    fmtMc "OLD_BUG_b2_seq_pipe" mcPipeOldBuggyB2,
    fmtMc "OLD_BUG_b3_grandchild" mcPipeOldBuggyB3,
    fmtMc "OLD_BUG_b4_alwayson" mcAsyncOldBuggyB4,
    fmtMc "OLD_BUG_b5_oversized" mcDriverOldBuggyOversized,
    fmtMc "OLD_BUG_b5_lowmem" mcDriverOldBuggyLowMem
  ]

end LojitaSys.Chassis.ProtocolModelCheck
