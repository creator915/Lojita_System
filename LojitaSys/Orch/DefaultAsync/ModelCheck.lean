import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Coalg
import LojitaSys.Orch.SafetyGate
import LojitaSys.Orch.DefaultAsync.Spec

namespace LojitaSys.Orch.DefaultAsync.ModelCheck
open LojitaCtx.Posix LojitaCtx.Oracle
open LojitaSys.Orch.SafetyGate LojitaSys.Orch.DefaultAsync.Spec

/- ## 1. Exhaustive Finite-State Safety Model Checks (`DefaultAsync`) -/

/-- Check 1: `LeafSlotPool` non-deadlock across `maxSlots ∈ [1, 2, 3, 4]` and `waitingParents ∈ [0, 1, 2, 4]`. -/
def checkLeafSlotPoolNoDeadlock : Bool :=
  [1, 2, 3, 4].all fun maxSlots =>
    [0, 1, 2, 4].all fun waitParents =>
      let drained : LeafSlotPool :=
        { maxLeafSlots := maxSlots, activeLeafJobs := 0, waitingParentCnt := waitParents }
      let full : LeafSlotPool := { drained with activeLeafJobs := maxSlots }
      drained.parentOccupiedLeafSlots == 0 &&
      drained.canAdmitLeaf 1 &&
      !(full.canAdmitLeaf 1)

/-- All `2^3 = 8` 3-job IPC-open masks. -/
def allBoolMasks3 : List (List Bool) :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].map fun b2 => [b0, b1, b2]

/-- Check 2: `mkDefaultAsyncWatchPlan` completeness on all `2^3 = 8` IPC-open masks. -/
def checkWatchPlanComplete : Bool :=
  allBoolMasks3.length == 8 &&
  allBoolMasks3.all fun mask =>
    let plan := mkDefaultAsyncWatchPlan mask
    plan.length == mask.length &&
    plan.all fun e => e.watchChildPidFd && (!e.ipcOpen || e.watchIpcFd)

/-- Check 3: `monotonicRemMs` non-increase across `EINTR` retry clock grids. -/
def checkDeadlineMonotonic : Bool :=
  let times : List Nat := [0, 5, 10, 25, 50, 100]
  let deadlines : List Nat := [0, 10, 30, 80, 120]
  times.all fun t1 =>
    times.all fun t2 =>
      deadlines.all fun dl =>
        !(t1 <= t2) || (monotonicRemMs t2 dl <= monotonicRemMs t1 dl)

/-- Run `k` stalled cognitive windows on `StallMonitor` and collect verdicts. -/
def runStallSteps (m : StallMonitor) (cnt : Nat) : Nat → StallMonitor × List StallVerdict
  | 0 => (m, [])
  | k + 1 =>
      let (m1, v) := stepStallMonitor m cnt
      let (mEnd, vs) := runStallSteps m1 cnt k
      (mEnd, v :: vs)

/-- Check 4: `stepStallMonitor` triggers `triggerRefuteProbe` then `tripCircuitBreaker` within `maxStallWindows`. -/
def checkStallBreaker : Bool :=
  [2, 3, 4].all fun maxW =>
    [0, 1, 5].all fun baseSeals =>
      let m0 : StallMonitor :=
        { lastSealCount := baseSeals, zeroGrowthWindows := 0,
          refuteProbeActive := false, maxStallWindows := maxW }
      let (mEnd, verdicts) := runStallSteps m0 baseSeals maxW
      let (mProg, vProg) := stepStallMonitor mEnd (baseSeals + 1)
      verdicts.head? == some .triggerRefuteProbe &&
      verdicts.getLast? == some .tripCircuitBreaker &&
      mEnd.refuteProbeActive == true &&
      vProg == .progressing &&
      mProg.zeroGrowthWindows == 0

/-- Check 5: `admitSpecSnap` blocks repeated refuted `snapHash`es while admitting fresh hashes. -/
def checkRefutedSnapBlocking : Bool :=
  let h1 : Bytes := [1, 2, 3]
  let h2 : Bytes := [4, 5, 6]
  let h3 : Bytes := [7, 8, 9]
  let hFresh : Bytes := [9, 9, 9]
  let refuted : RefutedSnapSet := [h1, h2, h3]
  refuted.all (fun s => !(admitSpecSnap refuted s)) &&
  admitSpecSnap refuted hFresh &&
  !(admitSpecSnap (hFresh :: refuted) hFresh)

/-- All `2^4 = 16` 4-job ready masks and the `15` non-zero masks. -/
def allBoolMasks4 : List (List Bool) :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].flatMap fun b2 =>
        [false, true].map fun b3 => [b0, b1, b2, b3]

def nonZeroMasks4 : List (List Bool) :=
  allBoolMasks4.filter (fun m => m.any _root_.id)

/-- Check 6: `rrSelectReady` completeness & immediate cursor selection across all 15 non-zero 4-job masks. -/
def checkRrFairness : Bool :=
  nonZeroMasks4.length == 15 &&
  (rrSelectReady 0 []).isNone &&
  (rrSelectReady 2 [false, false, false, false]).isNone &&
  nonZeroMasks4.all fun mask =>
    ([0, 1, 2, 3, 4, 5].all fun cur => (rrSelectReady cur mask).isSome) &&
    ([0, 1, 2, 3].all fun j =>
      match mask[j]? with
      | some true => rrSelectReady j mask == some (j, (j + 1) % mask.length)
      | _         => true)

/-- Check 7: All 4 concrete `Atlas` patch coalgebras agree identically on `SharedCoord` across a live trace. -/
def checkPatchCoordCoherence : Bool :=
  let initPool : LeafSlotPool := { maxLeafSlots := 2, activeLeafJobs := 0, waitingParentCnt := 1 }
  let initCoord : SharedCoord :=
    (initPool, [], { remBlueprintRevs := 2, remAtlasGlueRetries := 2, remLeafAttempts := 3 })
  let trace : List AsyncOrchOp :=
    [.spawn [1], .wait 0 10 50, .abort [2], .spawn [2], .spawn [3], .harvest [3]]
  let baseEnd := (orchCoordBaseCoalg.runHistory ⟨initCoord, PUnit.unit⟩ trace).1
  let spawnEnd := (spawnPatchCoalg.runHistory ⟨initCoord, (0, [])⟩ trace).1
  let waitEnd := (waitPatchCoalg.runHistory ⟨initCoord, (0, [], {})⟩ trace).1
  let abortEnd := (abortPatchCoalg.runHistory ⟨initCoord, []⟩ trace).1
  let harvestEnd := (harvestPatchCoalg.runHistory ⟨initCoord, []⟩ trace).1
  spawnEnd == baseEnd && waitEnd == baseEnd && abortEnd == baseEnd && harvestEnd == baseEnd &&
  baseEnd.1.activeLeafJobs == 0 && !(admitSpecSnap baseEnd.2.1 [2])

/-- Combined finite-state safety model check for the `DefaultAsync` orchestrator. -/
def allOrchSafetyChecksPass : Bool :=
  checkLeafSlotPoolNoDeadlock &&
  checkWatchPlanComplete &&
  checkDeadlineMonotonic &&
  checkStallBreaker &&
  checkRefutedSnapBlocking &&
  checkRrFairness &&
  checkPatchCoordCoherence

theorem allOrchSafetyChecksPass_eq_true : allOrchSafetyChecksPass = true := rfl

end LojitaSys.Orch.DefaultAsync.ModelCheck
