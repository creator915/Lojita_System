import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Coalg
import Ownership.Spec

namespace LojitaSys.Chassis.ProtocolSpec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec

inductive ProcLayer where
  | driver | orchMcp | adapter | childMcp | leafSrv
  deriving Repr, DecidableEq, Inhabited

def ProcLayer.rank : ProcLayer → Nat
  | .driver => 4 | .orchMcp => 3 | .adapter => 2 | .childMcp => 1 | .leafSrv => 0

def WaitEdge (u v : ProcLayer) : Prop := v.rank < u.rank

inductive ProtoColor where
  | hostReady | srvDormant | srvAwake | srvBroken | workerLive | pipeDuplex | reclaimed | uncovered
  deriving Repr, DecidableEq, Inhabited

def ProtoColor.isCovered : ProtoColor → Bool
  | .uncovered => false
  | _          => true

inductive ProtoOp where
  | wakeSrv | reapSrvExit | breakSrv | reapWorker | duplexBounded | abortAll
  deriving Repr, DecidableEq, Inhabited

def ProtoOp.edge : ProtoOp → Hyperedge.{0, 0, 0} ProtoColor ProtoColor
  | .wakeSrv       => (Boundary.ofList [.hostReady, .srvDormant, .workerLive], Boundary.ofList [.hostReady, .srvAwake, .workerLive])
  | .reapSrvExit   => (Boundary.ofList [.hostReady, .srvAwake, .workerLive],   Boundary.ofList [.hostReady, .srvDormant, .workerLive])
  | .breakSrv      => (Boundary.ofList [.hostReady, .srvDormant, .workerLive], Boundary.ofList [.hostReady, .srvBroken, .workerLive])
  | .reapWorker    => (Boundary.pair .hostReady .workerLive,                   Boundary.pair .hostReady .reclaimed)
  | .duplexBounded => (Boundary.pair .hostReady .pipeDuplex,                   Boundary.pair .hostReady .reclaimed)
  | .abortAll      => (Boundary.ofList [.hostReady, .srvAwake, .workerLive],   Boundary.unit .reclaimed)

abbrev OrchProtoTree : ColorTree.{0, 0} := ColorTree.mono ProtoColor _root_.id
def OrchProtoBase : ColoredPolycategory.{0, 0} OrchProtoTree :=
  ColoredPolycategory.ofType ProtoColor ProtoOp ProtoOp.edge

abbrev SafeBoolTree : ColorTree.{0, 0} := ColorTree.mono Bool _root_.id
def projSafe : ColorMap.{0, 0} OrchProtoTree SafeBoolTree :=
  .color ProtoColor.isCovered (fun c => .point c c.isCovered)

def orchProtoPro : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk ProtoOp (fun op => .base op.edge)

inductive PortShape where
  | empty | unit | pair | ofLen (n : Nat)
  deriving Repr, DecidableEq, Inhabited

def PortShape.Idx : PortShape → Type
  | .empty => PEmpty | .unit => PUnit | .pair => ULift.{0} Bool | .ofLen n => ULift.{0} (Fin n)

def safeWaitPro : Proarrow.{0, 0} SafeBoolTree SafeBoolTree :=
  .mk (PortShape × PortShape) (fun ⟨a, b⟩ => .base (⟨a.Idx, fun _ => true⟩, ⟨b.Idx, fun _ => true⟩))

inductive SrvPhase where
  | dormant | awake (startedMs : Nat) | backoff (untilMs : Nat) | broken
  deriving Repr, DecidableEq, Inhabited

structure SrvSupervisor where
  phase           : SrvPhase := .dormant
  consecWakeFails : Nat      := 0
  rapidCrashes    : Nat      := 0
  maxFailures     : Nat      := 5
  rapidWindowMs   : Nat      := 120
  backoffStepMs   : Nat      := 200
  deriving Repr, DecidableEq, Inhabited

def stepSrvWake (sup : SrvSupervisor) (nowMs : Nat) (ok : Bool) : SrvSupervisor × Bool :=
  if ok then
    ({ sup with phase := .awake nowMs, consecWakeFails := 0 }, false)
  else
    let nf := sup.consecWakeFails + 1
    if nf >= sup.maxFailures then
      ({ sup with phase := .broken, consecWakeFails := nf }, true)
    else
      ({ sup with phase := .backoff (nowMs + sup.backoffStepMs * nf), consecWakeFails := nf }, false)

def stepSrvExit (sup : SrvSupervisor) (nowMs : Nat) : SrvSupervisor × Bool :=
  match sup.phase with
  | .awake t0 =>
    let rapid := nowMs < t0 + sup.rapidWindowMs
    if rapid then
      let nc := sup.rapidCrashes + 1
      if nc >= sup.maxFailures then
        ({ sup with phase := .broken, rapidCrashes := nc }, true)
      else
        ({ sup with phase := .backoff (nowMs + sup.backoffStepMs * nc), rapidCrashes := nc }, false)
    else
      ({ sup with phase := .dormant, consecWakeFails := 0, rapidCrashes := 0 }, false)
  | .broken => (sup, false)
  | _ => ({ sup with phase := .dormant }, false)

def stepSrvBackoffTick (sup : SrvSupervisor) (nowMs : Nat) : SrvSupervisor :=
  match sup.phase with
  | .backoff untilMs => if nowMs >= untilMs then { sup with phase := .dormant } else sup
  | _ => sup

inductive PollTarget where
  | ckptListen | ckptChild | workerIpc (idx : Nat) | workerChild (idx : Nat)
  deriving Repr, DecidableEq, Inhabited

structure OrchPollPlan where
  targets    : List PollTarget
  timeoutMs? : Option Nat
  deriving Repr, DecidableEq, Inhabited

def minOptNat : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def workerPollTargetsAux (idx : Nat) : List Bool → List PollTarget
  | [] => []
  | ipcOpen :: rest =>
    (if ipcOpen then [.workerIpc idx, .workerChild idx] else [.workerChild idx]) ++
    workerPollTargetsAux (idx + 1) rest

def buildOrchPollPlan (sup? : Option SrvSupervisor) (workerIpcOpen : List Bool)
    (nowMs : Nat) (deadlineMs? : Option Nat) : OrchPollPlan :=
  let baseRem? := deadlineMs?.map (fun dl => if dl > nowMs then dl - nowMs else 0)
  let (ckptTargets, ckptTimeout?) : List PollTarget × Option Nat :=
    match sup? with
    | none => ([], none)
    | some sup =>
      match sup.phase with
      | .dormant => ([.ckptListen], none)
      | .awake _ => ([.ckptChild], none)
      | .backoff untilMs => ([], some (if untilMs > nowMs then max 1 (untilMs - nowMs) else 0))
      | .broken => ([], none)
  { targets    := ckptTargets ++ workerPollTargetsAux 0 workerIpcOpen
    timeoutMs? := minOptNat baseRem? ckptTimeout? }

def selectReadyFairAux (masks : List Nat) (n start : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | step + 1 =>
    let offset := n - (step + 1)
    let idx := (start + offset) % n
    match masks[idx]? with
    | some m => if m != 0 then some (idx, (idx + 1) % n) else selectReadyFairAux masks n start step
    | none   => selectReadyFairAux masks n start step

def selectReadyFair (cursor : Nat) (masks : List Nat) : Option (Nat × Nat) :=
  let n := masks.length
  if n == 0 then none else selectReadyFairAux masks n (cursor % n) n

structure DuplexState where
  stdinRem    : Nat  := 0
  stdinOpen   : Bool := false
  stdoutOpen  : Bool := true
  childExited : Bool := false
  deadlineMs  : Nat  := 0
  deriving Repr, DecidableEq, Inhabited

inductive DuplexAction where
  | killTimeout | finishReaped
  | pollNow (watchStdinOut watchStdoutIn watchChild : Bool) (sliceMs : Nat)
  deriving Repr, DecidableEq, Inhabited

def stepDuplexPlan (st : DuplexState) (nowMs : Nat) (maxSliceMs : Nat := 2000) : DuplexAction :=
  if st.deadlineMs > 0 && nowMs >= st.deadlineMs then .killTimeout
  else if st.childExited && !st.stdoutOpen then .finishReaped
  else
    let slice := if st.deadlineMs == 0 then maxSliceMs else max 1 (min maxSliceMs (st.deadlineMs - nowMs))
    .pollNow (st.stdinOpen && st.stdinRem > 0) st.stdoutOpen (!st.childExited) slice

def admitItemSlot (maxSlots itemSlots : Nat) : Bool :=
  decide (1 ≤ itemSlots ∧ itemSlots ≤ maxSlots)

inductive DriverLoopKind where
  | done | pollActive | lowMemWait | lowMemAbort
  deriving Repr, DecidableEq, Inhabited

def classifyDriverLoop (allIdle noMoreWork hasPollFds lowMem : Bool)
    (lowMemTicks maxLowMemTicks : Nat) : DriverLoopKind :=
  if allIdle && noMoreWork then .done
  else if hasPollFds then .pollActive
  else if lowMem && lowMemTicks >= maxLowMemTicks then .lowMemAbort
  else .lowMemWait

inductive ConcurrentSlot (s : ResSt) : Type where
  | dormant (disk : ResModel s) | awake (mem : ResModel s)
  | backoff (disk : ResModel s) (untilMs : Nat) | broken (disk : ResModel s)

def ConcurrentSlot.diskView {s : ResSt} : ConcurrentSlot s → ResModel s
  | .dormant d | .awake d | .backoff d _ | .broken d => d

def toConcurrentCoalg {s : ResSt} {sig : WireSig} (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    ServerCoalg sig.toPureSig (ConcurrentSlot s) where
  step slot q :=
    let (rep, nextSt) := c.onCall slot.diskView q
    (rep, if sleepAfter then .dormant nextSt else .awake nextSt)

/- ## Cleanroom Container Isolation Policy (Formally Enforced by Runtime) -/

inductive ProbeRole where
  | refOracle | sealedExe
  deriving Repr, DecidableEq, Inhabited

structure CleanroomDockerSpec where
  containerName   : String
  image           : String
  workDirHost     : String
  sealedExeHost?  : Option String := none
  probeInitHost?  : Option String := none
  planFileHost?   : Option String := none
  eventsFileHost? : Option String := none
  usePty          : Bool := false
  envVars         : List (String × String) := []
  targetArgs      : List String := []
  memLimit        : String := "1g"
  pidsLimit       : Nat := 128
  deriving Repr, DecidableEq, Inhabited

def cleanroomTargetExe (role : ProbeRole) : String :=
  match role with
  | .refOracle => "/workspace/executable"
  | .sealedExe => "/opt/lojita_test/executable"

def buildCleanroomDockerArgs (role : ProbeRole) (spec : CleanroomDockerSpec) : List String :=
  let base : List String := [
    "run", "--rm", "--init",
    "--name", spec.containerName,
    "--label", "lojita.ephemeral=1",
    "--network=none",
    "--read-only",
    "--cap-drop=ALL",
    "--security-opt=no-new-privileges:true",
    "--pids-limit=" ++ toString (if spec.pidsLimit == 0 then 128 else spec.pidsLimit),
    "--memory=" ++ (if spec.memLimit.isEmpty then "1g" else spec.memLimit),
    "--tmpfs", "/tmp:rw,nosuid,nodev,size=256m"
  ]
  let ioFlags : List String := if spec.usePty then ["-i", "-t"] else ["-i"]
  let maskFlags : List String :=
    match role with
    | .refOracle => ["--tmpfs", "/workspace/.git:ro,size=1m"]
    | .sealedExe => ["--tmpfs", "/workspace:ro,size=1m"]
  let workFlags : List String := ["-v", spec.workDirHost ++ ":/work:rw", "-w", "/work"]
  let exeFlags : List String :=
    match role, spec.sealedExeHost? with
    | .sealedExe, some hostExe => ["-v", hostExe ++ ":/opt/lojita_test/executable:ro"]
    | _, _ => []
  let initFlags : List String :=
    match spec.probeInitHost?, spec.planFileHost?, spec.eventsFileHost? with
    | some ini, some pl, some ev =>
      ["-v", ini ++ ":/opt/lojita_probe/init:ro",
       "-v", pl  ++ ":/opt/lojita_probe/plan.json:ro",
       "-v", ev  ++ ":/opt/lojita_probe/events.out:rw"]
    | _, _, _ => []
  let envFlags : List String :=
    spec.envVars.foldl (fun acc (k, v) => acc ++ ["-e", k ++ "=" ++ v]) []
  let cmdTail : List String :=
    match spec.probeInitHost?, spec.planFileHost?, spec.eventsFileHost? with
    | some _, some _, some _ => ["/opt/lojita_probe/init"]
    | _, _, _ => cleanroomTargetExe role :: spec.targetArgs
  base ++ ioFlags ++ maskFlags ++ workFlags ++ exeFlags ++ initFlags ++ envFlags ++ [spec.image] ++ cmdTail

def isCleanroomHardenedArgs (role : ProbeRole) (args : List String) : Bool :=
  args.contains "--network=none" &&
  args.contains "--read-only" &&
  args.contains "--cap-drop=ALL" &&
  args.contains "--security-opt=no-new-privileges:true" &&
  match role with
  | .refOracle => args.contains "/workspace/.git:ro,size=1m"
  | .sealedExe => args.contains "/workspace:ro,size=1m"

/- ## Bounded PTY Execution Planner -/

structure PtyLoopState where
  childExited  : Bool := false
  masterOpen   : Bool := true
  nextActionMs : Option Nat := none
  deadlineMs   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

inductive PtyActionPlan where
  | killTimeout | finishReaped | fireAction
  | pollWait (watchMaster watchChild : Bool) (sliceMs : Nat)
  deriving Repr, DecidableEq, Inhabited

def stepPtyPlan (st : PtyLoopState) (nowMs : Nat) (maxSliceMs : Nat := 200) : PtyActionPlan :=
  if st.deadlineMs > 0 && nowMs >= st.deadlineMs then .killTimeout
  else if st.childExited && !st.masterOpen then .finishReaped
  else
    match st.nextActionMs with
    | some actMs =>
      if !st.childExited && nowMs >= actMs then .fireAction
      else
        let remDl := if st.deadlineMs == 0 then maxSliceMs else st.deadlineMs - nowMs
        let remAct := if !st.childExited && actMs > nowMs then actMs - nowMs else maxSliceMs
        .pollWait st.masterOpen (!st.childExited) (max 1 (min maxSliceMs (min remDl remAct)))
    | none =>
      let remDl := if st.deadlineMs == 0 then maxSliceMs else st.deadlineMs - nowMs
      .pollWait st.masterOpen (!st.childExited) (max 1 (min maxSliceMs remDl))

/- ## Decoupled Parallel Eval + Strictly Serial Publish Invariant -/

def admitEvalSlot (maxEvalSlots runningEvals : Nat) (hasEvalQueue : Bool) : Bool :=
  hasEvalQueue && runningEvals < maxEvalSlots

def canStartPublish (publishingBusy hasPublishQueue : Bool) : Bool :=
  !publishingBusy && hasPublishQueue

def computeEvalTimeoutMs (branchCount branchWorkers : Nat) : Nat :=
  let bw := max 1 branchWorkers
  let waves := (max 1 branchCount + bw - 1) / bw
  let rawSec := 300 + waves * 450
  (max 1200 (min 3600 rawSec)) * 1000

end LojitaSys.Chassis.ProtocolSpec
