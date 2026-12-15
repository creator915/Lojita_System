import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaKernel.Kernel
import LojitaSys.Orch.SafetyGate

namespace LojitaSys.Orch.DefaultAsync.Spec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaSys.Orch.SafetyGate

/- ## 1. Mechanism-1 `OrchBase.lift` Blueprint & Base Slot-Count Category -/

/-- Fiber boundary helpers matching `OrchBase` hyperedge arities (`3`, `4`, `2`). -/
def orchTripleFiber {sub : OrchPort → ColorTree.{0, 0}} {a b c : OrchPort}
    (va : (sub a).Obj) (vb : (sub b).Obj) (vc : (sub c).Obj) :
    Boundary.{0, 0} (FiberObj sub (tripleOrchBnd a b c)) :=
  ⟨ULift.{0} Bool ⊕ PUnit.{1}, fun
    | .inl ⟨false⟩ => ⟨.inl ⟨false⟩, va⟩
    | .inl ⟨true⟩  => ⟨.inl ⟨true⟩,  vb⟩
    | .inr .unit   => ⟨.inr .unit,   vc⟩⟩

def orchQuadFiber {sub : OrchPort → ColorTree.{0, 0}} {a b c d : OrchPort}
    (va : (sub a).Obj) (vb : (sub b).Obj) (vc : (sub c).Obj) (vd : (sub d).Obj) :
    Boundary.{0, 0} (FiberObj sub (quadOrchBnd a b c d)) :=
  ⟨ULift.{0} Bool ⊕ ULift.{0} Bool, fun
    | .inl ⟨false⟩ => ⟨.inl ⟨false⟩, va⟩
    | .inl ⟨true⟩  => ⟨.inl ⟨true⟩,  vb⟩
    | .inr ⟨false⟩ => ⟨.inr ⟨false⟩, vc⟩
    | .inr ⟨true⟩  => ⟨.inr ⟨true⟩,  vd⟩⟩

def orchPairFiber {sub : OrchPort → ColorTree.{0, 0}} {a b : OrchPort}
    (va : (sub a).Obj) (vb : (sub b).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.pair a b)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, va⟩
    | ⟨true⟩  => ⟨⟨true⟩,  vb⟩⟩

/-- Concrete 5-port fiber assignment for `DefaultAsync` over `OrchBase`. -/
def defaultAsyncSubColor : OrchPort → ColorTree.{0, 0}
  | .parentWait  => ColorTree.mono LeafSlotPool _root_.id
  | .leafSlot    => ColorTree.mono Nat _root_.id
  | .childCtrl   => ColorTree.mono (AsyncWatchEntry × StallMonitor) _root_.id
  | .ledgerPort  => ColorTree.mono (RefutedSnapSet × Lex3Rank) _root_.id
  | .harvestPort => ColorTree.mono Bytes _root_.id

/-- Genuine `LiftSpec OrchBase` lifting all 5 ports and all 5 `OrchGen` multi-arrows. -/
def defaultAsyncLiftSpec : LiftSpec.{0, 0} OrchBase where
  subColor := defaultAsyncSubColor
  objCat := fun
    | .parentWait  => ColoredPolycategory.ofType LeafSlotPool PEmpty PEmpty.elim
    | .leafSlot    => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
    | .childCtrl   => ColoredPolycategory.ofType (AsyncWatchEntry × StallMonitor) PEmpty PEmpty.elim
    | .ledgerPort  => ColoredPolycategory.ofType (RefutedSnapSet × Lex3Rank) PEmpty PEmpty.elim
    | .harvestPort => ColoredPolycategory.ofType Bytes PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .spawnGen, _ =>
        .mk (LeafSlotPool × Nat × Bool × RefutedSnapSet × Lex3Rank) fun ⟨pool, slotId, ipcOpen, refuted, rk⟩ =>
          let we : AsyncWatchEntry :=
            { jobId := slotId, ipcOpen := ipcOpen, watchChildPidFd := true, watchIpcFd := ipcOpen }
          let sm : StallMonitor := { lastSealCount := refuted.length }
          .base (orchTripleFiber pool slotId (refuted, rk),
                 orchTripleFiber { pool with activeLeafJobs := pool.activeLeafJobs + 1 } (we, sm) (refuted, rk))
    | .waitInspectGen, _ =>
        .mk (LeafSlotPool × (AsyncWatchEntry × StallMonitor) × (RefutedSnapSet × Lex3Rank) × Nat)
          fun ⟨pool, ⟨we, sm⟩, led, curSeals⟩ =>
            .base (orchTripleFiber pool (we, sm) led,
                   orchTripleFiber pool (we, (stepStallMonitor sm curSeals).1) led)
    | .waitSettleGen, _ =>
        .mk (LeafSlotPool × (AsyncWatchEntry × StallMonitor) × (RefutedSnapSet × Lex3Rank) × Bytes)
          fun ⟨pool, ⟨we, sm⟩, led, snap⟩ =>
            .base (orchTripleFiber pool (we, sm) led,
                   orchQuadFiber { pool with activeLeafJobs := pool.activeLeafJobs - 1 } we.jobId led snap)
    | .abortGen, _ =>
        .mk (LeafSlotPool × (AsyncWatchEntry × StallMonitor) × (RefutedSnapSet × Lex3Rank) × Bytes)
          fun ⟨pool, ⟨we, sm⟩, ⟨refuted, rk⟩, badSnap⟩ =>
            let led' := (badSnap :: refuted, { rk with remLeafAttempts := rk.remLeafAttempts - 1 })
            .base (orchTripleFiber pool (we, sm) (refuted, rk),
                   orchTripleFiber { pool with activeLeafJobs := pool.activeLeafJobs - 1 } we.jobId led')
    | .harvestGen, _ =>
        .mk (LeafSlotPool × (RefutedSnapSet × Lex3Rank) × Bytes) fun ⟨pool, led, snap⟩ =>
          .base (orchTripleFiber pool led snap, orchPairFiber pool led)

def defaultAsyncLiftCat : ColoredPolycategory.{0, 0} (.color OrchPort defaultAsyncSubColor) :=
  OrchBase.lift defaultAsyncLiftSpec

/-- Base slot-count blueprint over `OrchBase` tracking `(activeLeafJobs, refutedCount)`. -/
def slotCountSubColor : OrchPort → ColorTree.{0, 0}
  | .parentWait  => ColorTree.mono Nat _root_.id
  | .leafSlot    => ColorTree.mono PUnit _root_.id
  | .childCtrl   => ColorTree.mono PUnit _root_.id
  | .ledgerPort  => ColorTree.mono Nat _root_.id
  | .harvestPort => ColorTree.mono PUnit _root_.id

def slotCountLiftSpec : LiftSpec.{0, 0} OrchBase where
  subColor := slotCountSubColor
  objCat := fun
    | .parentWait  => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
    | .leafSlot    => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
    | .childCtrl   => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
    | .ledgerPort  => ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
    | .harvestPort => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .spawnGen, _ =>
        .mk (Nat × Nat) fun ⟨act, ref⟩ =>
          .base (orchTripleFiber act PUnit.unit ref, orchTripleFiber (act + 1) PUnit.unit ref)
    | .waitInspectGen, _ =>
        .mk (Nat × Nat) fun ⟨act, ref⟩ =>
          .base (orchTripleFiber act PUnit.unit ref, orchTripleFiber act PUnit.unit ref)
    | .waitSettleGen, _ =>
        .mk (Nat × Nat) fun ⟨act, ref⟩ =>
          .base (orchTripleFiber act PUnit.unit ref, orchQuadFiber (act - 1) PUnit.unit ref PUnit.unit)
    | .abortGen, _ =>
        .mk (Nat × Nat) fun ⟨act, ref⟩ =>
          .base (orchTripleFiber act PUnit.unit ref, orchTripleFiber (act - 1) PUnit.unit (ref + 1))
    | .harvestGen, _ =>
        .mk (Nat × Nat) fun ⟨act, ref⟩ =>
          .base (orchTripleFiber act ref PUnit.unit, orchPairFiber act ref)

def slotCountBaseCat : ColoredPolycategory.{0, 0} (.color OrchPort slotCountSubColor) :=
  OrchBase.lift slotCountLiftSpec

/-- Pure port-shape blueprint at depth 2 (forgetting numeric slot counts to `PUnit`). -/
def orchBlueprintSubColor : OrchPort → ColorTree.{0, 0} :=
  fun _ => ColorTree.mono PUnit _root_.id

def orchBlueprintLiftSpec : LiftSpec.{0, 0} OrchBase where
  subColor := orchBlueprintSubColor
  objCat   := fun _ => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
  L        := fun _ => PUnit
  arrowProf := fun
    | .spawnGen, _       => .mk PUnit fun _ => .base (orchTripleFiber PUnit.unit PUnit.unit PUnit.unit, orchTripleFiber PUnit.unit PUnit.unit PUnit.unit)
    | .waitInspectGen, _ => .mk PUnit fun _ => .base (orchTripleFiber PUnit.unit PUnit.unit PUnit.unit, orchTripleFiber PUnit.unit PUnit.unit PUnit.unit)
    | .waitSettleGen, _  => .mk PUnit fun _ => .base (orchTripleFiber PUnit.unit PUnit.unit PUnit.unit, orchQuadFiber PUnit.unit PUnit.unit PUnit.unit PUnit.unit)
    | .abortGen, _       => .mk PUnit fun _ => .base (orchTripleFiber PUnit.unit PUnit.unit PUnit.unit, orchTripleFiber PUnit.unit PUnit.unit PUnit.unit)
    | .harvestGen, _     => .mk PUnit fun _ => .base (orchTripleFiber PUnit.unit PUnit.unit PUnit.unit, orchPairFiber PUnit.unit PUnit.unit)

def orchBlueprintCat : ColoredPolycategory.{0, 0} (.color OrchPort orchBlueprintSubColor) :=
  OrchBase.lift orchBlueprintLiftSpec

/-- Synthesizes a complete `ppoll` watch plan covering `pidfd` and every open `ipcFd`. -/
def mkDefaultAsyncWatchPlanAux (nextId : Nat) : List Bool → List AsyncWatchEntry
  | [] => []
  | ipcOpen :: rest =>
      { jobId := nextId, ipcOpen := ipcOpen, watchChildPidFd := true, watchIpcFd := ipcOpen } ::
      mkDefaultAsyncWatchPlanAux (nextId + 1) rest

def mkDefaultAsyncWatchPlan (ipcFlags : List Bool) : List AsyncWatchEntry :=
  mkDefaultAsyncWatchPlanAux 0 ipcFlags

/- ## 2. 3-Level Nested `ColorTree` `ServiceBase.lift` & `AsyncOrchSig` -/

/-- The 4 orthogonal asynchronous orchestration primitive patches. -/
inductive OrchOpPatch where
  | pSpawn | pWait | pAbort | pHarvest
  deriving Repr, DecidableEq, Inhabited

/-- Interactive request signature for the 4 asynchronous orchestration primitives. -/
inductive AsyncOrchOp where
  | spawn   (specSnap : Bytes)
  | wait    (curSealCount : Nat) (nowMs deadlineMs : Nat)
  | abort   (badSnap : Bytes)
  | harvest (sealedSnap : Bytes)
  deriving Repr, DecidableEq, Inhabited

def AsyncOrchRet : AsyncOrchOp → Type
  | .spawn _     => Bool
  | .wait _ _ _  => Nat × Nat
  | .abort _     => Nat
  | .harvest _   => Bool

def AsyncOrchSig : Sig where
  Op  := AsyncOrchOp
  Ret := AsyncOrchRet

/-- Shared Level-2 outer color inside `.srv`: leaf-slot pool, refuted snap registry, and `Lex3Rank`. -/
abbrev SharedCoord : Type := LeafSlotPool × RefutedSnapSet × Lex3Rank

def orchCoordStep (c : SharedCoord) : (q : AsyncOrchOp) → AsyncOrchRet q × SharedCoord
  | .spawn specSnap =>
      let (pool, refuted, rk) := c
      if pool.canAdmitLeaf 1 && admitSpecSnap refuted specSnap then
        (true, ({ pool with activeLeafJobs := pool.activeLeafJobs + 1 }, refuted, rk))
      else (false, c)
  | .wait _ nowMs deadlineMs =>
      let (pool, refuted, rk) := c
      ((monotonicRemMs nowMs deadlineMs, pool.activeLeafJobs), (pool, refuted, rk))
  | .abort badSnap =>
      let (pool, refuted, rk) := c
      let refuted' := badSnap :: refuted
      (refuted'.length, ({ pool with activeLeafJobs := pool.activeLeafJobs - 1 }, refuted',
        { rk with remLeafAttempts := rk.remLeafAttempts - 1 }))
  | .harvest sealedSnap =>
      let (pool, refuted, rk) := c
      let ok := admitSpecSnap refuted sealedSnap
      (ok, (if ok then { pool with activeLeafJobs := pool.activeLeafJobs - 1 } else pool, refuted, rk))

def orchBlownSub (O : Type) (F : O → Type) : ServicePort → ColorTree.{0, 0}
  | .ctrl => .point ServicePort.ctrl
  | .srv  => .color O (fun o => ColorTree.mono (F o) _root_.id)
  | .req  => ColorTree.mono AsyncOrchOp _root_.id
  | .resp => ColorTree.mono (Sigma AsyncOrchSig.Ret) _root_.id

abbrev OrchBlownTree (O : Type) (F : O → Type) : ColorTree.{0, 0} :=
  .color ServicePort (orchBlownSub O F)

def oStepIn2 {O : Type} {F : O → Type} (o : O) (q : AsyncOrchOp) :
    Boundary.{0, 0} (FiberObj (orchBlownSub O F) (Boundary.pair .srv .req)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, o⟩ | ⟨true⟩ => ⟨⟨true⟩, q⟩⟩

def oStepOut2 {O : Type} {F : O → Type} (r : Sigma AsyncOrchSig.Ret) (o' : O) :
    Boundary.{0, 0} (FiberObj (orchBlownSub O F) (Boundary.pair .resp .srv)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, r⟩ | ⟨true⟩ => ⟨⟨true⟩, o'⟩⟩

def oStepIn3 {O : Type} {F : O → Type} {o : O} {q : AsyncOrchOp} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (orchBlownSub O F) (Boundary.pair .srv .req)) (oStepIn2 o q)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, PUnit.unit⟩⟩

def oStepOut3 {O : Type} {F : O → Type} {r : Sigma AsyncOrchSig.Ret} {o' : O} (x' : F o') :
    Boundary.{0, 0} (FiberObj (fiberColor (orchBlownSub O F) (Boundary.pair .resp .srv)) (oStepOut2 r o')) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, PUnit.unit⟩ | ⟨true⟩ => ⟨⟨true⟩, x'⟩⟩

def oForkIn2 {O : Type} {F : O → Type} (o : O) :
    Boundary.{0, 0} (FiberObj (orchBlownSub O F) (Boundary.unit .srv)) :=
  Boundary.unit ⟨PUnit.unit, o⟩

def oForkOut2 {O : Type} {F : O → Type} (o : O) :
    Boundary.{0, 0} (FiberObj (orchBlownSub O F) (Boundary.pair .srv .srv)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, o⟩ | ⟨true⟩ => ⟨⟨true⟩, o⟩⟩

def oForkIn3 {O : Type} {F : O → Type} {o : O} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (orchBlownSub O F) (Boundary.unit .srv)) (oForkIn2 o)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

def oForkOut3 {O : Type} {F : O → Type} {o : O} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (orchBlownSub O F) (Boundary.pair .srv .srv)) (oForkOut2 o)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, x⟩⟩

def orchBlownLiftSpec {O : Type} {F : O → Type} (c : ServerCoalg AsyncOrchSig (Sigma F)) :
    LiftSpec.{0, 0} ServiceBase where
  subColor := orchBlownSub O F
  objCat := fun
    | .ctrl => .point ServicePort.ctrl
    | .srv  => .color (fun o => ColoredPolycategory.ofType (F o) PEmpty PEmpty.elim) PEmpty PEmpty.elim
    | .req  => ColoredPolycategory.ofType AsyncOrchOp PEmpty PEmpty.elim
    | .resp => ColoredPolycategory.ofType (Sigma AsyncOrchSig.Ret) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .step, _ =>
        .mk (Sigma F × AsyncOrchOp) fun ⟨⟨o, x⟩, q⟩ =>
          let (r, ⟨o', x'⟩) := c.step ⟨o, x⟩ q
          .lifted (oStepIn2 o q, oStepOut2 ⟨q, r⟩ o')
            (.mk PUnit fun _ => .base (oStepIn3 x, oStepOut3 x'))
    | .forkSrv, _ =>
        .mk (Sigma F) fun ⟨o, x⟩ =>
          .lifted (oForkIn2 o, oForkOut2 o)
            (.mk PUnit fun _ => .base (oForkIn3 x, oForkOut3 x))
    | .dropSrv, _ =>
        .mk (Sigma F) fun ⟨o, x⟩ =>
          .lifted (oForkIn2 o, Boundary.empty)
            (.mk PUnit fun _ => .base (oForkIn3 x, Boundary.empty))

def orchBlownCoalgCat {O : Type} {F : O → Type} (c : ServerCoalg AsyncOrchSig (Sigma F)) :
    ColoredPolycategory.{0, 0} (OrchBlownTree O F) :=
  ServiceBase.lift (orchBlownLiftSpec c)

def orchCoordBaseCoalg : ServerCoalg AsyncOrchSig ((_ : SharedCoord) × PUnit) where
  step s q := let (r, c') := orchCoordStep s.1 q; (r, ⟨c', PUnit.unit⟩)

abbrev OrchCoordBaseCat : ColoredPolycategory.{0, 0} (OrchBlownTree SharedCoord (fun _ => PUnit)) :=
  orchBlownCoalgCat orchCoordBaseCoalg

def orchBlownSpecCoalg : ServerCoalg AsyncOrchSig ((_ : PUnit) × Server AsyncOrchSig) where
  step s q := let (r, srv') := s.2.call q; (r, ⟨PUnit.unit, srv'⟩)

abbrev OrchBlownSpecTree : ColorTree.{0, 0} := OrchBlownTree PUnit (fun _ => Server AsyncOrchSig)

abbrev OrchBlownSpecCat : ColoredPolycategory.{0, 0} OrchBlownSpecTree :=
  orchBlownCoalgCat orchBlownSpecCoalg

/- ## 3. Four Concrete Patch Coalgebras & 3-Order `defaultAsyncAtlas` -/

def orchPatchFib : OrchOpPatch → SharedCoord → Type
  | .pSpawn   => fun _ => Nat × List TicketEntry
  | .pWait    => fun _ => Nat × List Bool × StallMonitor
  | .pAbort   => fun _ => List AsyncWatchEntry
  | .pHarvest => fun _ => List Bytes

def spawnPatchCoalg : ServerCoalg AsyncOrchSig (Sigma (orchPatchFib .pSpawn)) where
  step s q :=
    let (r, c') := orchCoordStep s.1 q
    let fib' := match q with
      | .spawn b => if s.1.1.canAdmitLeaf 1 && admitSpecSnap s.1.2.1 b
                    then enqueueTicket s.2.1 s.2.2 s.2.1 else s.2
      | _ => s.2
    (r, ⟨c', fib'⟩)

def waitPatchCoalg : ServerCoalg AsyncOrchSig (Sigma (orchPatchFib .pWait)) where
  step s q :=
    let (r, c') := orchCoordStep s.1 q
    let (cur, flags, sm) := s.2
    let fib' := match q with
      | .wait curSeals _ _ =>
          let nextCur := match rrSelectReady cur flags with | some (_, nc) => nc | none => cur
          (nextCur, flags, (stepStallMonitor sm curSeals).1)
      | .spawn _ => (cur, true :: flags, sm)
      | .abort _ => (cur, flags.tail, sm)
      | .harvest _ => (cur, flags, sm)
    (r, ⟨c', fib'⟩)

def abortPatchCoalg : ServerCoalg AsyncOrchSig (Sigma (orchPatchFib .pAbort)) where
  step s q :=
    let (r, c') := orchCoordStep s.1 q
    let fib' := match q with
      | .spawn _ =>
          { jobId := s.2.length, ipcOpen := true, watchChildPidFd := true, watchIpcFd := true } :: s.2
      | .abort _ => s.2.tail
      | _ => s.2
    (r, ⟨c', fib'⟩)

def harvestPatchCoalg : ServerCoalg AsyncOrchSig (Sigma (orchPatchFib .pHarvest)) where
  step s q :=
    let (r, c') := orchCoordStep s.1 q
    let fib' := match q with
      | .harvest snap => if admitSpecSnap s.1.2.1 snap then snap :: s.2 else s.2
      | _ => s.2
    (r, ⟨c', fib'⟩)

def orchPatchCoalg : (i : OrchOpPatch) → ServerCoalg AsyncOrchSig (Sigma (orchPatchFib i))
  | .pSpawn   => spawnPatchCoalg
  | .pWait    => waitPatchCoalg
  | .pAbort   => abortPatchCoalg
  | .pHarvest => harvestPatchCoalg

/-- 3-order overlap profunctor tying any two private patch fibers over the SAME `SharedCoord`. -/
def orchOverlapProf (i₁ i₂ : OrchOpPatch) :
    PolyProfunctor
      (fiberColor (fun i => OrchBlownTree SharedCoord (orchPatchFib i)) (Boundary.unit i₁))
      (fiberColor (fun i => OrchBlownTree SharedCoord (orchPatchFib i)) (Boundary.unit i₂)) :=
  .mk PUnit fun _ =>
    .lifted (Hyperedge.unary ⟨PUnit.unit, ServicePort.srv⟩ ⟨PUnit.unit, ServicePort.srv⟩)
      (.mk SharedCoord fun c =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, c⟩ ⟨PUnit.unit, c⟩)
          (.mk (orchPatchFib i₁ c × orchPatchFib i₂ c) fun ⟨x₁, x₂⟩ =>
            .base (Hyperedge.unary ⟨PUnit.unit, x₁⟩ ⟨PUnit.unit, x₂⟩)))

/-- 4-patch 3-level nested `ColorTree` `Atlas` for the `DefaultAsync` orchestrator. -/
def defaultAsyncAtlas : Atlas.{0, 0} OrchOpPatch where
  sub     := fun i => OrchBlownTree SharedCoord (orchPatchFib i)
  patch   := fun i => orchBlownCoalgCat (orchPatchCoalg i)
  Overlap := OrchOpPatch × OrchOpPatch
  overlap := fun (i₁, i₂) => .lifted (Hyperedge.unary i₁ i₂) (orchOverlapProf i₁ i₂)

end LojitaSys.Orch.DefaultAsync.Spec
