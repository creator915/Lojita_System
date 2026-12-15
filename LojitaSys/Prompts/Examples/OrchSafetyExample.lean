import LojitaKernel.Kernel
import LojitaSys.MathSystem.ConstructiveSys
import LojitaSys.Orch.SafetyGate
import LojitaSys.Orch.DefaultAsync.Spec
import LojitaSys.Orch.DefaultAsync.Proofs
import LojitaSys.Orch.DefaultAsync.ModelCheck

namespace LojitaSys.Prompts.Examples.OrchSafetyExample
open LojitaKernel.Kernel LojitaSys.MathSystem.ConstructiveSys
open LojitaSys.Orch.SafetyGate LojitaSys.Orch.DefaultAsync.Spec
open LojitaSys.Orch.DefaultAsync.Proofs LojitaSys.Orch.DefaultAsync.ModelCheck

/-- Certified `OrchSafetyCert` binding Mechanism-1 `OrchBase.lift` and Mechanism-2 4-patch descent. -/
def certifiedDefaultAsync : OrchSafetyCert defaultAsyncLiftSpec defaultAsyncDerived :=
  defaultAsyncSafetyCert

/-- Exhaustive finite-state model check witness (`allOrchSafetyChecksPass = true`). -/
theorem certifiedModelCheck : allOrchSafetyChecksPass = true :=
  allOrchSafetyChecksPass_eq_true

/-- Combined positive `constructiveSys0` verification task for `DefaultAsync` safety. -/
def orchSafetyGoal : Task.{0} :=
  propTask
    (allOrchSafetyChecksPass = true ∧
     WellFounded Lex3Lt ∧
     (∀ u : OrchLayer, ¬ OrchWaitPath u u) ∧
     (∀ v : OrchLayer, ¬ OrchWaitEdge .lean4dKernel v))

/-- Verified `.prove` witness discharging `orchSafetyGoal` via `defaultAsyncSafetyCert` & `ModelCheck`. -/
def orchSafetyProve : constructiveSys0.Prove orchSafetyGoal :=
  proveProp
    ⟨allOrchSafetyChecksPass_eq_true,
     defaultAsyncSafetyCert.revisionRankWellFounded,
     defaultAsyncSafetyCert.waitGraphAcyclic.1,
     defaultAsyncSafetyCert.waitGraphAcyclic.2⟩

/-- Dialectica `.Refute` task asserting a leaky `(.childCtrl) → ()` arrow has no conserving `VirtualCell`. -/
def leakChildCtrlGoal : Task.{0} :=
  propTask
    (Nonempty (LojitaCtx.ColoredPolycategory.VirtualCell projSlotCtrl projSlotCtrl
      (.single leakyChildCtrlPro) slotCtrlConservingPro))

/-- Verified `.Refute` witness directly invoking `refute_leak_childCtrl`. -/
theorem leakChildCtrlRefute : constructiveSys0.Refute leakChildCtrlGoal :=
  refuteProp (fun ⟨cell⟩ => refute_leak_childCtrl cell)

end LojitaSys.Prompts.Examples.OrchSafetyExample
