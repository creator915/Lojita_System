import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Catalog.Profiles.PureMathProfile

namespace LojitaSys.Catalog.Profiles.SelfBootstrapProfile
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile
open LojitaSys.Catalog.Profiles.PureMathProfile

private def workbenchRef : DeclRef := {
  moduleName := "LojitaSys.Catalog.WorkbenchTools"
  declName   := "LojitaSys.Catalog.WorkbenchTools.workbenchRunTool"
}

private def deliverableRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.DeliverableTools"
    declName   := "LojitaSys.Catalog.DeliverableTools.sealDeliverableTool" },
  { moduleName := "LojitaSys.Catalog.DeliverableTools"
    declName   := "LojitaSys.Catalog.DeliverableTools.testSealedExeTool" },
  { moduleName := "LojitaSys.Catalog.ExtRefOracleTool"
    declName   := "LojitaSys.Catalog.ExtRefOracleTool.probeRefOracleTool" }
]

private def gitInspectRef : DeclRef := {
  moduleName := "LojitaSys.Catalog.ExtGitInspectTool"
  declName   := "LojitaSys.Catalog.ExtGitInspectTool.gitInspectTool"
}

/-- Standard constructive Lean 4 `Task` & `PolyDeductionSystem` world package supporting
    both theorem proving and dynamic runtime formalization of new mathematical worlds (`DynWorld`). -/
def constructiveWorldPkg : MathSysPkg where
  sysId             := "constructive"
  mathSystemDecl    := {
    moduleName := "LojitaSys.MathSystem.ConstructiveSys"
    declName   := "LojitaSys.MathSystem.ConstructiveSys.constructiveSys0"
  }
  allowedObjImports := [
    "LojitaCtx",
    "Ownership",
    "LojitaKernel",
    "LojitaSys",
    "Mathlib",
    "Std",
    "Batteries"
  ]
  worldPreludeFiles := [
    "LojitaKernel/Kernel.lean",
    "LojitaSys/MathSystem/Base.lean",
    "LojitaSys/MathSystem/Proofs.lean",
    "LojitaSys/MathSystem/ConstructiveSys.lean"
  ]
  highlightedDecls  := [
    { moduleName := "LojitaSys.MathSystem.ConstructiveSys"
      declName   := "LojitaSys.MathSystem.ConstructiveSys.specTask" },
    { moduleName := "LojitaSys.MathSystem.ConstructiveSys"
      declName   := "LojitaSys.MathSystem.ConstructiveSys.propTask" },
    { moduleName := "LojitaSys.MathSystem.ConstructiveSys"
      declName   := "LojitaSys.MathSystem.ConstructiveSys.proveTask" },
    { moduleName := "LojitaSys.MathSystem.ConstructiveSys"
      declName   := "LojitaSys.MathSystem.ConstructiveSys.refuteTask" },
    { moduleName := "LojitaSys.MathSystem.Base"
      declName   := "LojitaSys.MathSystem.Base.PolyDeductionSystem" },
    { moduleName := "LojitaSys.MathSystem.Proofs"
      declName   := "LojitaSys.MathSystem.Proofs.refute_by_virtual_countermodel" }
  ]
  enableEvalFast    := true

/-- Pure closed-world leaf solver/refuter role (`leaf_closed`): strictly limited to perception,
    `src/` editing, and `lojita-kerneld` referee tools (physically excludes orchestration, workbench, and deliverable execution). -/
def leafClosedRole : RoleSpec :=
  mkClosedLeafRole constructiveWorldPkg

/-- Language-sandboxed engineering leaf role (`leaf_workbench`): extends `leaf_closed` with
    `lojita_workbench_run` under `HostWrapper.WorkbenchTriage` and pinned-`DirFd` `O_NOFOLLOW` isolation. -/
def leafWorkbenchRole : RoleSpec :=
  let base : RoleSpec := {
    leafClosedRole with
    roleId            := "leaf_workbench"
    allowedScopeKinds := leafClosedRole.allowedScopeKinds ++ [.metaWorkbench]
  }
  base.addTools [workbenchRef]

/-- Parent-authorized deliverable integration role (`sys_integrator`): extends `leaf_closed` with
    `lojita_seal_deliverable`, `lojita_test_sealed_exe` (`requiresParentAuth = true`), and read-only `lojita_git_inspect`. -/
def sysIntegratorRole : RoleSpec :=
  let base : RoleSpec := {
    leafClosedRole with
    roleId            := "sys_integrator"
    allowedScopeKinds := leafClosedRole.allowedScopeKinds ++ [.metaDeliverable]
    objectEnv         := { leafClosedRole.objectEnv with deliverableHasMain := true }
  }
  base.addTools (deliverableRefs ++ [gitInspectRef])

/-- Closed-world intermediate architect role (`architect_closed`): can decompose work across
    `architect_closed` and `leaf_closed` children ONLY (cannot escalate to `root_meta`, `leaf_workbench`, or `sys_integrator`). -/
def architectClosedRole : RoleSpec :=
  (mkClosedArchitectRole constructiveWorldPkg).restrictChildRoles ["architect_closed", "leaf_closed"]

/-- Full fractal self-bootstrapping root orchestrator role (`root_meta`): holds orchestration,
    dynamic subsystem assembly (`lojita_assemble_subsystem`), workbench, deliverable sealing, and Git inspection. -/
def rootMetaRole : RoleSpec :=
  let base := mkPureMathRootRole constructiveWorldPkg
  let expanded : RoleSpec := {
    base with
    roleId            := "root_meta"
    allowedScopeKinds := [
      .metaPerception,
      .metaSrcEdit,
      .metaReferee,
      .metaWorkbench,
      .metaDeliverable,
      .metaOrch
    ]
    objectEnv         := { base.objectEnv with deliverableHasMain := true }
  }
  let withAllTools := expanded.addTools ([workbenchRef] ++ deliverableRefs ++ [gitInspectRef])
  withAllTools.withChildRoles ["architect_closed", "leaf_closed", "leaf_workbench", "sys_integrator"]

/-- Complete 5-role fractal self-bootstrapping `SystemProfile` (`root_meta`, `architect_closed`,
    `leaf_closed`, `leaf_workbench`, `sys_integrator`) built compositionally via `SystemProfile.mergeRoles`. -/
def profile : SystemProfile :=
  let seed : SystemProfile := {
    profileName        := "self_bootstrap"
    roles              := [rootMetaRole, architectClosedRole, leafClosedRole]
    rootRole           := "root_meta"
    defaultLeafRole    := "leaf_closed"
    serviceActivations := [
      { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
    ]
    maxConcurrency             := 6
    enableEmpiricalObservation := true
    customGlobalPrompt         :=
      "Full composable Lojita System programming profile (`self_bootstrap`). Concrete `Mathlib.<Sub>.*`, `Std.<Sub>.*`, and `Batteries.<Sub>.*` submodules are preloaded in resident `lojita-kerneld` with near-zero load latency (never use bare 1-segment `import Mathlib`)."
  }
  seed.mergeRoles [leafWorkbenchRole, sysIntegratorRole]

theorem profile_static_contracts_valid :
    profile.validateStaticContracts = .ok () := rfl

theorem profile_strict_non_escalation_valid :
    profile.checkChildScopeNonEscalation true = .ok () := rfl

end LojitaSys.Catalog.Profiles.SelfBootstrapProfile
