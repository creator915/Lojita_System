import LojitaSys.Component.Profile
import LojitaSys.Component.Spec
import LojitaSys.Catalog.Profiles.SelfBootstrapProfile
import LojitaSys.Ui.Proofs
import LojitaSys.Catalog.UiTools

namespace LojitaSys.Catalog.Profiles.UiDogfoodProfile
open LojitaSys.Component.Profile LojitaSys.Component.Spec
open LojitaSys.Catalog.Profiles LojitaSys.Catalog.UiTools

private def uiRefs : List DeclRef := [
  ⟨"LojitaSys.Catalog.UiTools", "LojitaSys.Catalog.UiTools.uiRenderProbeTool"⟩,
  ⟨"LojitaSys.Catalog.UiTools", "LojitaSys.Catalog.UiTools.uiServerVerifyTool"⟩
]

/-- Workbench leaf with precisely the additional integration tools needed to build, seal and
    exercise a frontend. It cannot orchestrate children. -/
def uiBuilderRole : RoleSpec :=
  let wb := SelfBootstrapProfile.leafWorkbenchRole
  let role : RoleSpec := {wb with
    roleId := "ui_builder",
    allowedScopeKinds := wb.allowedScopeKinds ++ [.metaDeliverable],
    objectEnv := {wb.objectEnv with deliverableHasMain := true}}
  role.addTools (uiRefs ++ [
    ⟨"LojitaSys.Catalog.DeliverableTools", "LojitaSys.Catalog.DeliverableTools.sealDeliverableTool"⟩,
    ⟨"LojitaSys.Catalog.DeliverableTools", "LojitaSys.Catalog.DeliverableTools.testSealedExeTool"⟩,
    ⟨"LojitaSys.Catalog.ExtGitInspectTool", "LojitaSys.Catalog.ExtGitInspectTool.gitInspectTool"⟩
  ])

/-- Extend `sys_integrator` with the UI plugin tools so host orchestrators delegating to
    `sys_integrator` under this closure immediately gain live Chromium UI verification. -/
def sysIntegratorUiRole : RoleSpec :=
  let si := SelfBootstrapProfile.sysIntegratorRole
  let role : RoleSpec := {si with
    allowedScopeKinds := si.allowedScopeKinds ++ [.metaWorkbench]}
  role.addTools uiRefs

/-- Keep the bootstrap worlds, activations and delegation ceilings; root and `sys_integrator`
    gain the two UI tools, and root can also delegate to the dedicated `ui_builder` leaf. -/
def profile : SystemProfile :=
  let root := SelfBootstrapProfile.rootMetaRole
  let ext := (root.addTools uiRefs).withChildRoles (root.allowedChildRoles ++ ["ui_builder"])
  { (SelfBootstrapProfile.profile.mergeRoles [ext, uiBuilderRole, sysIntegratorUiRole]) with profileName := "ui_dogfood" }

theorem ui_footprints_match_scope :
    footprintMatchesScope uiRenderProbeTool.scopeKind uiRenderProbeTool.footprint = true ∧
    footprintMatchesScope uiServerVerifyTool.scopeKind uiServerVerifyTool.footprint = true :=
  ⟨rfl, rfl⟩

-- Split the two definitional reductions at the delegation check to fit the referee heartbeat budget.
private theorem nonroot_checked : profile.checkChildScopeNonEscalation false = .ok () := rfl

theorem profile_static_contracts_valid : profile.validateStaticContracts = .ok () := by
  unfold SystemProfile.validateStaticContracts
  rw [nonroot_checked]
  rfl

theorem profile_strict_non_escalation_valid :
    profile.checkChildScopeNonEscalation true = .ok () := rfl

end LojitaSys.Catalog.Profiles.UiDogfoodProfile
