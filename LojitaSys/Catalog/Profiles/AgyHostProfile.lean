import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Catalog.Profiles.PureMathProfile
import LojitaSys.Catalog.Profiles.SelfBootstrapProfile

namespace LojitaSys.Catalog.Profiles.AgyHostProfile
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile
open LojitaSys.Catalog.Profiles.PureMathProfile LojitaSys.Catalog.Profiles.SelfBootstrapProfile

private def agyHostCoreRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyListDirTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agySearchTextTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyGitTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyKerneldPingTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyVerifyModTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyVerifyRefuteTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyEvalClosedTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyVerifySealTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyBuildExeTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyAssembleTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyOwnershipRunTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyExeRunTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyProgRunTool" },
  { moduleName := "LojitaSys.Catalog.AgyHostTools"
    declName   := "LojitaSys.Catalog.AgyHostTools.agyProgExecTool" }
]

private def agyWorkbenchAndLedgerRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.WorkbenchTools"
    declName   := "LojitaSys.Catalog.WorkbenchTools.workbenchRunTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.ledgerShowTool" }
]

private def agyFractalOrchRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeSpawnTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodePollTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeWaitTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeAbortTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeWakeTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeRaceTool" },
  { moduleName := "LojitaSys.Catalog.FractalOrchTools"
    declName   := "LojitaSys.Catalog.FractalOrchTools.nodeAuditTool" }
]

/-- Top-level Antigravity (`agy`) host developer & systems architect role (`agy_host`).
    Complements `agy`'s built-in `read_file`/`write_file`/`edit_file` with workspace-level frozen-IO
    perception (`agy_list_dir`, `agy_search_text`, `agy_git`), full 4-instruction `lojita-kerneld`
    referee tools with automatic transitive local `import` resolution (`agy_verify_mod`,
    `agy_verify_refute`, `agy_eval_closed`, `agy_build_exe`, `agy_verify_seal`), NixOS-style
    `LojitaAssembler` control (`agy_assemble`), `ScopedFs` workbench & universal `Ownership`
    execution (`lojita_workbench_run`, `agy_ownership_run`, `agy_exe_run`, `agy_prog_*`), and
    composable fractal node orchestration (`lojita_node_*`). -/
def agyHostRole : RoleSpec where
  roleId            := "agy_host"
  allowedScopeKinds := [
    .metaPerception,
    .metaSrcEdit,
    .metaReferee,
    .metaWorkbench,
    .metaDeliverable,
    .metaOrch
  ]
  metaTools         := agyHostCoreRefs ++ agyWorkbenchAndLedgerRefs ++ agyFractalOrchRefs
  objectEnv         := { mathSys := constructiveWorldPkg, deliverableHasMain := true }
  allowedChildRoles := ["architect_closed", "leaf_closed", "leaf_workbench", "sys_integrator"]
  defaultBackend    := "codex"
  defaultTimeoutMs  := 600000

/-- Complete declarative `SystemProfile` for Antigravity (`agy`) host integration (`agy_host` root
    + scoped child roles `architect_closed`, `leaf_closed`, `leaf_workbench`, `sys_integrator`). -/
def profile : SystemProfile :=
  let seed : SystemProfile := {
    profileName        := "agy_host"
    roles              := [agyHostRole, architectClosedRole, leafClosedRole]
    rootRole           := "agy_host"
    defaultLeafRole    := "leaf_closed"
    serviceActivations := [
      { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
    ]
    maxConcurrency             := 6
    enableEmpiricalObservation := true
    customGlobalPrompt         :=
      "Antigravity (`agy`) Host LojitaSys Profile (`agy_host`). Use built-in `read_file`/`write_file`/`edit_file` for workspace edits, `agy_list_dir`/`agy_search_text`/`agy_git` for fast perception, `agy_verify_mod`/`agy_verify_refute`/`agy_eval_closed`/`agy_build_exe` (auto-resolving local imports) for `lojita-kerneld`, `agy_assemble` for `TreeCAS` `SystemClosure` builds, and `lojita_workbench_run`/`agy_ownership_run`/`agy_exe_run`/`agy_prog_run` for arbitrary zero-shell POSIX IO."
  }
  seed.mergeRoles [leafWorkbenchRole, sysIntegratorRole]

theorem profile_static_contracts_valid :
    profile.validateStaticContracts = .ok () := rfl

theorem profile_strict_non_escalation_valid :
    profile.checkChildScopeNonEscalation true = .ok () := rfl

end LojitaSys.Catalog.Profiles.AgyHostProfile
