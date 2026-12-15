import Ownership.Spec
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Catalog.Profiles.SelfBootstrapProfile

namespace LojitaSys.Catalog.Profiles.RootWorldProfile
open Ownership.Spec LojitaSys.Component.Spec LojitaSys.Component.Profile
open LojitaSys.Catalog.Profiles.SelfBootstrapProfile

private def minimalRootToolRefs : List DeclRef := [
  { moduleName := "LojitaSys.Catalog.PerceptionTools"
    declName   := "LojitaSys.Catalog.PerceptionTools.readFileTool" },
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.writeSrcTool" },
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.editSrcTool" },
  { moduleName := "LojitaSys.Catalog.SrcEditTools"
    declName   := "LojitaSys.Catalog.SrcEditTools.deleteSrcTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.verifyModTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.verifyRefuteTool" },
  { moduleName := "LojitaSys.Catalog.RefereeTools"
    declName   := "LojitaSys.Catalog.RefereeTools.evalClosedTool" },
  { moduleName := "LojitaSys.Catalog.WorldRunnerTools"
    declName   := "LojitaSys.Catalog.WorldRunnerTools.worldRunTool" },
  { moduleName := "LojitaSys.Catalog.WorldRunnerTools"
    declName   := "LojitaSys.Catalog.WorldRunnerTools.exeRunTool" }
]

/-- Minimal, zero-hardcoding `root` role:
    holds ONLY irreducible narrow-waist primitives (Lean source editing, `lojita-kerneld` referee/eval,
    and direct `WorldRunner` execution of arbitrary `PosixMachine CoreCaps` / `Ownership` `Prog`/`Server` ELFs).
    No pre-baked orchestration, oracle, workbench, or git wrapper tools; no hardcoded child roles.
    Whenever child nodes are needed, `root` configures their exact least-privilege `RoleSpec`/`SystemProfile`
    at generation time and assembles/launches them via `.lojita/lojita-assembler` and `Ownership` `Prog`/`Server`. -/
def rootRole : RoleSpec where
  roleId            := "root"
  allowedScopeKinds := [
    .metaPerception,
    .metaSrcEdit,
    .metaReferee,
    .metaWorkbench,
    .metaDeliverable,
    .metaOrch
  ]
  metaTools         := minimalRootToolRefs
  objectEnv         := { mathSys := constructiveWorldPkg, deliverableHasMain := true }
  allowedChildRoles := []
  defaultBackend    := "codex"
  defaultTimeoutMs  := 600000

/-- Minimal declarative `SystemProfile` (`root_world`):
    `root` runs arbitrary `PosixMachine CoreCaps` via `WorldRunner` (`lojita_world_run` / `lojita_exe_run`)
    and configures all child node permissions dynamically at generation time rather than hardcoding tool/role sets. -/
def profile : SystemProfile where
  profileName                := "root_world"
  roles                      := [rootRole]
  rootRole                   := "root"
  defaultLeafRole            := "root"
  serviceActivations         := []
  maxConcurrency             := 4
  enableEmpiricalObservation := true
  customGlobalPrompt         := String.intercalate "\n" [
    "Minimal `root_world` Lojita System profile (zero hardcoded wrapper tools, zero hardcoded child roles):",
    "1. **MANDATORY CATEGORICAL PROGRAMMING SCORING RULE**: **Only genuine categorical programming receives credit (non-zero score).** Structure every implementation as `T0` 1-layer domain base worlds (`ColoredPolycategory.mono` / `ofType`) + evaluable `T0` skeletal blueprint functors (`ColorFunctor` / `BundledColorFunctor`), refined at `T1+` via `LiftSpec` / `ColoredPolycategory.lift`, `ColorFunctor` / `FunctorSquareCommutes`, and `coalgCat` / `ServerCoalg` streaming coalgebras imported directly into your CLI `PosixMachine` entry. **Non-categorical black-box functions or imperative spaghetti receive ZERO score (0 points), even if CLI outputs match.**",
    "2. **Direct `PosixMachine` → `WorldRunner`**: Use `lojita_world_run` to compile and execute ANY pure Lean 4 `Ownership` / `PosixMachine CoreCaps` (`Prog` or `Server`) via `lojita-kerneld` + `WorldRunner`, and persist reusable binaries under `.node/` (`keepRel`) for fast `lojita_exe_run` invocation (including staging deliverables at `keepRel = \"testbed/executable\"` with `buildOnly = true`). Local `src/*.lean` `import` dependencies resolve automatically in topological order.",
    "3. **Write `Prog`/`Server` harnesses instead of manual one-by-one loops**: For directory/text inspection, Git queries, or black-box differential testing against an offline `LOJITA_TASK_IMAGE` container (`docker run --rm --network=none --read-only --cap-drop=ALL ...`), write a reusable Lean `PosixMachine` harness and execute batches in one `WorldRunner` run.",
    "4. **Configure child node permissions at generation time**: Whenever parallel delegation helps, author a declarative `SystemProfile` / `RoleSpec` specifying each child's minimal `allowedScopeKinds` (e.g. `[.metaPerception, .metaSrcEdit, .metaReferee]` or adding `.metaWorkbench` for `lojita_workbench_run`) and `metaTools` (including runtime-bootstrapped `cas:<sha256>` `ExternalCliToolDef`s), assemble its `TreeCAS` closure via `.lojita/lojita-assembler` (`lojita_exe_run`), and wake/race children via `.lojita/lojita-sys-orch` (`--closure <childClosureHash>`) or `Ownership.Prog`."
  ]

theorem profile_static_contracts_valid :
    profile.validateStaticContracts = .ok () := rfl

theorem profile_strict_non_escalation_valid :
    profile.checkChildScopeNonEscalation true = .ok () := rfl

end LojitaSys.Catalog.Profiles.RootWorldProfile
