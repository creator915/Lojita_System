import LojitaSys.Component.PkgSpec
import LojitaSys.Component.RecipeSpec
import LojitaSys.Component.RecipeProofs
import LojitaSys.Component.RecipeDecide
import LojitaSys.Catalog.Pkgs.CorePurePkgs
import LojitaSys.Catalog.Pkgs.CoreExtPkgs
import LojitaSys.Orch.DefaultAsync.Pkg

namespace LojitaSys.Catalog.Recipes.SolverSystemRecipe
open LojitaSys.Component.Spec LojitaSys.Component.PkgSpec
open LojitaSys.Component.RecipeSpec LojitaSys.Component.RecipeProofs LojitaSys.Component.RecipeDecide
open LojitaSys.Catalog.Pkgs.CorePurePkgs LojitaSys.Catalog.Pkgs.CoreExtPkgs
open LojitaSys.Orch.DefaultAsync.Pkg

/-
# Recipe Line A: Shared Categorical Solver & Orchestrator System (`SolverSystemRecipe`)

Implements Blueprint Line A strictly via `LojitaKernel.Recipe.DerivedFunctor` (`CertifiedRoleRecipe`
and `CertifiedSystemRecipe`, ZERO flat `RoleSpec`, ZERO `customGlobalPrompt`):
1. **Shared Downstream System Prompt**: BOTH `orch` and `leaf` mount the exact same
   `commonCategoricalSystemPromptSlot` (`LojitaSys/Prompts/CommonCategoricalSystem.md`).
2. **Role Differentiation Strictly by Mounted Component Tuples**:
   - `leaf` mounts `commonBasePkgs` (core categorical worlds + scoped perception/edit + `lojita-kerneld` referee);
   - `orch` extends `commonBasePkgs` with `workbenchPkg`, `deliverablePkg`, `worldRunnerPkg`,
     pluggable certified `defaultAsyncOrchPkg` (`OrchSafetyCert` + `orch_spawn`/`wait`/`abort`/`harvest`),
     `assemblerExtPkg`, `orchCliExtPkg`, `cleanroomProbeExtPkg`, and `gitInspectExtPkg`.
3. **Per-Node Task Injection**: Specific task descriptions are injected only at node creation time
   via objective `TaskInjection` (never baked into role prompts).
-/

/-- Shared base packages mounted on every categorical solver node (`leaf` and `orch`). -/
def commonBasePkgs : List CompPkg := [
  .pure polycatCorePkg,
  .pure dualMechanismRecipePkg,
  .pure dialecticaMathPkg,
  .pure streamCoalgPkg,
  .pure posixOwnershipPkg,
  .pure perceptionPkg,
  .pure srcEditPkg,
  .ext  kerneldRefereeExtPkg
]

/-- Leaf solver role (`leaf`): mounts `commonBasePkgs` under `[.metaPerception, .metaSrcEdit, .metaReferee]`
    with zero child-spawning or workspace-escaping capabilities. -/
def leafRole : AssembledRole where
  roleId             := "leaf"
  ceilingScopes      := [.metaPerception, .metaSrcEdit, .metaReferee]
  mountedPkgs        := commonBasePkgs
  commonSystemPrompt := commonCategoricalSystemPromptSlot
  allowedChildRoles  := []
  defaultBackend     := "agy"
  defaultTimeoutMs   := 0

/-- Orchestrator & composer role (`orch`): shares `commonCategoricalSystemPromptSlot` and `commonBasePkgs`,
    adding certified `defaultAsyncOrchPkg`, `worldRunnerPkg`, `assemblerExtPkg`, `orchCliExtPkg`,
    `workbenchPkg`, `deliverablePkg`, `cleanroomProbeExtPkg`, and `gitInspectExtPkg`. -/
def orchRole : AssembledRole where
  roleId             := "orch"
  ceilingScopes      := [
    .metaPerception, .metaSrcEdit, .metaReferee,
    .metaWorkbench, .metaDeliverable, .metaOrch
  ]
  mountedPkgs        := commonBasePkgs ++ [
    .pure workbenchPkg,
    .pure deliverablePkg,
    .pure worldRunnerPkg,
    .pure defaultAsyncOrchPkg,
    .ext  assemblerExtPkg,
    .ext  orchCliExtPkg,
    .ext  cleanroomProbeExtPkg,
    .ext  gitInspectExtPkg
  ]
  commonSystemPrompt := commonCategoricalSystemPromptSlot
  allowedChildRoles  := ["orch", "leaf"]
  defaultBackend     := "agy"
  defaultTimeoutMs   := 0

/-- Compile-time proof that `leaf` and `orch` share the exact same downstream `PromptSlot`. -/
theorem solver_roles_share_common_prompt :
    leafRole.commonSystemPrompt = orchRole.commonSystemPrompt :=
  rfl

/-- Kernel-sealed `DerivedFunctor` recipe for `leaf` (`compPatchAtlas` + `forgetProseFunctor`). -/
def leafRoleRecipe : CertifiedRoleRecipe :=
  mkCertifiedRoleRecipeChecked leafRole rfl

/-- Kernel-sealed `DerivedFunctor` recipe for `orch` (`compPatchAtlas` + `forgetProseFunctor`). -/
def orchRoleRecipe : CertifiedRoleRecipe :=
  mkCertifiedRoleRecipeChecked orchRole rfl

/-- Kernel-sealed `DerivedFunctor` system recipe (`systemRoleAtlas`) for Line A (`solver_system`). -/
def certifiedRecipe : CertifiedSystemRecipe :=
  mkCertifiedSystemRecipeChecked "solver_system" [orchRoleRecipe, leafRoleRecipe] "orch" "leaf" 4 rfl

/-- Extracted `AssembledSystem` projection consumed by `LojitaAssembler`. -/
def system : AssembledSystem :=
  certifiedRecipe.extractSystem

end LojitaSys.Catalog.Recipes.SolverSystemRecipe
