import LojitaSys.Component.PkgSpec
import LojitaSys.Component.RecipeSpec
import LojitaSys.Component.RecipeProofs
import LojitaSys.Component.RecipeDecide
import LojitaSys.Catalog.Pkgs.CorePurePkgs
import LojitaSys.Catalog.Pkgs.CoreExtPkgs

namespace LojitaSys.Catalog.Recipes.Lean4dAdminRecipe
open LojitaSys.Component.Spec LojitaSys.Component.PkgSpec
open LojitaSys.Component.RecipeSpec LojitaSys.Component.RecipeProofs LojitaSys.Component.RecipeDecide
open LojitaSys.Catalog.Pkgs.CorePurePkgs LojitaSys.Catalog.Pkgs.CoreExtPkgs

/-
# Recipe Line B: Outer `lojita-lean4d` Governance System (`Lean4dAdminRecipe`)

Implements Blueprint Line B reusing the exact same `LojitaKernel.Recipe.DerivedFunctor` algebra
(`CertifiedRoleRecipe` / `CertifiedSystemRecipe`) and `LojitaAssembler`, while keeping its own
independent downstream prompt tree (`lean4dAdminSystemPromptSlot` ->
`LojitaSys/Prompts/Lean4dAdminSystem.md`) and outer daemon governance tuples (`lean4dConfigPkg`
+ `lean4dAdminExtPkg`).
-/

/-- Outer `lojita-lean4d` governance role (`lean4d_admin`): mounts `lean4dConfigPkg`
    (`Lean4dNixConfig`, `BudgetVec`, `EvictStrategy`, `GenerationLedger`), `lean4dAdminExtPkg`
    (`lojita_lean4d_ctl`, `lojita_lean4d_rebuild`), `worldRunnerPkg`, `kerneldRefereeExtPkg`,
    scoped perception/edit, and read-only git inspection. -/
def adminRole : AssembledRole where
  roleId             := "lean4d_admin"
  ceilingScopes      := [.metaPerception, .metaSrcEdit, .metaReferee, .metaOrch]
  mountedPkgs        := [
    .pure polycatCorePkg,
    .pure streamCoalgPkg,
    .pure posixOwnershipPkg,
    .pure lean4dConfigPkg,
    .pure perceptionPkg,
    .pure srcEditPkg,
    .pure worldRunnerPkg,
    .ext  kerneldRefereeExtPkg,
    .ext  lean4dAdminExtPkg,
    .ext  gitInspectExtPkg
  ]
  commonSystemPrompt := lean4dAdminSystemPromptSlot
  allowedChildRoles  := []
  defaultBackend     := "agy"
  defaultTimeoutMs   := 0

/-- Kernel-sealed `DerivedFunctor` recipe for `lean4d_admin` (`compPatchAtlas` + `forgetProseFunctor`). -/
def adminRoleRecipe : CertifiedRoleRecipe :=
  mkCertifiedRoleRecipeChecked adminRole rfl

/-- Kernel-sealed `DerivedFunctor` system recipe (`systemRoleAtlas`) for Line B (`lean4d_admin_system`). -/
def certifiedRecipe : CertifiedSystemRecipe :=
  mkCertifiedSystemRecipeChecked "lean4d_admin_system" [adminRoleRecipe]
    "lean4d_admin" "lean4d_admin" 2 rfl

/-- Extracted `AssembledSystem` projection consumed by `LojitaAssembler`. -/
def system : AssembledSystem :=
  certifiedRecipe.extractSystem

end LojitaSys.Catalog.Recipes.Lean4dAdminRecipe
