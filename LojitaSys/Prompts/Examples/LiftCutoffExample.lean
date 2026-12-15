import LojitaSys.Component.RecipeProofs
import LojitaSys.Prompts.Examples.ConflictRefuteExample

namespace LojitaSys.Prompts.Examples.LiftCutoffExample
open LojitaCtx.ColoredPolycategory LojitaKernel.Recipe
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Component.RecipeSpec LojitaSys.Component.RecipeProofs

def toolRead : MountedToolBinding where
  toolName  := "tool_read"
  scopeKind := .metaPerception
  decl      := { moduleName := "Example.Read", declName := "Example.Read.run" }

def toolCheck : MountedToolBinding where
  toolName  := "tool_check"
  scopeKind := .metaReferee
  decl      := { moduleName := "Example.Check", declName := "Example.Check.run" }

def pkgRead : PurePkg where
  pkgId          := "pkg_read"
  prompt         := { slotId := "slot_read", heading := "Read" }
  requiredScopes := [.metaPerception]
  nativeTools    := [toolRead]

def pkgCheck : PurePkg where
  pkgId          := "pkg_check"
  prompt         := { slotId := "slot_check", heading := "Check" }
  requiredScopes := [.metaReferee]
  nativeTools    := [toolCheck]

def twoCleanPkgs : Fin 2 → CompPkg
  | ⟨0, _⟩ => .pure pkgRead
  | ⟨1, _⟩ => .pure pkgCheck

def roleV1 : AssembledRole where
  roleId             := "leaf_demo"
  ceilingScopes      := [.metaPerception, .metaReferee]
  mountedPkgs        := [.pure pkgRead, .pure pkgCheck]
  commonSystemPrompt := { slotId := "common_sys", heading := "System", prose := .empty }

def roleRecipeV1 : CertifiedRoleRecipe :=
  mkCertifiedRoleRecipe roleV1 2 twoCleanPkgs rfl
    (fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ tName b₁ b₂ hb₁ ht₁ hb₂ ht₂ => by
      match k₁, hk₁, k₂, hk₂ with
      | 0, _, 0, _ => rfl
      | 1, _, 1, _ => rfl
      | 0, _, 1, _ =>
          cases hb₁ with
          | head =>
              cases hb₂ with
              | head =>
                  have hEq : "tool_read" = "tool_check" := ht₁.trans ht₂.symm
                  exact absurd hEq (by decide)
              | tail _ h => cases h
          | tail _ h => cases h
      | 1, _, 0, _ =>
          cases hb₁ with
          | head =>
              cases hb₂ with
              | head =>
                  have hEq : "tool_check" = "tool_read" := ht₁.trans ht₂.symm
                  exact absurd hEq (by decide)
              | tail _ h => cases h
          | tail _ h => cases h)
    (fun ⟨k, hk⟩ sk hMem => by
      match k, hk with
      | 0, _ =>
          cases hMem with
          | head => rfl
          | tail _ h => cases h
      | 1, _ =>
          cases hMem with
          | head => rfl
          | tail _ h => cases h)
    (fun ⟨k₁, hk₁⟩ _ _ _ hm₁ _ => by
      match k₁, hk₁ with
      | 0, _ => cases hm₁
      | 1, _ => cases hm₁)

def roleV2 : AssembledRole :=
  { roleV1 with
    commonSystemPrompt :=
      { roleV1.commonSystemPrompt with
        prose := .mdFile "LojitaSys/Prompts/CommonCategoricalSystem.md" } }

def cutoffPlan :
    TransportPlan (mkRoleProseLiftDerived roleV1).recipe RoleFullCat RoleFullCat
      (hydrateRoleProse roleV2).colorMap :=
  proseEarlyCutoffPlan roleV1 roleV2

def roleRecipeV2 : CertifiedRoleRecipe :=
  transportRoleProseCutoff roleRecipeV1 roleV2 rfl

/-- Prose-only `.mdFile` edits leave `roleCodeIface` invariant by `rfl` (0-recompilation Early Cutoff). -/
theorem prose_edit_preserves_codeIface : roleCodeIface roleV2 = roleCodeIface roleV1 :=
  rfl

theorem prose_cutoff_reuses_compDerived : roleRecipeV2.compDerived = roleRecipeV1.compDerived :=
  rfl

theorem prose_cutoff_hydrates_common_prompt :
    (hydrateRole roleV2 roleV1).commonSystemPrompt = roleV2.commonSystemPrompt :=
  hydrateSlot_common_eq roleV2 roleV1 rfl

theorem prose_cutoff_preserves_iface_projection :
    forgetProseFunctor.colorMap.comp cutoffPlan.apply.eval.colorMap =
      forgetProseFunctor.colorMap.comp roleRecipeV1.liftDerived.eval.colorMap :=
  (forgetProse_comp_hydrateRoleProse roleV2).trans (forgetProse_comp_hydrateRoleProse roleV1).symm

end LojitaSys.Prompts.Examples.LiftCutoffExample
