import LojitaSys.Component.RecipeProofs

namespace LojitaSys.Prompts.Examples.ConflictRefuteExample
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Component.RecipeSpec LojitaSys.Component.RecipeProofs

def dupToolAlpha : MountedToolBinding where
  toolName  := "dup_tool"
  scopeKind := .metaPerception
  decl      := { moduleName := "Example.Alpha", declName := "Example.Alpha.dupTool" }

def dupToolBeta : MountedToolBinding where
  toolName  := "dup_tool"
  scopeKind := .metaPerception
  decl      := { moduleName := "Example.Beta", declName := "Example.Beta.dupTool" }

def pkgAlpha : PurePkg where
  pkgId          := "alpha"
  prompt         := { slotId := "slot_alpha", heading := "Alpha" }
  requiredScopes := [.metaPerception]
  nativeTools    := [dupToolAlpha]

def pkgBeta : PurePkg where
  pkgId          := "beta"
  prompt         := { slotId := "slot_beta", heading := "Beta" }
  requiredScopes := [.metaPerception]
  nativeTools    := [dupToolBeta]

def twoCollidingPkgs : Fin 2 → CompPkg
  | ⟨0, _⟩ => .pure pkgAlpha
  | ⟨1, _⟩ => .pure pkgBeta

def demoCeiling : List ToolScopeKind := [.metaPerception]

def twoCollidingFunctors :
    (i : Fin 2) → BundledColorFunctor (pkgPatchCat (twoCollidingPkgs i)) CompCheckCat :=
  fun i => mkPkgPatchFunctor demoCeiling (twoCollidingPkgs i)

/-- Verified negative example: mounting two distinct packages (`alpha` and `beta`) that both bind
    `"dup_tool"` makes `StackCompat` on `compPatchAtlas` statically uninhabited (`→ False`). -/
theorem conflict_tool_name_refuted :
    StackCompat (compPatchAtlas twoCollidingPkgs) CompCheckCat
      (companion (ColorMap.id CompCheckTree)) twoCollidingFunctors → False :=
  refute_duplicate_tool_collision
    (pkgs := twoCollidingPkgs) (ceiling := demoCeiling)
    ⟨0, by decide⟩ ⟨1, by decide⟩ "dup_tool"
    ⟨dupToolAlpha, List.Mem.head _, rfl⟩
    ⟨dupToolBeta, List.Mem.head _, rfl⟩
    (by decide)

end LojitaSys.Prompts.Examples.ConflictRefuteExample
