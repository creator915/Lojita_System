import LojitaSys.Component.RecipeProofs

namespace LojitaSys.Component.RecipeDecide
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaSys.Component.RecipeSpec LojitaSys.Component.RecipeProofs

/-
# Sound Constructive Boolean Reflection for `CertifiedRoleRecipe` & `CertifiedSystemRecipe`

Bridges decidable `Bool` compatibility checks over arbitrary-length component package lists
and multi-role delegation graphs directly into `mkCertifiedRoleRecipe` (`DerivedFunctor.ofDescent`
over `compPatchAtlas` + `DerivedFunctor.ofLift` over `forgetProseFunctor`) and
`mkCertifiedSystemRecipe` (`DerivedFunctor.ofDescent` over `systemRoleAtlas`), enabling concrete
multi-package recipes to discharge their `StackCompat` obligations in `O(n²)` kernel reduction
by `rfl`.
-/

def listIdxFn {α : Type _} : (xs : List α) → Fin xs.length → α
  | x :: _,  ⟨0, _⟩     => x
  | _ :: xs, ⟨k + 1, h⟩ => listIdxFn xs ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem ofFn_listIdxFn {α : Type _} : (xs : List α) → List.ofFn (listIdxFn xs) = xs
  | []      => by simp
  | x :: xs => by
    rw [List.ofFn_succ]
    exact congrArg (x :: ·) (ofFn_listIdxFn xs)

theorem ofFn_listIdxFn_map {α : Type _} {β : Type _} (f : α → β) :
    (xs : List α) → List.ofFn (fun i => f (listIdxFn xs i)) = xs.map f
  | []      => by simp
  | x :: xs => by
    rw [List.ofFn_succ]
    exact congrArg (f x :: ·) (ofFn_listIdxFn_map f xs)

theorem listIdxFn_mem {α : Type _} : (xs : List α) → (i : Fin xs.length) → listIdxFn xs i ∈ xs
  | x :: _,  ⟨0, _⟩     => .head _
  | _ :: xs, ⟨k + 1, h⟩ => .tail _ (listIdxFn_mem xs ⟨k, Nat.lt_of_succ_lt_succ h⟩)

private theorem and_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

private theorem or_false_left {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by
  rw [ha] at h
  exact h

private theorem not_true_elim {a : Bool} (h : (!a) = true) : a = false := by
  cases a <;> cases h
  rfl

def checkAll {α : Type _} (p : α → Bool) : List α → Bool
  | []      => true
  | x :: xs => p x && checkAll p xs

theorem of_checkAll {α : Type _} {p : α → Bool} :
    {xs : List α} → checkAll p xs = true → ∀ x ∈ xs, p x = true
  | [],      _, _, hMem => nomatch hMem
  | _ :: _,  h, y, hMem => by
    have hAnd := and_true_elim h
    cases hMem with
    | head _      => exact hAnd.1
    | tail _ hSub => exact of_checkAll hAnd.2 y hSub

def checkPairTools (p₁ p₂ : CompPkg) : Bool :=
  (p₁.pkgId == p₂.pkgId) ||
  checkAll (fun b₁ => checkAll (fun b₂ => !(b₁.toolName == b₂.toolName)) p₂.toolBindings) p₁.toolBindings

def checkRoleTools (pkgs : List CompPkg) : Bool :=
  checkAll (fun p₁ => checkAll (fun p₂ => checkPairTools p₁ p₂) pkgs) pkgs

def checkRoleScopes (ceiling : List ToolScopeKind) (pkgs : List CompPkg) : Bool :=
  checkAll (fun pkg => checkAll (fun sk => ceiling.contains sk) pkg.effectiveScopes) pkgs

def checkPairMath (p₁ p₂ : CompPkg) : Bool :=
  match p₁.mathSys?, p₂.mathSys? with
  | some m₁, some m₂ => m₁.sysId == m₂.sysId
  | _,       _       => true

def checkRoleMath (pkgs : List CompPkg) : Bool :=
  checkAll (fun p₁ => checkAll (fun p₂ => checkPairMath p₁ p₂) pkgs) pkgs

def checkRoleRecipeOk (r : AssembledRole) : Bool :=
  checkRoleTools r.mountedPkgs &&
  (checkRoleScopes r.ceilingScopes r.mountedPkgs &&
   checkRoleMath r.mountedPkgs)

/-- Construct a `CertifiedRoleRecipe` (`DerivedFunctor` over `compPatchAtlas` & `forgetProseFunctor`)
    from `checkRoleRecipeOk role = true` (discharged by `rfl` on concrete roles). -/
def mkCertifiedRoleRecipeChecked (role : AssembledRole)
    (hOk : checkRoleRecipeOk role = true) : CertifiedRoleRecipe :=
  let h1 := and_true_elim hOk
  let h2 := and_true_elim h1.2
  mkCertifiedRoleRecipe role role.mountedPkgs.length (listIdxFn role.mountedPkgs)
    (ofFn_listIdxFn role.mountedPkgs)
    (fun i₁ i₂ tName b₁ b₂ hb₁ ht₁ hb₂ ht₂ => by
      have hp₁ := listIdxFn_mem role.mountedPkgs i₁
      have hp₂ := listIdxFn_mem role.mountedPkgs i₂
      have hPair : checkPairTools (listIdxFn role.mountedPkgs i₁) (listIdxFn role.mountedPkgs i₂) = true :=
        of_checkAll (of_checkAll h1.1 _ hp₁) _ hp₂
      unfold checkPairTools at hPair
      cases hId : ((listIdxFn role.mountedPkgs i₁).pkgId == (listIdxFn role.mountedPkgs i₂).pkgId) with
      | true => exact eq_of_beq hId
      | false =>
        have hDisj := or_false_left hPair hId
        have hNeB := not_true_elim (of_checkAll (of_checkAll hDisj b₁ hb₁) b₂ hb₂)
        have hSame : b₁.toolName = b₂.toolName := ht₁.trans ht₂.symm
        rw [hSame, beq_self_eq_true] at hNeB
        exact Bool.noConfusion hNeB)
    (fun i sk hSk =>
      of_checkAll (of_checkAll h2.1 _ (listIdxFn_mem role.mountedPkgs i)) sk hSk)
    (fun i₁ i₂ ms₁ ms₂ hm₁ hm₂ => by
      have hp₁ := listIdxFn_mem role.mountedPkgs i₁
      have hp₂ := listIdxFn_mem role.mountedPkgs i₂
      have hPair : checkPairMath (listIdxFn role.mountedPkgs i₁) (listIdxFn role.mountedPkgs i₂) = true :=
        of_checkAll (of_checkAll h2.2 _ hp₁) _ hp₂
      unfold checkPairMath at hPair
      rw [hm₁, hm₂] at hPair
      exact eq_of_beq hPair)

def allToolScopes : List ToolScopeKind :=
  [.metaPerception, .metaSrcEdit, .metaReferee, .metaWorkbench, .metaDeliverable, .metaOrch]

theorem mem_allToolScopes (sk : ToolScopeKind) : sk ∈ allToolScopes := by
  cases sk
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def checkPairNonEsc (parent child : AssembledRole) : Bool :=
  !(parent.allowedChildRoles.contains child.roleId) ||
  checkAll (fun sk => parent.ceilingScopes.contains sk || !(child.ceilingScopes.contains sk)) allToolScopes

def checkSystemNonEsc (roleRecs : List CertifiedRoleRecipe) : Bool :=
  checkAll (fun (r₁ : CertifiedRoleRecipe) =>
    checkAll (fun (r₂ : CertifiedRoleRecipe) => checkPairNonEsc r₁.role r₂.role) roleRecs) roleRecs

/-- Construct a `CertifiedSystemRecipe` (`DerivedFunctor` over `systemRoleAtlas`) from a list of
    `CertifiedRoleRecipe`s satisfying `checkSystemNonEsc roleRecs = true` (discharged by `rfl`). -/
def mkCertifiedSystemRecipeChecked
    (systemName : String)
    (roleRecs : List CertifiedRoleRecipe)
    (rootRole defaultLeafRole : String)
    (maxConcurrency : Nat := 4)
    (hNonEscOk : checkSystemNonEsc roleRecs = true) : CertifiedSystemRecipe :=
  let sys : AssembledSystem := {
    systemName      := systemName
    roles           := roleRecs.map CertifiedRoleRecipe.role
    rootRole        := rootRole
    defaultLeafRole := defaultLeafRole
    maxConcurrency  := maxConcurrency
  }
  mkCertifiedSystemRecipe sys roleRecs.length (listIdxFn roleRecs)
    (ofFn_listIdxFn_map CertifiedRoleRecipe.role roleRecs)
    (fun ov => by
      have hp := listIdxFn_mem roleRecs ov.parentIdx
      have hc := listIdxFn_mem roleRecs ov.childIdx
      have hPair : checkPairNonEsc (listIdxFn roleRecs ov.parentIdx).role
          (listIdxFn roleRecs ov.childIdx).role = true :=
        of_checkAll (of_checkAll hNonEscOk _ hp) _ hc
      unfold checkPairNonEsc at hPair
      rw [ov.isDelegated] at hPair
      have hScopes : checkAll (fun sk =>
          (listIdxFn roleRecs ov.parentIdx).role.ceilingScopes.contains sk ||
          !((listIdxFn roleRecs ov.childIdx).role.ceilingScopes.contains sk)) allToolScopes = true := hPair
      have hSk := of_checkAll hScopes ov.sk (mem_allToolScopes ov.sk)
      rw [ov.parentDenies] at hSk
      exact not_true_elim hSk)

end LojitaSys.Component.RecipeDecide
