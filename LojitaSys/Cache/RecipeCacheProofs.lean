import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaSys.Cache.Spec
import LojitaSys.Cache.Proofs
import LojitaSys.Resource.ElementSpec
import LojitaSys.Cache.RecipeCache

namespace LojitaSys.Cache.RecipeCacheProofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.Cache.Spec LojitaSys.Cache.Proofs
open LojitaSys.Resource.ElementSpec
open LojitaSys.Cache.RecipeCache

/- ## 1. Zero-Magic-Number `CaStore` Closure & Soundness Preservation Proofs -/

private theorem mem_eraseKey_iff' {α : Type} {k : ContentKey} {p : ContentKey × α}
    {xs : List (ContentKey × α)} :
    p ∈ eraseKey k xs ↔ p ∈ xs ∧ p.1 ≠ k := by
  induction xs with
  | nil => simp [eraseKey]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    dsimp only [eraseKey]
    by_cases hEq : (ek == k)
    · simp only [hEq, ↓reduceIte, ih, List.mem_cons]
      have hSame : ek = k := beq_iff_eq.mp hEq
      subst hSame
      constructor
      · intro ⟨hm, hne⟩; exact ⟨Or.inr hm, hne⟩
      · intro ⟨hm, hne⟩
        rcases hm with rfl | htl
        · exact absurd rfl hne
        · exact ⟨htl, hne⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      have hNe : ek ≠ k := fun h => hEq (beq_iff_eq.mpr h)
      constructor
      · rintro (rfl | ⟨hm, hne⟩)
        · exact ⟨Or.inl rfl, hNe⟩
        · exact ⟨Or.inr hm, hne⟩
      · rintro ⟨rfl | hm, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hne⟩

private theorem mem_allKeys_setKey' {α : Type} {k d : ContentKey} {v : α}
    {xs : List (ContentKey × α)} (hMem : d ∈ allKeys xs) :
    d ∈ allKeys (setKey k v xs) := by
  dsimp only [setKey, allKeys]
  by_cases hEq : d = k
  · subst hEq; exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    simp only [allKeys, List.mem_map] at hMem ⊢
    rcases hMem with ⟨p, hp, rfl⟩
    exact ⟨p, mem_eraseKey_iff'.mpr ⟨hp, hEq⟩, rfl⟩

private theorem lookupKey_eraseKey_some {α : Type} {k v : ContentKey} {e : α}
    {xs : List (ContentKey × α)} (h : lookupKey k (eraseKey v xs) = some e) :
    lookupKey k xs = some e ∧ k ≠ v := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    dsimp only [eraseKey] at h
    by_cases hEv : (ek == v)
    · simp only [hEv, ↓reduceIte] at h
      have ⟨hTl, hNe⟩ := ih h
      have hEkV : ek = v := beq_iff_eq.mp hEv
      subst hEkV
      have hNeB : (ek == k) = false := beq_eq_false_iff_ne.mpr hNe.symm
      exact ⟨by simp [lookupKey, hNeB, hTl], hNe⟩
    · simp only [hEv, Bool.false_eq_true, ↓reduceIte, lookupKey] at h ⊢
      by_cases hEk : (ek == k)
      · simp only [hEk, ↓reduceIte] at h ⊢
        have hEqK : ek = k := beq_iff_eq.mp hEk
        subst hEqK
        exact ⟨h, fun hKV => hEv (beq_iff_eq.mpr hKV)⟩
      · simp only [hEk, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h

theorem eraseKey_preserves_sound {Drv Art : Type} {eval : Drv → Art}
    {keyOf : Drv → ContentKey} {s : CaStore Art} (v : ContentKey)
    (hS : StoreSound eval keyOf s) :
    StoreSound eval keyOf { s with entries := eraseKey v s.entries } := by
  intro d e hGet
  exact hS d e (lookupKey_eraseKey_some hGet).1

private theorem lookupKey_touchClosure_val {α : Type} (s : CaStore α) (root k : ContentKey)
    (e : CaEntry α) (h : (s.touchClosure root).get? k = some e) :
    ∃ e₀, s.get? k = some e₀ ∧ e.val = e₀.val := by
  dsimp only [CaStore.get?, CaStore.touchClosure] at h ⊢
  generalize s.transitiveDeps root = deps at h
  generalize s.entries = xs at h ⊢
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    dsimp only [List.map] at h
    by_cases hR : (ek == root)
    · simp only [hR, ↓reduceIte, lookupKey] at h ⊢
      by_cases hK : (ek == k)
      · simp only [hK, ↓reduceIte] at h ⊢; injection h with hEq; subst hEq; exact ⟨ev, rfl, rfl⟩
      · simp only [hK, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h
    · simp only [hR, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hD : deps.contains ek
      · simp only [hD, ↓reduceIte, lookupKey] at h ⊢
        by_cases hK : (ek == k)
        · simp only [hK, ↓reduceIte] at h ⊢; injection h with hEq; subst hEq; exact ⟨ev, rfl, rfl⟩
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h
      · simp only [hD, Bool.false_eq_true, ↓reduceIte, lookupKey] at h ⊢
        by_cases hK : (ek == k)
        · simp only [hK, ↓reduceIte] at h ⊢; injection h with hEq; subst hEq; exact ⟨ev, rfl, rfl⟩
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h

theorem touchClosure_preserves_sound {Drv Art : Type} {eval : Drv → Art}
    {keyOf : Drv → ContentKey} (s : CaStore Art) (root : ContentKey)
    (hS : StoreSound eval keyOf s) :
    StoreSound eval keyOf (s.touchClosure root) := by
  intro d e hGet
  rcases lookupKey_touchClosure_val s root (keyOf d) e hGet with ⟨e₀, h0, hVal⟩
  exact hVal.trans (hS d e₀ h0)

private theorem setPinned_allKeys {α : Type} (xs : List (ContentKey × CaEntry α))
    (k : ContentKey) (pin : Bool) :
    allKeys (xs.map fun (ek, e) => if ek == k then (ek, { e with pinned := pin }) else (ek, e)) =
    allKeys xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, e⟩
    dsimp only [List.map, allKeys]
    by_cases h : (ek == k) <;> simp [h, allKeys] at ih ⊢ <;> exact ih

theorem setPinned_preserves_closed {α : Type} (s : CaStore α) (k : ContentKey) (pin : Bool)
    (hC : s.Closed) : (s.setPinned k pin).Closed := by
  intro p hp d hd
  dsimp only [CaStore.setPinned] at hp ⊢
  rw [setPinned_allKeys]
  rcases List.mem_map.mp hp with ⟨⟨ek, e⟩, hMem, rfl⟩
  by_cases h : (ek == k)
  · simp only [h, ↓reduceIte] at hd; exact hC (ek, e) hMem d hd
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hd; exact hC (ek, e) hMem d hd

theorem setPinned_preserves_sound {Drv Art : Type} {eval : Drv → Art}
    {keyOf : Drv → ContentKey} (s : CaStore Art) (k : ContentKey) (pin : Bool)
    (hS : StoreSound eval keyOf s) :
    StoreSound eval keyOf (s.setPinned k pin) := by
  intro d e hGet
  dsimp only [CaStore.get?, CaStore.setPinned] at hGet
  have hEx : ∃ e₀, s.get? (keyOf d) = some e₀ ∧ e.val = e₀.val := by
    dsimp only [CaStore.get?]
    generalize s.entries = xs at hGet ⊢
    induction xs with
    | nil => cases hGet
    | cons hd tl ih =>
      rcases hd with ⟨ek, ev⟩
      dsimp only [List.map] at hGet
      by_cases hP : (ek == k)
      · simp only [hP, ↓reduceIte, lookupKey] at hGet ⊢
        by_cases hK : (ek == keyOf d)
        · simp only [hK, ↓reduceIte] at hGet ⊢; injection hGet with hEq; subst hEq; exact ⟨ev, rfl, rfl⟩
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hGet ⊢; exact ih hGet
      · simp only [hP, Bool.false_eq_true, ↓reduceIte, lookupKey] at hGet ⊢
        by_cases hK : (ek == keyOf d)
        · simp only [hK, ↓reduceIte] at hGet ⊢; injection hGet with hEq; subst hEq; exact ⟨ev, rfl, rfl⟩
        · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hGet ⊢; exact ih hGet
  rcases hEx with ⟨e₀, h0, hVal⟩
  exact hVal.trans (hS d e₀ h0)

theorem insertClosed_preserves_closed {α : Type} (s : CaStore α) (entry : CaEntry α)
    (hClosed : s.Closed)
    (hDeps : ∀ d ∈ entry.deps, d ∈ allKeys s.entries ∨ d = entry.key) :
    (insertClosed s entry).Closed := by
  dsimp only [insertClosed]
  let entry' : CaEntry α := { entry with lastTouch := s.tick + 1 }
  let s1 : CaStore α := {
    tick := s.tick + 1
    entries := setKey entry'.key entry' s.entries
    liveHeads := setSlot entry'.slotName entry'.key s.liveHeads
  }
  have hS1 : s1.Closed := by
    intro p hp d hd
    dsimp only [s1, setKey] at hp
    rcases List.mem_cons.mp hp with rfl | hErase
    · rcases hDeps d hd with hIn | hSelf
      · exact mem_allKeys_setKey' hIn
      · rw [hSelf]; exact List.mem_cons_self
    · have ⟨hOrig, _⟩ := mem_eraseKey_iff'.mp hErase
      exact mem_allKeys_setKey' (hClosed p hOrig d hd)
  exact touchClosure_preserves_closed s1 entry'.key hS1

theorem insertClosed_preserves_sound {Drv Art : Type} {eval : Drv → Art}
    {keyOf : Drv → ContentKey}
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (s : CaStore Art) (d₀ : Drv) (entry : CaEntry Art)
    (hS : StoreSound eval keyOf s) (hEK : entry.key = keyOf d₀) (hEV : entry.val = eval d₀) :
    StoreSound eval keyOf (insertClosed s entry) := by
  dsimp only [insertClosed]
  let entry' : CaEntry Art := { entry with lastTouch := s.tick + 1 }
  let s1 : CaStore Art := {
    tick := s.tick + 1
    entries := setKey entry'.key entry' s.entries
    liveHeads := setSlot entry'.slotName entry'.key s.liveHeads
  }
  have hS1 : StoreSound eval keyOf s1 := by
    intro d e hGet
    dsimp only [CaStore.get?, s1, setKey, lookupKey] at hGet
    by_cases hEq : (entry'.key == keyOf d)
    · simp only [hEq, ↓reduceIte] at hGet
      injection hGet with hE
      subst hE
      exact hEV.trans (hKey d₀ d (hEK.symm.trans (beq_iff_eq.mp hEq)))
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hGet
      exact hS d e (lookupKey_eraseKey_some hGet).1
  exact touchClosure_preserves_sound s1 entry'.key hS1

/- ## 2. Certified `SoundStore` Operations & Multi-Port `NixBase.lift` (`nixL1L2Cat`) -/

def commitSoundVal {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (st : SoundStore eval keyOf) (d : Drv) (v : Art) (hv : v = eval d) :
    SoundStore eval keyOf :=
  let deps := depsOf d
  if hReady : deps.all (fun dk => (allKeys st.1.entries).contains dk || dk == keyOf d) = true then
    let entry : CaEntry Art := {
      key      := keyOf d
      slotName := slotOf d
      deps     := deps
      val      := v
    }
    have hDeps : ∀ dep ∈ entry.deps, dep ∈ allKeys st.1.entries ∨ dep = entry.key := by
      intro dep hMem
      have hB := (List.all_eq_true.mp hReady) dep hMem
      rcases (Bool.or_eq_true _ _).mp hB with hIn | hSelf
      · exact Or.inl (List.contains_iff_mem.mp hIn)
      · exact Or.inr (beq_iff_eq.mp hSelf)
    ⟨insertClosed st.1 entry,
     insertClosed_preserves_closed st.1 entry st.2.1 hDeps,
     insertClosed_preserves_sound hKey st.1 d entry st.2.2 rfl hv⟩
  else
    st

theorem applyEvictStrategy_preserves_closed {α : Type} (strat : EvictStrategy α)
    (s s' : CaStore α) (k : ContentKey)
    (hClosed : s.Closed)
    (hEv : applyEvictStrategy strat s = some (k, s')) :
    s'.Closed := by
  dsimp only [applyEvictStrategy] at hEv
  cases hPick : strat s with
  | none => rw [hPick] at hEv; cases hEv
  | some cand =>
    rcases cand with ⟨vk, hNoRef, _⟩
    rw [hPick] at hEv
    dsimp only at hEv
    injection hEv with hPair
    have hK : vk = k := congrArg Prod.fst hPair
    have hS : { s with entries := eraseKey vk s.entries } = s' := congrArg Prod.snd hPair
    subst hK; subst hS
    exact eraseKey_preserves_closed_of_no_referrer s vk hClosed hNoRef

def evictSound {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (evict : EvictStrategy Art) (st : SoundStore eval keyOf) : SoundStore eval keyOf :=
  match hEv : applyEvictStrategy evict st.1 with
  | none => st
  | some (k, s') =>
      have hS' : StoreSound eval keyOf s' := by
        dsimp only [applyEvictStrategy] at hEv
        cases hPick : evict st.1 with
        | none => rw [hPick] at hEv; cases hEv
        | some cand =>
          rcases cand with ⟨vk, _, _⟩
          rw [hPick] at hEv
          injection hEv with hPair
          have hEq : { st.1 with entries := eraseKey vk st.1.entries } = s' :=
            congrArg Prod.snd hPair
          subst hEq
          exact eraseKey_preserves_sound vk st.2.2
      ⟨s', applyEvictStrategy_preserves_closed evict st.1 s' k st.2.1 hEv, hS'⟩

def touchSound {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (st : SoundStore eval keyOf) (k : ContentKey) : SoundStore eval keyOf :=
  ⟨st.1.touchClosure k,
   touchClosure_preserves_closed st.1 k st.2.1,
   touchClosure_preserves_sound st.1 k st.2.2⟩

def pinSound {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (st : SoundStore eval keyOf) (k : ContentKey) (pin : Bool) : SoundStore eval keyOf :=
  ⟨st.1.setPinned k pin,
   setPinned_preserves_closed st.1 k pin st.2.1,
   setPinned_preserves_sound st.1 k pin st.2.2⟩

/-- Pure `3 → 3` two-tier Nix evaluation step over separate `(l1, l2, d)` ports:
    L1 hit → touch L1; L2 hit → hydrate L1 directly from `e.val` (zero `eval d` recompute);
    miss → compute `eval d` and commit to both L2 and L1. -/
def nixL1L2EvalStep {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (l1 l2 : SoundStore eval keyOf) (d : Drv) :
    SoundStore eval keyOf × SoundStore eval keyOf × Art :=
  match l1.1.get? (keyOf d) with
  | some e => (touchSound l1 (keyOf d), l2, e.val)
  | none   =>
    match hL2 : l2.1.get? (keyOf d) with
    | some e =>
        have hVal : e.val = eval d := l2.2.2 d e hL2
        (commitSoundVal hKey slotOf depsOf l1 d e.val hVal, touchSound l2 (keyOf d), e.val)
    | none   =>
        (commitSoundVal hKey slotOf depsOf l1 d (eval d) rfl,
         commitSoundVal hKey slotOf depsOf l2 d (eval d) rfl,
         eval d)

theorem nixL1L2EvalStep_sound {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (l1 l2 : SoundStore eval keyOf) (d : Drv) :
    (nixL1L2EvalStep hKey slotOf depsOf l1 l2 d).2.2 = eval d := by
  dsimp only [nixL1L2EvalStep]
  cases hL1 : l1.1.get? (keyOf d) with
  | some e => exact l1.2.2 d e hL1
  | none   =>
    dsimp only
    split
    · rename_i e hL2; exact l2.2.2 d e hL2
    · rfl

/-- Operational L2 reuse witness: when absent from L1 (e.g., after `gcL1`) but cached in L2,
    `nixL1L2EvalStep` returns the L2 artifact directly (equal to `eval d`). -/
theorem nixL1L2EvalStep_hit_from_l2 {Drv Art : Type} {eval : Drv → Art} {keyOf : Drv → ContentKey}
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (l1 l2 : SoundStore eval keyOf) (d : Drv) (e : CaEntry Art)
    (hMissL1 : l1.1.get? (keyOf d) = none)
    (hHitL2  : l2.1.get? (keyOf d) = some e) :
    (nixL1L2EvalStep hKey slotOf depsOf l1 l2 d).2.2 = e.val ∧ e.val = eval d := by
  dsimp only [nixL1L2EvalStep]
  rw [hMissL1]
  dsimp only
  split
  · rename_i e' hL2'
    rw [hHitL2] at hL2'
    injection hL2' with hEq
    subst hEq
    exact ⟨rfl, l2.2.2 d e hHitL2⟩
  · rename_i hNone
    rw [hHitL2] at hNone
    cases hNone

/-- Multi-port `ColorTree` lifting `NixBase` with separate `.l1` and `.l2` `SoundStore` ports. -/
def nixL1L2Sub {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey) :
    NixPort → ColorTree.{0, 0}
  | .l1  => ColorTree.mono (SoundStore eval keyOf) _root_.id
  | .l2  => ColorTree.mono (SoundStore eval keyOf) _root_.id
  | .drv => ColorTree.mono Drv _root_.id
  | .art => ColorTree.mono Art _root_.id

abbrev NixL1L2Tree {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey) : ColorTree.{0, 0} :=
  .color NixPort (nixL1L2Sub eval keyOf)

def nixL1L2LiftSpec {Drv Art : Type}
    (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (evictL1 : EvictStrategy Art) : LiftSpec.{0, 0} NixBase where
  subColor := nixL1L2Sub eval keyOf
  objCat := fun
    | .l1  => ColoredPolycategory.ofType (SoundStore eval keyOf) PEmpty PEmpty.elim
    | .l2  => ColoredPolycategory.ofType (SoundStore eval keyOf) PEmpty PEmpty.elim
    | .drv => ColoredPolycategory.ofType Drv PEmpty PEmpty.elim
    | .art => ColoredPolycategory.ofType Art PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .evalDrv, _ =>
        .mk (SoundStore eval keyOf × SoundStore eval keyOf × Drv) fun ⟨l1, l2, d⟩ =>
          let (l1', l2', a) := nixL1L2EvalStep hKey slotOf depsOf l1 l2 d
          .base (nixTripleFib (sub := nixL1L2Sub eval keyOf) .l1 .l2 .drv l1 l2 d,
                 nixTripleFib (sub := nixL1L2Sub eval keyOf) .l1 .l2 .art l1' l2' a)
    | .gcL1, _ =>
        .mk (SoundStore eval keyOf) fun l1 =>
          .base (nixUnitFib (sub := nixL1L2Sub eval keyOf) .l1 l1,
                 nixUnitFib (sub := nixL1L2Sub eval keyOf) .l1 (evictSound evictL1 l1))
    | .pinL2, _ =>
        .mk (SoundStore eval keyOf × ContentKey) fun ⟨l2, k⟩ =>
          .base (nixUnitFib (sub := nixL1L2Sub eval keyOf) .l2 l2,
                 nixUnitFib (sub := nixL1L2Sub eval keyOf) .l2 (pinSound l2 k true))
    | .unpinL2, _ =>
        .mk (SoundStore eval keyOf × ContentKey) fun ⟨l2, k⟩ =>
          .base (nixUnitFib (sub := nixL1L2Sub eval keyOf) .l2 l2,
                 nixUnitFib (sub := nixL1L2Sub eval keyOf) .l2 (pinSound l2 k false))

/-- Two-tier NixOS content-addressed cache polycategory (built directly via `NixBase.lift`). -/
def nixL1L2Cat {Drv Art : Type}
    (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (evictL1 : EvictStrategy Art) :
    ColoredPolycategory.{0, 0} (NixL1L2Tree eval keyOf) :=
  NixBase.lift (nixL1L2LiftSpec eval keyOf hKey slotOf depsOf evictL1)

/- ## 3. Non-Vacuous `ColorFunctor` Cache Transparency & Mechanism-1 `.lift` Recipe -/

def forgetL1L2Cm {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey) :
    ColorMap.{0, 0} (NixL1L2Tree eval keyOf) (NixPureTree Drv Art) :=
  .color _root_.id fun
    | .l1  => .color (fun _ => PUnit.unit) (fun s => .point s PUnit.unit)
    | .l2  => .color (fun _ => PUnit.unit) (fun s => .point s PUnit.unit)
    | .drv => ColorMap.id (ColorTree.mono Drv _root_.id)
    | .art => ColorMap.id (ColorTree.mono Art _root_.id)

/-- Non-vacuous `ColorFunctor` forgetting both `.l1` and `.l2` Nix stores into `nixPureCat`:
    `PolyArrowMap` on `.evalDrv` strictly enforces `nixL1L2EvalStep_sound` on `.art`. -/
def forgetL1L2ToPure {Drv Art : Type}
    (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (evictL1 : EvictStrategy Art) :
    BundledColorFunctor (nixL1L2Cat eval keyOf hKey slotOf depsOf evictL1) (nixPureCat eval) :=
  let cm := forgetL1L2Cm eval keyOf
  ⟨cm, .color
    (fun
      | .l1  => .color (fun s => .point s PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .l2  => .color (fun s => .point s PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .drv => ColorFunctor.id (ColoredPolycategory.ofType Drv PEmpty PEmpty.elim)
      | .art => ColorFunctor.id (ColoredPolycategory.ofType Art PEmpty PEmpty.elim))
    _root_.id
    (fun
      | ⟨.evalDrv, .unit⟩ =>
          .lifted cm.sub cm.sub NixOp.evalDrv.edge
            (.mk (fun ⟨_, _, d⟩ => d) fun ⟨l1, l2, d⟩ =>
              .baseOfEq _ _ (Prod.ext
                (Sigma.ext rfl (heq_of_eq (funext fun
                  | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr PUnit.unit => rfl)))
                (Sigma.ext rfl (heq_of_eq (funext fun
                  | .inl ⟨false⟩ => rfl
                  | .inl ⟨true⟩  => rfl
                  | .inr PUnit.unit =>
                      congrArg (fun a => (⟨.inr PUnit.unit, a⟩ : FiberObj (nixPureSub Drv Art) (tripleBnd .l1 .l2 .art)))
                        (nixL1L2EvalStep_sound hKey slotOf depsOf l1 l2 d))))))
      | ⟨.gcL1, .unit⟩ =>
          .lifted cm.sub cm.sub NixOp.gcL1.edge (.mk (fun _ => PUnit.unit) fun _ => .baseOfEq _ _ rfl)
      | ⟨.pinL2, .unit⟩ =>
          .lifted cm.sub cm.sub NixOp.pinL2.edge (.mk (fun _ => PUnit.unit) fun _ => .baseOfEq _ _ rfl)
      | ⟨.unpinL2, .unit⟩ =>
          .lifted cm.sub cm.sub NixOp.unpinL2.edge (.mk (fun _ => PUnit.unit) fun _ => .baseOfEq _ _ rfl))⟩

/-- Mechanism-1 `.lift` recipe deriving `forgetL1L2ToPure` over the pure base identity `NixBase`. -/
def nixBaseProj {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (evictL1 : EvictStrategy Art) :
    BundledColorFunctor (nixL1L2Cat eval keyOf hKey slotOf depsOf evictL1) (nixPureCat eval) :=
  forgetL1L2ToPure eval keyOf hKey slotOf depsOf evictL1

def nixL1L2Derived {Drv Art : Type}
    (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (hKey : ∀ d₁ d₂, keyOf d₁ = keyOf d₂ → eval d₁ = eval d₂)
    (slotOf : Drv → String) (depsOf : Drv → List ContentKey)
    (evictL1 : EvictStrategy Art) :
    DerivedFunctor (nixL1L2Cat eval keyOf hKey slotOf depsOf evictL1) (nixPureCat eval) :=
  let f := forgetL1L2ToPure eval keyOf hKey slotOf depsOf evictL1
  DerivedFunctor.ofLift f (.id (nixPureCat eval)) (DerivedFunctor.id (nixPureCat eval)) f
    (functorSquareOfColorMapEq _ _ _ _ ((ColorMap.id_comp _).trans (ColorMap.id_comp _).symm))

/- ## 4. Direct NixOS Early-Cutoff Theorems on `LojitaKernel.Recipe` & `TransportPlan` -/

theorem keep_drvKey_eq.{u, w} (rh : RecipeHash.{u, w})
    {c₁ c₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {f : BundledColorFunctor E₁ E₂} (r : Recipe.{u, w} f) :
    rh.drvKey (TransportPlan.keep r).apply.recipe = rh.drvKey r ∧
    rh.directDeps (TransportPlan.keep r).apply.recipe = rh.directDeps r :=
  ⟨rfl, rfl⟩

theorem transportPlan_apply_ifaceKey_eq.{u, w} (rh : RecipeHash.{u, w})
    {c₁ c₂ c'₁ c'₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    {E'₁ : ColoredPolycategory.{u, w} c'₁} {E'₂ : ColoredPolycategory.{u, w} c'₂}
    {f : BundledColorFunctor E₁ E₂} {r : Recipe.{u, w} f} {cm' : ColorMap c'₁ c'₂}
    (plan : TransportPlan.{u, w} r E'₁ E'₂ cm') :
    rh.ifaceKey plan.apply.eval = rh.cmKey cm' :=
  congrArg rh.cmKey plan.apply_colorMap

/-- Mechanism-1 vertical Early Cutoff (upper refactor): invariant base projection preserves
    `directDeps` (`[rh.drvKey base]`) and base projection digest — zero base recomputation. -/
theorem liftCutoff_preserves_base_dep.{u, w} (rh : RecipeHash.{u, w})
    {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    (base : DerivedFunctor B₁ B₂) {upper : BundledColorFunctor E₁ E₂}
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor)
    (upper' : BundledColorFunctor E₁ E₂)
    (hProj : p₂.colorMap.comp upper'.colorMap = p₂.colorMap.comp upper.colorMap) :
    rh.directDeps (liftEarlyCutoff p₁ p₂ base comm upper' hProj).recipe =
      rh.directDeps (DerivedFunctor.ofLift p₁ p₂ base upper comm).recipe ∧
    rh.cmKey (p₂.colorMap.comp (liftEarlyCutoff p₁ p₂ base comm upper' hProj).eval.colorMap) =
      rh.cmKey (p₂.colorMap.comp upper.colorMap) :=
  ⟨rfl, congrArg rh.cmKey hProj⟩

/-- Mechanism-1 vertical Early Cutoff (base refactor): refactoring `base ⇝ base'` with invariant
    `ColorMap` keeps `ifaceKey` identical and reuses `upper` untouched. -/
def liftBaseRefactorEarlyCutoff.{u, w} {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    {base : DerivedFunctor B₁ B₂} (base' : DerivedFunctor B₁ B₂)
    {upper : BundledColorFunctor E₁ E₂}
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor)
    (hBaseCm : base'.eval.colorMap = base.eval.colorMap) :
    DerivedFunctor E₁ E₂ :=
  DerivedFunctor.ofLift p₁ p₂ base' upper
    (functorSquareOfColorMapEq _ _ _ _
      ((colorMapEqOfFunctorSquare comm).trans (congrArg (·.comp p₁.colorMap) hBaseCm.symm)))

theorem liftBaseRefactor_preserves_iface.{u, w} (rh : RecipeHash.{u, w})
    {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    {base : DerivedFunctor B₁ B₂} (base' : DerivedFunctor B₁ B₂)
    {upper : BundledColorFunctor E₁ E₂}
    (comm : FunctorSquareCommutes upper.functor base.eval.functor p₁.functor p₂.functor)
    (hBaseCm : base'.eval.colorMap = base.eval.colorMap) :
    rh.ifaceKey base'.eval = rh.ifaceKey base.eval ∧
    (liftBaseRefactorEarlyCutoff p₁ p₂ base' comm hBaseCm).eval = upper :=
  ⟨congrArg rh.cmKey hBaseCm, rfl⟩

/-- Mechanism-2 horizontal Early Cutoff: refactoring ANY patches internally while keeping their
    `ColorMap`s invariant preserves `RecipeHash.compatKey` identically — ZERO `StackCompat` re-check! -/
theorem descentEarlyCutoff_compatKey_eq.{u, w} (rh : RecipeHash.{u, w})
    {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) {Dcat : ColoredPolycategory.{u, w} cD}
    (patches patches' : (i : I) → DerivedFunctor (A.patch i) Dcat)
    (hCm : ∀ i, (patches' i).eval.colorMap = (patches i).eval.colorMap) :
    rh.compatKey A (fun i => (patches' i).eval.colorMap) =
    rh.compatKey A (fun i => (patches i).eval.colorMap) := by
  have hF : (fun i => rh.cmKey (patches' i).eval.colorMap) =
            (fun i => rh.cmKey (patches i).eval.colorMap) :=
    funext fun i => congrArg rh.cmKey (hCm i)
  dsimp only [RecipeHash.compatKey]
  rw [hF]

end LojitaSys.Cache.RecipeCacheProofs
