import LojitaSys.Cache.Spec

namespace LojitaSys.Cache.Proofs
open LojitaSys.Cache.Spec

/- ## 1. Nix Closure Completeness Invariant (`CaStore.Closed`) -/

private theorem mem_eraseKey_iff {α : Type} {k : ContentKey} {p : ContentKey × α}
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

private theorem mem_allKeys_eraseKey_of_ne {α : Type} {k d : ContentKey}
    {xs : List (ContentKey × α)} (hMem : d ∈ allKeys xs) (hNe : d ≠ k) :
    d ∈ allKeys (eraseKey k xs) := by
  simp only [allKeys, List.mem_map] at hMem ⊢
  rcases hMem with ⟨p, hp, rfl⟩
  exact ⟨p, mem_eraseKey_iff.mpr ⟨hp, hNe⟩, rfl⟩

private theorem mem_allKeys_setKey {α : Type} {k d : ContentKey} {v : α}
    {xs : List (ContentKey × α)} (hMem : d ∈ allKeys xs) :
    d ∈ allKeys (setKey k v xs) := by
  dsimp only [setKey, allKeys]
  by_cases hEq : d = k
  · subst hEq; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (mem_allKeys_eraseKey_of_ne hMem hEq)

/-- Core Nix GC closure preservation theorem: erasing any key `victim` with zero live referrers
    (`hasReferrer s victim = false`) preserves `CaStore.Closed`. -/
theorem eraseKey_preserves_closed_of_no_referrer {α : Type} (s : CaStore α) (victim : ContentKey)
    (hClosed : s.Closed) (hNoRef : s.hasReferrer victim = false) :
    ({ s with entries := eraseKey victim s.entries } : CaStore α).Closed := by
  intro p hp d hd
  have ⟨hpOrig, hpNe⟩ := mem_eraseKey_iff.mp hp
  have hdOrig : d ∈ allKeys s.entries := hClosed p hpOrig d hd
  have hdNe : d ≠ victim := by
    intro hEq
    subst hEq
    have hAny : s.hasReferrer d = true := by
      dsimp only [CaStore.hasReferrer]
      rw [List.any_eq_true]
      refine ⟨p, hpOrig, ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨hpNe, hd⟩
    rw [hNoRef] at hAny
    cases hAny
  exact mem_allKeys_eraseKey_of_ne hdOrig hdNe

/- ## 2. Leaf-Only & Dead-Draft-First Victim Guarantees -/

private theorem pickLeafVictimAux_valid {α : Type} (s : CaStore α)
    (xs : List (ContentKey × CaEntry α)) (best : Option (CaEntry α))
    (hBest : ∀ b, best = some b → s.isEvictableLeaf b = true) :
    ∀ v, pickLeafVictimAux s xs best = some v → s.isEvictableLeaf v = true := by
  induction xs generalizing best with
  | nil =>
    intro v hv
    dsimp only [pickLeafVictimAux] at hv
    exact hBest v hv
  | cons hd tl ih =>
    rcases hd with ⟨ek, e⟩
    intro v hv
    dsimp only [pickLeafVictimAux] at hv
    by_cases hCand : (ek == e.key && s.isEvictableLeaf e) = true
    · simp only [hCand, ↓reduceIte] at hv
      have hEv : s.isEvictableLeaf e = true := (Bool.and_eq_true _ _).mp hCand |>.2
      apply ih _ _ v hv
      intro b hb
      cases best with
      | none =>
        injection hb with hb'
        subst hb'
        exact hEv
      | some b0 =>
        dsimp only at hb
        by_cases hBet : s.betterVictim e b0 = true
        · simp only [hBet, ↓reduceIte] at hb
          injection hb with hb'
          subst hb'
          exact hEv
        · simp only [hBet, Bool.false_eq_true, ↓reduceIte] at hb
          injection hb with hb'
          subst hb'
          exact hBest b0 rfl
    · simp only [hCand, Bool.false_eq_true, ↓reduceIte] at hv
      exact ih best hBest v hv

private theorem eq_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

/-- No entry referenced by any live downstream module is EVER evicted by `evictOneLeaf`. -/
theorem evictOneLeaf_never_evicts_dep {α : Type} (s : CaStore α) (vk : ContentKey) (s' : CaStore α)
    (hEv : s.evictOneLeaf = some (vk, s')) :
    s.hasReferrer vk = false := by
  dsimp only [CaStore.evictOneLeaf] at hEv
  cases hPick : pickLeafVictimAux s s.entries none with
  | none => rw [hPick] at hEv; cases hEv
  | some v =>
    rw [hPick] at hEv
    injection hEv with hPair
    have hKey : v.key = vk := congrArg Prod.fst hPair
    subst hKey
    have hLeaf := pickLeafVictimAux_valid s s.entries none (fun _ h => by cases h) v hPick
    dsimp only [CaStore.isEvictableLeaf] at hLeaf
    have hNotRef : (!s.hasReferrer v.key) = true := (Bool.and_eq_true _ _).mp hLeaf |>.2
    exact eq_false_of_not_true hNotRef

/-- No pinned Nix GC root is EVER evicted by `evictOneLeaf`. -/
theorem evictOneLeaf_never_evicts_pinned {α : Type} (s : CaStore α) (v : CaEntry α)
    (hPick : pickLeafVictimAux s s.entries none = some v) :
    v.pinned = false := by
  have hLeaf := pickLeafVictimAux_valid s s.entries none (fun _ h => by cases h) v hPick
  dsimp only [CaStore.isEvictableLeaf] at hLeaf
  have hNotPin : (!v.pinned) = true := (Bool.and_eq_true _ _).mp hLeaf |>.1
  exact eq_false_of_not_true hNotPin

/-- Single-step Nix leaf eviction strictly preserves `CaStore.Closed`. -/
theorem evictOneLeaf_preserves_closed {α : Type} (s : CaStore α) (vk : ContentKey) (s' : CaStore α)
    (hClosed : s.Closed) (hEv : s.evictOneLeaf = some (vk, s')) :
    s'.Closed := by
  have hNoRef := evictOneLeaf_never_evicts_dep s vk s' hEv
  dsimp only [CaStore.evictOneLeaf] at hEv
  cases hPick : pickLeafVictimAux s s.entries none with
  | none => rw [hPick] at hEv; cases hEv
  | some v =>
    rw [hPick] at hEv
    injection hEv with hPair
    have hKey : v.key = vk := congrArg Prod.fst hPair
    have hSt : { s with entries := eraseKey v.key s.entries } = s' := congrArg Prod.snd hPair
    subst hKey
    subst hSt
    exact eraseKey_preserves_closed_of_no_referrer s v.key hClosed hNoRef

private theorem gcToTargetAux_preserves_closed {α : Type} (fuel : Nat) (s : CaStore α)
    (target : Nat) (acc : List ContentKey) (hClosed : s.Closed) :
    (gcToTargetAux fuel s target acc).1.Closed := by
  induction fuel generalizing s acc with
  | zero => exact hClosed
  | succ f ih =>
    dsimp only [gcToTargetAux]
    by_cases hLen : s.entries.length <= target
    · simp only [hLen, ↓reduceIte]; exact hClosed
    · simp only [hLen, ↓reduceIte]
      cases hEv : s.evictOneLeaf with
      | none => exact hClosed
      | some p =>
        rcases p with ⟨vk, s'⟩
        exact ih s' (vk :: acc) (evictOneLeaf_preserves_closed s vk s' hClosed hEv)

/-- Multi-step reverse-topological Nix GC preserves `CaStore.Closed` for ANY target budget. -/
theorem gcToTarget_preserves_closed {α : Type} (s : CaStore α) (target : Nat)
    (hClosed : s.Closed) :
    (s.gcToTarget target).1.Closed :=
  gcToTargetAux_preserves_closed s.entries.length s target [] hClosed

/- ## 3. Eager Dead-Draft Reclamation & `touchClosure` / `put` Closure Preservation -/

private theorem pickDeadDraftForSlotAux_valid {α : Type} (s : CaStore α) (slot : String)
    (xs : List (ContentKey × CaEntry α)) (best : Option (CaEntry α))
    (hBest : ∀ b, best = some b → s.isEvictableLeaf b = true) :
    ∀ v, pickDeadDraftForSlotAux s slot xs best = some v → s.isEvictableLeaf v = true := by
  induction xs generalizing best with
  | nil =>
    intro v hv
    dsimp only [pickDeadDraftForSlotAux] at hv
    exact hBest v hv
  | cons hd tl ih =>
    rcases hd with ⟨ek, e⟩
    intro v hv
    dsimp only [pickDeadDraftForSlotAux] at hv
    by_cases hCand : (ek == e.key && e.slotName == slot && s.isDeadDraft e) = true
    · simp only [hCand, ↓reduceIte] at hv
      have hDead : s.isDeadDraft e = true := (Bool.and_eq_true _ _).mp hCand |>.2
      have hEv : s.isEvictableLeaf e = true := (Bool.and_eq_true _ _).mp hDead |>.2
      apply ih _ _ v hv
      intro b hb
      cases best with
      | none =>
        injection hb with hb'
        subst hb'
        exact hEv
      | some b0 =>
        dsimp only at hb
        by_cases hLt : e.lastTouch < b0.lastTouch
        · simp only [hLt, ↓reduceIte] at hb
          injection hb with hb'
          subst hb'
          exact hEv
        · simp only [hLt, ↓reduceIte] at hb
          injection hb with hb'
          subst hb'
          exact hBest b0 rfl
    · simp only [hCand, Bool.false_eq_true, ↓reduceIte] at hv
      exact ih best hBest v hv

private theorem reclaimSlotDraftsAux_preserves_closed {α : Type} (slot : String) (keepMax : Nat)
    (fuel : Nat) (s : CaStore α) (acc : List ContentKey) (hClosed : s.Closed) :
    (reclaimSlotDraftsAux slot keepMax fuel s acc).1.Closed := by
  induction fuel generalizing s acc with
  | zero => exact hClosed
  | succ f ih =>
    dsimp only [reclaimSlotDraftsAux]
    by_cases hCnt : countDeadDraftsForSlot s slot <= keepMax
    · simp only [hCnt, ↓reduceIte]; exact hClosed
    · simp only [hCnt, ↓reduceIte]
      cases hPick : pickDeadDraftForSlotAux s slot s.entries none with
      | none => exact hClosed
      | some v =>
        have hLeaf := pickDeadDraftForSlotAux_valid s slot s.entries none (fun _ h => by cases h) v hPick
        have hNoRef : s.hasReferrer v.key = false :=
          eq_false_of_not_true ((Bool.and_eq_true _ _).mp hLeaf |>.2)
        exact ih { s with entries := eraseKey v.key s.entries } (v.key :: acc)
          (eraseKey_preserves_closed_of_no_referrer s v.key hClosed hNoRef)

/-- Eager superseded-draft reclamation strictly preserves `CaStore.Closed`. -/
theorem reclaimDeadDrafts_preserves_closed {α : Type} (s : CaStore α) (slot : String)
    (keepMax : Nat) (hClosed : s.Closed) :
    (s.reclaimDeadDrafts slot keepMax).1.Closed :=
  reclaimSlotDraftsAux_preserves_closed slot keepMax s.entries.length s [] hClosed

/-- Reverse-order transitive dependency touch preserves `CaStore.Closed` (only updates ticks/hits). -/
theorem touchClosure_preserves_closed {α : Type} (s : CaStore α) (root : ContentKey)
    (hClosed : s.Closed) :
    (s.touchClosure root).Closed := by
  intro p hp d hd
  dsimp only [CaStore.touchClosure] at hp ⊢
  rw [List.mem_map] at hp
  rcases hp with ⟨⟨ek, e⟩, hOrig, rfl⟩
  have hDepsEq : (if ek == root then (ek, { e with lastTouch := s.tick + 1, hits := e.hits + 1 })
      else if (s.transitiveDeps root).contains ek then (ek, { e with lastTouch := s.tick + 2, hits := e.hits + 1 })
      else (ek, e)).2.deps = e.deps := by
    split
    · rfl
    · split <;> rfl
  rw [hDepsEq] at hd
  have hdOrig : d ∈ allKeys s.entries := hClosed (ek, e) hOrig d hd
  simp only [allKeys, List.mem_map] at hdOrig ⊢
  rcases hdOrig with ⟨⟨dk, de⟩, hDkOrig, hEq⟩
  dsimp only at hEq
  subst hEq
  refine ⟨_, ⟨(dk, de), hDkOrig, rfl⟩, ?_⟩
  split
  · rfl
  · split <;> rfl

/-- Full `CaStore.put` (insert + reverse-order dependency touch + dead-draft reclaim + leaf GC)
    strictly preserves `CaStore.Closed` whenever all direct deps of `entry` are already cached. -/
theorem put_preserves_closed {α : Type} (s : CaStore α) (entry : CaEntry α) (cfg : CacheConfig)
    (hClosed : s.Closed)
    (hDeps : ∀ d ∈ entry.deps, d ∈ allKeys s.entries ∨ d = entry.key) :
    (s.put entry cfg).1.Closed := by
  dsimp only [CaStore.put]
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
      · exact mem_allKeys_setKey hIn
      · rw [hSelf]; exact List.mem_cons_self
    · have ⟨hOrig, _⟩ := mem_eraseKey_iff.mp hErase
      exact mem_allKeys_setKey (hClosed p hOrig d hd)
  have hS2 : (s1.touchClosure entry'.key).Closed := touchClosure_preserves_closed s1 entry'.key hS1
  have hS3 : ((s1.touchClosure entry'.key).reclaimDeadDrafts entry'.slotName cfg.maxDeadDraftsPerSlot).1.Closed :=
    reclaimDeadDrafts_preserves_closed _ _ _ hS2
  split
  · exact gcToTarget_preserves_closed _ cfg.maxEntries hS3
  · exact hS3

/- ## 4. Dead-Draft Priority Guarantee & Derivation Key Symmetry -/

private theorem pickLeafVictimAux_nonHead_sticky {α : Type} (s : CaStore α)
    (xs : List (ContentKey × CaEntry α)) (b : CaEntry α) (hNonHead : s.isLiveHead b = false) :
    ∃ v, pickLeafVictimAux s xs (some b) = some v ∧ s.isLiveHead v = false := by
  induction xs generalizing b with
  | nil => exact ⟨b, rfl, hNonHead⟩
  | cons hd tl ih =>
    rcases hd with ⟨ek, e⟩
    dsimp only [pickLeafVictimAux]
    by_cases hCand : (ek == e.key && s.isEvictableLeaf e) = true
    · simp only [hCand, ↓reduceIte]
      by_cases hBet : s.betterVictim e b = true
      · simp only [hBet, ↓reduceIte]
        have hENonHead : s.isLiveHead e = false := by
          dsimp only [CaStore.betterVictim] at hBet
          cases hEH : s.isLiveHead e with
          | false => rfl
          | true =>
            simp only [hEH, hNonHead, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte] at hBet
        exact ih e hENonHead
      · simp only [hBet, Bool.false_eq_true, ↓reduceIte]
        exact ih b hNonHead
    · simp only [hCand, Bool.false_eq_true, ↓reduceIte]
      exact ih b hNonHead

private theorem pickLeafVictimAux_finds_dead_draft {α : Type} (s : CaStore α)
    (xs : List (ContentKey × CaEntry α)) (best : Option (CaEntry α))
    (dk : ContentKey) (d : CaEntry α)
    (hMem : (dk, d) ∈ xs) (hKey : dk = d.key)
    (hEv : s.isEvictableLeaf d = true) (hNonHead : s.isLiveHead d = false) :
    ∃ v, pickLeafVictimAux s xs best = some v ∧ s.isLiveHead v = false := by
  induction xs generalizing best with
  | nil => cases hMem
  | cons hd tl ih =>
    rcases hd with ⟨ek, e⟩
    dsimp only [pickLeafVictimAux]
    rcases List.mem_cons.mp hMem with hEq | hInTl
    · injection hEq with h1 h2
      subst h1; subst h2
      have hCand : (dk == d.key && s.isEvictableLeaf d) = true := by
        simp [hKey, hEv]
      simp only [hCand, ↓reduceIte]
      cases best with
      | none => exact pickLeafVictimAux_nonHead_sticky s tl d hNonHead
      | some b =>
        dsimp only
        cases hBH : s.isLiveHead b with
        | true =>
          have hBet : s.betterVictim d b = true := by
            simp [CaStore.betterVictim, hNonHead, hBH]
          simp only [hBet, ↓reduceIte]
          exact pickLeafVictimAux_nonHead_sticky s tl d hNonHead
        | false =>
          by_cases hBet : s.betterVictim d b = true
          · simp only [hBet, ↓reduceIte]
            exact pickLeafVictimAux_nonHead_sticky s tl d hNonHead
          · simp only [hBet, Bool.false_eq_true, ↓reduceIte]
            exact pickLeafVictimAux_nonHead_sticky s tl b hBH
    · by_cases hCand : (ek == e.key && s.isEvictableLeaf e) = true
      · simp only [hCand, ↓reduceIte]
        exact ih _ hInTl
      · simp only [hCand, Bool.false_eq_true, ↓reduceIte]
        exact ih best hInTl

/-- Whenever an unreferenced superseded draft exists in `s`, `evictOneLeaf` ALWAYS evicts a
    superseded non-head draft rather than touching any live head. -/
theorem evictOneLeaf_prefers_dead_draft {α : Type} (s : CaStore α) (dk : ContentKey) (d : CaEntry α)
    (hMem : (dk, d) ∈ s.entries) (hKey : dk = d.key)
    (hEv : s.isEvictableLeaf d = true) (hNonHead : s.isLiveHead d = false) :
    ∃ v, pickLeafVictimAux s s.entries none = some v ∧ s.isLiveHead v = false :=
  pickLeafVictimAux_finds_dead_draft s s.entries none dk d hMem hKey hEv hNonHead

/-- Order independence of canonical Nix dependency sorting on two keys. -/
theorem canonicalDeps_pair_comm (a b : ContentKey) :
    canonicalDeps [a, b] = canonicalDeps [b, a] := by
  dsimp only [canonicalDeps, insertSortedUnique]
  by_cases hEq : a == b
  · have hSame : a = b := beq_iff_eq.mp hEq
    subst hSame
    simp
  · have hNe : a ≠ b := fun h => hEq (beq_iff_eq.mpr h)
    have hEqBA : (b == a) = false := beq_false_of_ne hNe.symm
    simp only [hEq, hEqBA, Bool.false_eq_true, ↓reduceIte]
    by_cases hLt : a < b
    · have hNotBA : ¬ (b < a) := fun h => Std.lt_irrefl (Std.lt_trans hLt h)
      simp [hLt, hNotBA]
    · have hBA : b < a := by
        have hLe : b ≤ a := Std.not_lt.mp hLt
        exact Std.lt_of_le_of_ne hLe hNe.symm
      simp [hLt, hBA]

theorem computeDerivationKey_pair_comm (tc kind slot payload a b : String) :
    computeDerivationKey tc kind slot payload [a, b] =
    computeDerivationKey tc kind slot payload [b, a] := by
  dsimp only [computeDerivationKey]
  rw [canonicalDeps_pair_comm]

/-- Concrete witness: in a 3-tier DAG `Base ← Mid ← Leaf` plus a superseded draft `Leaf_old`,
    `evictOneLeaf` evicts `Leaf_old` first (never `Base`, `Mid`, or live `Leaf`),
    and after `Leaf_old` is gone, evicts `Leaf` (still never `Base` or `Mid`). -/
theorem dag_eviction_order_witness :
    let eBase : CaEntry Unit := { key := "k_base", slotName := "Base", deps := [], lastTouch := 1, hits := 5, val := () }
    let eMid  : CaEntry Unit := { key := "k_mid",  slotName := "Mid",  deps := ["k_base"], lastTouch := 2, hits := 3, val := () }
    let eOld  : CaEntry Unit := { key := "k_old",  slotName := "Leaf", deps := ["k_mid"], lastTouch := 90, hits := 1, val := () }
    let eLeaf : CaEntry Unit := { key := "k_leaf", slotName := "Leaf", deps := ["k_mid"], lastTouch := 99, hits := 1, val := () }
    let st : CaStore Unit := {
      tick := 100
      entries := [("k_base", eBase), ("k_mid", eMid), ("k_old", eOld), ("k_leaf", eLeaf)]
      liveHeads := [("Base", "k_base"), ("Mid", "k_mid"), ("Leaf", "k_leaf")]
    }
    (st.evictOneLeaf.map Prod.fst) = some "k_old" ∧
    ((st.gcToTarget 2).2) = ["k_old", "k_leaf"] := by
  decide

end LojitaSys.Cache.Proofs
