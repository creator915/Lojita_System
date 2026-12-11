import Dutree.Types
import Dutree.Order
namespace Dutree.OrderLaws
open Dutree.Types Dutree.Order

theorem moveToFront (pre : List Tree) (x : Tree) (post : List Tree) :
    (pre ++ x :: post).Perm (x :: (pre ++ post)) := by
  induction pre with
  | nil => exact .refl _
  | cons a l ih => exact (ih.cons a).trans (.swap _ _ _)

theorem ins_perm (x : Tree) (ys : List Tree) : (ins x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [ins]; split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

theorem leaf_perm (xs : List Tree) : (leaf xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm _ _).trans (ih.cons x)

theorem pull_perm (h : Tree) (ts : List Tree) (i : Nat) :
    ((pull h ts i).1 :: (pull h ts i).2).Perm (h :: ts) := by
  cases i with
  | zero => exact .refl _
  | succ i =>
    cases e : ts.drop i with
    | nil => simp [pull, e]
    | cons p rest =>
      have ht : ts.take i ++ p :: rest = ts := by rw [← e, List.take_append_drop]
      have hp := (((moveToFront (ts.take i) h rest).cons p).trans (.swap _ _ _)).trans
        ((moveToFront (ts.take i) p rest).symm.cons h)
      simpa only [pull, e, ht] using hp

def waiting (q : Pending) := q.front ++ q.backRev.reverse
def contents (s : List Tree × Pending) := s.1 ++ waiting s.2

theorem roll_perm (q : Pending) : (waiting q.roll).Perm (waiting q) := by
  obtain ⟨f, b⟩ := q
  cases f with
  | nil =>
    cases e : b.reverse with
    | nil => simp [waiting, Pending.roll, e]
    | cons x xs =>
      simpa [waiting, Pending.roll, e] using moveToFront xs x []
  | cons x xs =>
    simpa [waiting, Pending.roll, List.append_assoc] using moveToFront (xs ++ b.reverse) x []

theorem visit_perm (accept : Tree → Bool) (s : List Tree × Pending) (x : Tree) :
    (contents (visit accept s x)).Perm (x :: contents s) := by
  unfold visit; split
  · exact ((roll_perm _).append_left s.1).cons x
  · exact (moveToFront _ x _).trans (((roll_perm _).append_left s.1).cons x)

theorem fold_perm (accept : Tree → Bool) (rest : List Tree) (s : List Tree × Pending) :
    (contents (rest.foldl (visit accept) s)).Perm (rest ++ contents s) := by
  induction rest generalizing s with
  | nil => exact .refl _
  | cons x xs ih =>
    exact (ih _).trans (((visit_perm accept s x).append_left xs).trans (moveToFront _ _ _))

def finishLeft : List Tree → List Tree
  | [] => []
  | x :: xs => x :: xs.reverse

theorem finish_perm (l : List Tree) : (finishLeft l).Perm l := by
  cases l with
  | nil => exact .refl _
  | cons x xs => exact (List.reverse_perm _).cons x

theorem divide_perm (accept : Tree → Bool) (rest : List Tree) :
    ((divide accept rest).1 ++ (divide accept rest).2).Perm rest := by
  cases rest with
  | nil => exact .refl _
  | cons x xs =>
    let s : List Tree × Pending := ([], ⟨[], []⟩)
    let r := xs.foldl (visit accept) s
    let f := visit accept r x
    have hf : (contents f).Perm (x :: xs) :=
      (visit_perm accept r x).trans (by simpa [s, contents, waiting, r] using (fold_perm accept xs s).cons x)
    exact ((finish_perm f.1).append_right (waiting f.2)).trans hf

theorem sortPart_perm (fuel : Nat) (bound : Option Nat) (xs : List Tree) :
    (sortPart fuel bound xs).Perm xs := by
  induction fuel generalizing bound xs with
  | zero => exact List.mergeSort_perm _ _
  | succ fuel ih =>
    cases xs with
    | nil => exact .refl _
    | cons h ts =>
      simp only [sortPart]
      split
      · exact leaf_perm _
      · let i := sample (fun j => ((h :: ts).toArray.getD j h).info.size) 0 (ts.length + 1)
        let pr := pull h ts i
        let eq := bound == some pr.1.info.size
        let ok := fun (t : Tree) => if eq then decide (t.info.size ≥ pr.1.info.size) else decide (t.info.size > pr.1.info.size)
        let lr := divide ok pr.2
        have hl : (if eq then lr.1 else sortPart fuel bound lr.1).Perm lr.1 := by
          split
          · exact .refl _
          · exact ih _ _
        exact (hl.append ((ih (some pr.1.info.size) lr.2).cons pr.1)).trans
          ((moveToFront lr.1 pr.1 lr.2).trans (((divide_perm ok pr.2).cons pr.1).trans (pull_perm h ts i)))

theorem descSize_perm (xs : List Tree) : (descSize xs).Perm xs := by
  cases xs with
  | nil => exact .refl _
  | cons x xs =>
    simp only [descSize]; split
    · exact .refl _
    · split
      · exact List.reverse_perm _
      · exact sortPart_perm _ _ _


abbrev Down (xs : List Tree) := xs.Pairwise (fun a b => b.info.size ≤ a.info.size)

theorem ins_down (x : Tree) (ys : List Tree) (ord : Down ys) : Down (ins x ys) := by
  induction ys with
  | nil => exact .cons (by simp) .nil
  | cons y ys ih =>
    obtain ⟨hy, ho⟩ := List.pairwise_cons.mp ord
    simp only [ins]; split
    next hx =>
      refine .cons ?_ ord
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      · exact Nat.le_trans (hy _ ht) hx
    next hx =>
      refine .cons ?_ (ih ho)
      intro t ht
      rcases List.mem_cons.mp ((ins_perm x ys).mem_iff.mp ht) with rfl | ht
      · exact Nat.le_of_lt (Nat.lt_of_not_ge hx)
      · exact hy _ ht

theorem leaf_down (xs : List Tree) : Down (leaf xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact ins_down _ _ ih

def Classified (ok : Tree → Bool) (s : List Tree × Pending) :=
  (∀ t ∈ s.1, ok t = true) ∧ (∀ t ∈ waiting s.2, ok t = false)

theorem visit_classified (ok : Tree → Bool) (s : List Tree × Pending) (x : Tree)
    (h : Classified ok s) : Classified ok (visit ok s x) := by
  have hr : ∀ t ∈ waiting s.2.roll, ok t = false :=
    fun t ht => h.2 t ((roll_perm _).mem_iff.mp ht)
  cases e : ok x with
  | false =>
    simp only [visit, e, Bool.false_eq_true, if_false]
    refine ⟨h.1, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact e
    · exact hr _ ht
  | true =>
    simp only [visit, e, if_true]
    refine ⟨?_, hr⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact e
    · exact h.1 _ ht

theorem fold_classified (ok : Tree → Bool) (xs : List Tree) (s : List Tree × Pending)
    (h : Classified ok s) : Classified ok (xs.foldl (visit ok) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (visit_classified ok s x h)

theorem divide_classified (ok : Tree → Bool) (inp : List Tree) :
    (∀ t ∈ (divide ok inp).1, ok t = true) ∧ (∀ t ∈ (divide ok inp).2, ok t = false) := by
  cases inp with
  | nil => simp [divide]
  | cons x xs =>
    let s : List Tree × Pending := ([], ⟨[], []⟩)
    let r := xs.foldl (visit ok) s
    let f := visit ok r x
    have h : Classified ok f :=
      visit_classified ok r x (fold_classified ok xs s (by simp [s, Classified, waiting]))
    exact ⟨fun t ht => h.1 t ((finish_perm f.1).mem_iff.mp ht), h.2⟩

theorem constant_down (xs : List Tree) (k : Nat) (h : ∀ t ∈ xs, t.info.size = k) : Down xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    refine .cons ?_ (ih fun t ht => h t (.tail _ ht))
    intro t ht
    exact Nat.le_of_eq ((h t (.tail _ ht)).trans (h a (.head _)).symm)

theorem join_down (l : List Tree) (p : Tree) (r : List Tree) (hl : Down l) (hr : Down r)
    (large : ∀ t ∈ l, p.info.size ≤ t.info.size) (small : ∀ t ∈ r, t.info.size ≤ p.info.size) :
    Down (l ++ p :: r) := by
  refine List.pairwise_append.mpr ⟨hl, .cons small hr, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact large a ha
  · exact Nat.le_trans (small b hb) (large a ha)

theorem merge_down (xs : List Tree) : Down (xs.mergeSort (fun a b => a.info.size ≥ b.info.size)) := by
  let le := fun (a b : Tree) => decide (a.info.size ≥ b.info.size)
  have ht : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]; intro a b c h₁ h₂; exact Nat.le_trans h₂ h₁
  have hall : ∀ a b, le a b = true ∨ le b a = true := by
    simp only [le, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _
  have hp := List.pairwise_mergeSort ht (fun a b => by rcases hall a b with h | h <;> simp [h]) xs
  exact hp.imp (fun h => of_decide_eq_true h)


def Bounded (bound : Option Nat) (xs : List Tree) :=
  ∀ b, bound = some b → ∀ t ∈ xs, t.info.size ≤ b

theorem sortPart_down (fuel : Nat) (bound : Option Nat) (xs : List Tree) (hb : Bounded bound xs) :
    Down (sortPart fuel bound xs) := by
  induction fuel generalizing bound xs with
  | zero => exact merge_down _
  | succ fuel ih =>
    cases xs with
    | nil => exact .nil
    | cons h ts =>
      simp only [sortPart]
      split
      · exact leaf_down _
      · let i := sample (fun j => ((h :: ts).toArray.getD j h).info.size) 0 (ts.length + 1)
        let pr := pull h ts i
        let k := pr.1.info.size
        let eq := bound == some k
        let ok := fun (t : Tree) => if eq then decide (t.info.size ≥ k) else decide (t.info.size > k)
        let lr := divide ok pr.2
        have test := divide_classified ok pr.2
        have mem (t : Tree) (ht : t ∈ lr.1 ∨ t ∈ lr.2) : t ∈ h :: ts :=
          (pull_perm h ts i).mem_iff.mp (.tail _ ((divide_perm ok pr.2).mem_iff.mp (List.mem_append.mpr ht)))
        have large (t : Tree) (ht : t ∈ lr.1) : k ≤ t.info.size := by
          have hpass := test.1 t ht
          change (if eq then decide (t.info.size ≥ k) else decide (t.info.size > k)) = true at hpass
          split at hpass
          · exact of_decide_eq_true hpass
          · exact Nat.le_of_lt (of_decide_eq_true hpass)
        have small (t : Tree) (ht : t ∈ lr.2) : t.info.size ≤ k := by
          have hfail := test.2 t ht
          change (if eq then decide (t.info.size ≥ k) else decide (t.info.size > k)) = false at hfail
          split at hfail
          · exact Nat.le_of_lt (Nat.lt_of_not_ge (of_decide_eq_false hfail))
          · exact Nat.le_of_not_gt (of_decide_eq_false hfail)
        let high := if eq then lr.1 else sortPart fuel bound lr.1
        have hperm : high.Perm lr.1 := by
          dsimp only [high]; split
          · exact .refl _
          · exact sortPart_perm _ _ _
        have hl : Down high := by
          dsimp only [high]; split
          next heq =>
            have e : bound = some k := eq_of_beq heq
            exact constant_down _ k fun t ht => Nat.le_antisymm (hb k e t (mem t (.inl ht))) (large t ht)
          next =>
            exact ih _ _ (fun b e t ht => hb b e t (mem t (.inl ht)))
        have hr : Down (sortPart fuel (some k) lr.2) := by
          apply ih
          intro b e t ht
          cases e
          exact small t ht
        exact join_down high pr.1 _ hl hr
          (fun t ht => large t (hperm.mem_iff.mp ht))
          (fun t ht => small t ((sortPart_perm fuel (some k) lr.2).mem_iff.mp ht))

theorem run_pairs (r : Nat → Nat → Prop) [DecidableRel r]
    (tr : ∀ a b c, r a b → r b c → r a c) (x : Tree) (ts : List Tree)
    (h : runFrom (fun a b => decide (r a b)) x.info.size ts = true) :
    (x :: ts).Pairwise (fun a b => r a.info.size b.info.size) := by
  induction ts generalizing x with
  | nil => exact .cons (by simp) .nil
  | cons y ys ih =>
    have h' : r x.info.size y.info.size ∧ runFrom (fun a b => decide (r a b)) y.info.size ys = true := by
      simpa only [runFrom, Bool.and_eq_true, decide_eq_true_eq] using h
    have hy := ih y h'.2
    refine .cons ?_ hy
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h'.1
    · exact tr _ _ _ h'.1 ((List.pairwise_cons.mp hy).1 _ ht)

theorem descSize_down (xs : List Tree) : Down (descSize xs) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    simp only [descSize]; split
    next h =>
      exact run_pairs (· ≥ ·) (fun _ _ _ h₁ h₂ => Nat.le_trans h₂ h₁) x xs h
    next =>
      split
      next h =>
        have ho := run_pairs (· < ·) (fun _ _ _ => Nat.lt_trans) x xs h
        exact List.pairwise_reverse.mpr (ho.imp (fun hlt => Nat.le_of_lt hlt))
      next => exact sortPart_down _ _ _ (fun _ h => by cases h)

end Dutree.OrderLaws
