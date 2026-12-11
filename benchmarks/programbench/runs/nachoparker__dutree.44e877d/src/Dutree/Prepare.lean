import Dutree.Types
import Dutree.Order
import Dutree.OrderLaws
namespace Dutree.Prepare
open Dutree.Types

def descSize (xs : List Tree) : List Tree :=
  Order.descSize xs

def total (xs : List Tree) : Nat :=
  (xs.map fun t => t.info.size).sum

def groupChildren (threshold : Option Nat) (xs : List Tree) : List Tree :=
  match threshold with
  | none => descSize xs
  | some t =>
    let (large, small) := xs.partition fun x => x.info.size >= t
    let s := total small
    let sorted := descSize large
    if s = 0 then sorted
    else sorted ++ [Tree.node { name := "<aggregated>", size := s } []]

@[simp] theorem total_cons (x : Tree) (xs : List Tree) :
    total (x :: xs) = x.info.size + total xs := by simp [total]

theorem perm_total {xs ys : List Tree} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem split_total (p : Tree → Bool) (xs : List Tree) :
    total (xs.partition p).1 + total (xs.partition p).2 = total xs := by
  have rev (l : List Tree) : total l.reverse = total l := perm_total (List.reverse_perm _)
  have loop (ys a b : List Tree) :
      let pair := List.partition.loop p ys (a,b)
      total pair.1 + total pair.2 = total ys + total a + total b := by
    induction ys generalizing a b with
    | nil => simp [List.partition.loop, rev, total]
    | cons y ys ih =>
      cases h : p y <;> simp [List.partition.loop, h, ih] <;> omega
  simpa [List.partition, total] using loop xs [] []

/-- Grouping conserves the sum of displayed child sizes, including when the
    group has zero size and therefore produces no synthetic row. -/
theorem groupChildren_total (t : Option Nat) (xs : List Tree) :
    total (groupChildren t xs) = total xs := by
  have sorted (ys) : total (descSize ys) = total ys := perm_total (OrderLaws.descSize_perm ys)
  cases t with
  | none => exact sorted xs
  | some n =>
    have split := split_total (fun x => decide (x.info.size ≥ n)) xs
    cases he : xs.partition (fun x => decide (x.info.size ≥ n)) with
    | mk l s =>
      rw [he] at split
      dsimp at split
      simp only [groupChildren, he]
      split
      next h => rw [sorted]; omega
      next =>
        rw [← split, ← sorted l]
        simp [total, Tree.info]

mutual
  def shape (aggr depth : Option Nat) : Tree → Tree
    | .node e xs =>
      match depth with
      | some 0 => .node e []
      | d => .node e (groupChildren aggr (shapeAll aggr (d.map Nat.pred) xs))
  def shapeAll (aggr depth : Option Nat) : List Tree → List Tree
    | [] => []
    | x :: xs => shape aggr depth x :: shapeAll aggr depth xs
end

@[simp] theorem shape_info (aggr depth : Option Nat) (t : Tree) :
    (shape aggr depth t).info = t.info := by
  cases t with
  | node e children =>
    cases depth with
    | none => rfl
    | some n => cases n <;> rfl

theorem shapeAll_total (a d : Option Nat) (xs : List Tree) :
    total (shapeAll a d xs) = total xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [total, shapeAll, shape_info] using congrArg (x.info.size + ·) ih

def fromRoots : List Tree → Tree
  | [x] => x
  | xs => .node { name := "<collection>", size := total xs } (descSize xs)

def prepare (opts : Options) (roots : List Tree) : Tree :=
  fromRoots (shapeAll opts.aggr opts.depth roots)

/-- Cutting off the visible depth or coalescing siblings may change the
    chart, but not the count in the header, for one root or a collection. -/
theorem prepare_size (opts : Options) (roots : List Tree) :
    (prepare opts roots).info.size = total roots := by
  have base : ∀ ts, (fromRoots ts).info.size = total ts := by
    intro ts
    cases ts with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => simp [fromRoots, total]
      | cons _ _ => rfl
  exact (base _).trans (shapeAll_total _ _ _)

end Dutree.Prepare
