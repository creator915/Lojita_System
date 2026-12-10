import Dutree.Types
namespace Dutree.Order

open Dutree.Types

private def stableRange (a : Array Tree) (lo n : Nat) : Array Tree := Id.run do
  let xs := (a.extract lo (lo + n)).toList.mergeSort (fun x y => x.size >= y.size)
  let mut out := a
  let mut i := lo
  for x in xs do
    out := out.setIfInBounds i x
    i := i + 1
  return out

-- Strict comparisons matter when two of the samples have the same key.
private def median (a : Array Tree) (i j k : Nat) : Nat :=
  let x := (a.getD i default).size
  let y := (a.getD j default).size
  let z := (a.getD k default).size
  let xy := decide (x > y)
  if xy != decide (x > z) then i
  else if xy == decide (y > z) then j
  else k

private def pivotIndex (a : Array Tree) (lo n : Nat) : Nat :=
  let d := n / 8
  let mid := lo + 4 * d
  let last := lo + 7 * d
  if n < 64 then median a lo mid last
  else median a (pivotIndex a lo d) (pivotIndex a mid d) (pivotIndex a last d)
termination_by n
decreasing_by all_goals omega

-- Split [lo, lo+n) around p, returning the pivot's final absolute index.
-- In the tail, save the first element and carry a one-element gap. At each
-- read, fill the gap from the boundary, then write the read element there.
-- Processing the saved element last closes the cycle.
private def partition (a : Array Tree) (lo n p : Nat) (takeLeft : Tree → Bool) :
    Array Tree × Nat := Id.run do
  let mut a := a.swapIfInBounds lo p
  let mut boundary := lo + 1
  let saved := a.getD boundary default
  for i in [lo + 2 : lo + n] do
    let x := a.getD i default
    let displaced := a.getD boundary default
    a := a.setIfInBounds (i - 1) displaced
    a := a.setIfInBounds boundary x
    if takeLeft x then boundary := boundary + 1
  let displaced := a.getD boundary default
  a := a.setIfInBounds (lo + n - 1) displaced
  a := a.setIfInBounds boundary saved
  let cut := if takeLeft saved then boundary else boundary - 1
  return (a.swapIfInBounds lo cut, cut)

-- 'upper' is an inclusive bound inherited from the partition on our left.
-- If the pivot meets it, the entire non-strict left partition is equal.
private def quick (a : Array Tree) (lo n : Nat) (upper : Option Nat) :
    Nat → Array Tree
  | 0 => stableRange a lo n
  | budget + 1 =>
    if n <= 32 then stableRange a lo n
    else
      let p := pivotIndex a lo n
      let key := (a.getD p default).size
      let equalPart := upper == some key
      let (a, cut) := partition a lo n p
        (if equalPart then fun x => x.size >= key else fun x => x.size > key)
      let a := if equalPart then a else quick a lo (cut - lo) upper budget
      quick a (cut + 1) (lo + n - (cut + 1)) (some key) budget

private def sortMixed (ts : List Tree) : List Tree :=
  let a := ts.toArray
  (quick a 0 a.size none (2 * a.size.log2)).toList

private def follows (rel : Nat → Nat → Bool) (prev : Nat) : List Tree → Bool
  | [] => true
  | x :: xs => rel prev x.size && follows rel x.size xs

/-- Descending by size only; larger mixed ranges use deterministic, unstable
partitioning. Already ordered input (including all-equal input) is unchanged. -/
def sorted (ts : List Tree) : List Tree :=
  match ts with
  | [] | [_] => ts
  | t :: u :: us =>
    if t.size < u.size then
      if follows (· < ·) u.size us then ts.reverse else sortMixed ts
    else
      if follows (· >= ·) u.size us then ts else sortMixed ts

end Dutree.Order
