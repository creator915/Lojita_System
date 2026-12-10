import Bartib.Types
namespace Bartib.SanityOrder

open Bartib.Types

/-- The ordering of equal start times is observable in the overlap warnings:
    whichever record is visited first can extend the end seen by the next one. -/
private def swapRows (rows : Array Activity) (i j : Nat) : Array Activity :=
  if i == j then rows else
  let l := rows[i]!
  let r := rows[j]!
  (rows.set! i r).set! j l

private def median (rows : Array Activity) (i j k : Nat) : Nat :=
  let a := rows[i]!.startKey
  let b := rows[j]!.startKey
  let c := rows[k]!.startKey
  let x := decide (a < b)
  if x != decide (a < c) then i else if decide (b < c) != x then k else j

private def sample (rows : Array Activity) (lo len : Nat) : Nat :=
  let stride := len / 8
  let b := lo + 4 * stride
  let c := lo + 7 * stride
  if len < 64 then median rows lo b c else
    median rows (sample rows lo stride) (sample rows b stride) (sample rows c stride)
termination_by len
decreasing_by all_goals exact Nat.div_lt_self (by omega) (by omega)

/-- The rotating gap preserves the partition invariant without a temporary array. -/
private def partitionRows (rows : Array Activity) (lo hi : Nat) (equal : Bool) :
    Array Activity × Nat := Id.run do
  let key := rows[lo]!.startKey
  let leftOf := fun (a : Activity) =>
    if equal then decide (a.startKey ≤ key) else decide (a.startKey < key)
  let saved := rows[lo+1]!
  let mut a := rows
  let mut gap := lo + 1
  let mut pos := gap
  for r in [lo+2:hi] do
    let v := a[r]!
    let w := a[pos]!
    a := (a.set! gap w).set! pos v
    if leftOf v then pos := pos + 1
    gap := r
  let w := a[pos]!
  a := (a.set! gap w).set! pos saved
  let pivot := if leftOf saved then pos else pos - 1
  return (swapRows a lo pivot, pivot)

private def small (rows : Array Activity) (lo hi : Nat) : Array Activity := Id.run do
  let mut a := rows
  for i in [lo+1:hi] do
    for j in [0:i-lo] do
      let r := i - j
      if a[r]!.startKey < a[r-1]!.startKey then a := swapRows a r (r-1)
      else break
  return a

private def sift (rows : Array Activity) (lo len root : Nat) : Array Activity := Id.run do
  let mut a := rows
  let mut i := root
  for _ in [0:len] do
    let mut j := 2*i + 1
    if j ≥ len then break
    if j+1 < len && a[lo+j]!.startKey < a[lo+j+1]!.startKey then j := j+1
    if a[lo+i]!.startKey ≥ a[lo+j]!.startKey then break
    a := swapRows a (lo+i) (lo+j)
    i := j
  return a

private def heap (rows : Array Activity) (lo hi : Nat) : Array Activity := Id.run do
  let n := hi - lo
  let mut a := rows
  for i in [0:n/2] do
    a := sift a lo n (n/2 - 1 - i)
  for i in [1:n] do
    let endPos := n - i
    a := sift (swapRows a lo (lo+endPos)) lo endPos 0
  return a

private def visit : Nat → Array Activity → Nat → Nat → Option Int → Array Activity
  | 0, rows, lo, hi, _ => if hi - lo ≤ 16 then small rows lo hi else heap rows lo hi
  | n+1, rows, lo, hi, ancestor =>
    let len := hi - lo
    if len ≤ 16 then small rows lo hi else
    let p := sample rows lo len
    let key := rows[p]!.startKey
    let eq := ancestor == some key
    let (a, mid) := partitionRows (swapRows rows lo p) lo hi eq
    let b := if eq then a else visit n a lo mid ancestor
    visit n b (mid+1) hi (some key)

private def monotone (decr : Bool) : List Activity → Bool
  | a :: b :: rest =>
    (if decr then decide (b.startKey < a.startKey) else decide (a.startKey ≤ b.startKey)) &&
      monotone decr (b :: rest)
  | _ => true

def chronological (rows : List Activity) : List Activity :=
  let n := rows.length
  if n ≤ 20 then rows.mergeSort (fun a b => a.startKey ≤ b.startKey)
  else if monotone false rows then rows
  else if monotone true rows then rows.reverse
  else (visit (2 * n.log2) rows.toArray 0 n none).toList

end Bartib.SanityOrder
