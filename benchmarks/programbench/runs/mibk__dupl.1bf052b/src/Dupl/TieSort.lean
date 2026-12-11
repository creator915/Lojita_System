import LojitaCtx.Ambient
namespace Dupl.TieSort

-- Indices throughout denote half-open ranges. Do not tie-break by the array
-- index: which equal members move across a partition is visible in the HTML.
private def lessAt {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (i j : Nat) : Bool :=
  lt (xs[i]?.getD default) (xs[j]?.getD default)

private def exchange {α : Type} (xs : Array α) (i j : Nat) : Array α :=
  if h₁ : i < xs.size then
    if h₂ : j < xs.size then xs.swap i j h₁ h₂ else xs
  else xs

private def bubbleLeft {α : Type} [Inhabited α] (lt : α → α → Bool) (lo : Nat) (xs : Array α) : Nat → Array α
  | 0 => xs
  | k+1 =>
    if lo ≤ k && lessAt lt xs (k+1) k then
      bubbleLeft lt lo (exchange xs (k+1) k) k
    else xs

private def insertion {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (lo hi : Nat) : Array α := Id.run do
  let mut a := xs
  for i in [lo+1:hi] do
    a := bubbleLeft lt lo a i
  return a

-- n is the exclusive bound relative to base, not an index into xs.
private def sift {α : Type} [Inhabited α] (lt : α → α → Bool) (base n : Nat) (xs : Array α) (root : Nat) :
    Nat → Array α
  | 0 => xs
  | more+1 =>
    let l := 2*root + 1
    if l ≥ n then xs else
      let c := if l+1 < n && lessAt lt xs (base+l) (base+l+1) then l+1 else l
      if lessAt lt xs (base+root) (base+c) then
        sift lt base n (exchange xs (base+root) (base+c)) c more
      else xs

private def heap {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (lo hi : Nat) : Array α := Id.run do
  let mut a := xs
  let n := hi-lo
  for j in [0:n/2] do
    a := sift lt lo n a (n/2-1-j) n
  for j in [0:n-1] do
    let k := n-1-j
    a := sift lt lo k (exchange a lo (lo+k)) 0 k
  return a

-- Return the median *index* and count order reversals in the sample. No
-- sampled elements are moved until a pivot is actually used for partitioning.
private def median {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (i j k : Nat) : Nat × Nat :=
  let (a,b,s) := if lessAt lt xs j i then (j,i,1) else (i,j,0)
  let (b,t) := if lessAt lt xs k b then (k,1) else (b,0)
  if lessAt lt xs b a then (a,s+t+1) else (b,s+t)

private def pivot {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (lo n : Nat) : Nat × Nat :=
  let q := n / 4
  let i := lo + q
  let j := lo + 2*q
  let k := lo + 3*q
  if n < 50 then median lt xs i j k else
    let (a,s) := median lt xs (i-1) i (i+1)
    let (b,t) := median lt xs (j-1) j (j+1)
    let (c,u) := median lt xs (k-1) k (k+1)
    let (p,v) := median lt xs a b c
    (p,s+t+u+v)

private def reverseRange {α : Type} (xs : Array α) (lo hi : Nat) : Array α := Id.run do
  let mut a := xs
  for j in [0:(hi-lo)/2] do
    a := exchange a (lo+j) (hi-1-j)
  return a

private def nextSeed (r : UInt64) : UInt64 :=
  let r := r ^^^ (r <<< 13)
  let r := r ^^^ (r >>> 17)
  r ^^^ (r <<< 5)

private def perturb {α : Type} (xs : Array α) (lo n : Nat) : Array α := Id.run do
  let mut a := xs
  let mut seed := n.toUInt64
  let modulus := 2^(n.log2 + 1)
  let j := lo + 2*(n/4)
  for i in [0:3] do
    seed := nextSeed seed
    let s := seed.toNat % modulus
    a := exchange a (j-1+i) (lo + (if s ≥ n then s-n else s))
  return a

private def firstInversion {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (i : Nat) : Nat → Nat
  | 0 => i
  | rem+1 =>
    if lessAt lt xs i (i-1) then i else firstInversion lt xs (i+1) rem

private def bubbleRight {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (i : Nat) : Nat → Array α
  | 0 => xs
  | rem+1 =>
    if lessAt lt xs (i+1) i then bubbleRight lt (exchange xs i (i+1)) (i+1) rem else xs

-- Repair at most five adjacent inversions before committing to a partition.
private def tryInsertion {α : Type} [Inhabited α] (lt : α → α → Bool) (lo hi : Nat) (xs : Array α) (i : Nat) :
    Nat → Array α × Bool
  | 0 => (xs,false)
  | rem+1 =>
    let i := firstInversion lt xs i (hi-i)
    if i ≥ hi then (xs,true) else if hi-lo < 50 then (xs,false) else
      let xs := bubbleLeft lt lo (exchange xs i (i-1)) (i-1)
      let xs := bubbleRight lt xs i (hi-i-1)
      tryInsertion lt lo hi xs i rem

-- [i,j) is still unclassified. On each call it shrinks by at least one.
-- The Bool result says no interior exchange was necessary. The pivot itself
-- is parked immediately before the original interval and is never inspected
-- through a moving index.
private def sweep {α : Type} [Inhabited α] (leftOf : α → Bool) (xs : Array α) (i j : Nat) (clean : Bool) :
    Nat → Array α × Nat × Bool
  | 0 => (xs,i,clean)
  | rem+1 =>
    if i ≥ j then (xs,i,clean)
    else if leftOf (xs[i]?.getD default) then sweep leftOf xs (i+1) j clean rem
    else if !leftOf (xs[j-1]?.getD default) then sweep leftOf xs i (j-1) clean rem
    else sweep leftOf (exchange xs i (j-1)) (i+1) (j-1) false rem

-- The structural budget bounds calls along one path, not the number of
-- comparisons. Every tail iteration excludes at least its pivot. The separate
-- bad-cut budget determines the observable heap fallback.
private def arrange {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : Array α) (lo hi limit : Nat)
    (balanced clean : Bool) : Nat → Array α
  | 0 => heap lt xs lo hi
  | rem+1 =>
    let n := hi-lo
    if n ≤ 12 then insertion lt xs lo hi else if limit == 0 then heap lt xs lo hi else
      let xs := if balanced then xs else perturb xs lo n
      let limit := if balanced then limit else limit-1
      let (p,ord) := pivot lt xs lo n
      let (xs,p) := if ord == 12 then (reverseRange xs lo hi,hi-1-(p-lo)) else (xs,p)
      let (xs,finished) := if balanced && clean && (ord == 0 || ord == 12)
        then tryInsertion lt lo hi xs (lo+1) 5 else (xs,false)
      if finished then xs else
        let v := xs[p]?.getD default
        -- A preceding pivot bounds this range from below. If it ties with v,
        -- split equals from greater items rather than trying another < split.
        let equalCut := lo > 0 && !lt (xs[lo-1]?.getD default) v
        let leftOf := if equalCut then (fun x => !lt v x) else (fun x => lt x v)
        let (xs,cut,untouched) := sweep leftOf (exchange xs lo p) (lo+1) hi true (n-1)
        if equalCut then arrange lt xs cut hi limit balanced clean rem else
          let mid := cut-1
          let xs := exchange xs lo mid
          let left := mid-lo
          let right := hi-mid
          -- Restart with fresh hints on the smaller side. Carry this cut's
          -- balance/partition information into the iteration on the larger.
          if left < right then
            let xs := arrange lt xs lo mid limit true true rem
            arrange lt xs (mid+1) hi limit (left ≥ n/8) untouched rem
          else
            let xs := arrange lt xs (mid+1) hi limit true true rem
            arrange lt xs lo mid limit (right ≥ n/8) untouched rem

/-- Sort using only the strict less-than predicate, with the nonstable tie
order of a pattern-defeating partition sort. Short ranges use insertion sort. -/
def sort {α : Type} [Inhabited α] (lt : α → α → Bool) (xs : List α) : List α :=
  let a := xs.toArray
  let n := a.size
  (arrange lt a 0 n (n.log2 + 1) true true (n+1)).toList

end Dupl.TieSort
