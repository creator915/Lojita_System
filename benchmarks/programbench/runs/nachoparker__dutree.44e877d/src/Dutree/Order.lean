import Dutree.Types
namespace Dutree.Order
open Dutree.Types

-- Insert an *earlier* element into the sorted suffix: equal sizes keep their order.
def ins (x : Tree) : List Tree → List Tree
  | [] => [x]
  | y :: ys =>
    if x.info.size ≥ y.info.size then x :: y :: ys else y :: ins x ys

def leaf : List Tree → List Tree
  | [] => []
  | x :: xs => ins x (leaf xs)

-- Return an index, not just the median value. For equal sizes, a, b, c are
-- in increasing sample order when taking the middle of the ascending triple.
def medianIx (sizeAt : Nat → Nat) (a b c : Nat) : Nat :=
  let x := sizeAt a
  let y := sizeAt b
  let z := sizeAt c
  if x ≤ y then
    if y ≤ z then b else if x ≤ z then c else a
  else if x ≤ z then a else if y ≤ z then c else b

def sample (sizeAt : Nat → Nat) (lo n : Nat) : Nat :=
  let q := n / 8
  let mid := lo + 4*q
  let far := lo + 7*q
  if n < 64 then medianIx sizeAt lo mid far
  else medianIx sizeAt (sample sizeAt lo q) (sample sizeAt mid q) (sample sizeAt far q)
termination_by n
decreasing_by all_goals omega

-- Reserve the pivot; its old slot takes the former head (not a shift).
def pull (head : Tree) (tail : List Tree) : Nat → Tree × List Tree
  | 0 => (head, tail)
  | i+1 =>
    match tail.drop i with
    | [] => (head, tail)
    | p :: more => (p, tail.take i ++ head :: more)

-- Deferred (right-side) elements. The second list represents the back in
-- reverse order, so moving the front to the back is amortized constant time.
structure Pending where
  front : List Tree
  backRev : List Tree

def Pending.roll (q : Pending) : Pending :=
  match q.front with
  | x :: xs => ⟨xs, x :: q.backRev⟩
  | [] =>
    match q.backRev.reverse with
    | [] => ⟨[], []⟩
    | x :: xs => ⟨xs, [x]⟩

def visit (accept : Tree → Bool) (st : List Tree × Pending) (x : Tree) : List Tree × Pending :=
  let q := st.2.roll
  if accept x then (x :: st.1, q) else (st.1, ⟨x :: q.front, q.backRev⟩)

-- List formulation of a cyclic partition. Delay the first scanned element
-- until last. Each step moves the oldest slot at the split to the scan gap
-- (roll); a rejected item now occupies the front slot. The final pivot swap
-- puts the LAST accepted item at the head of the left subproblem.
def divide (accept : Tree → Bool) : List Tree → List Tree × List Tree
  | [] => ([], [])
  | held :: rest =>
    let (revLeft, q) := visit accept (rest.foldl (visit accept) ([], ⟨[], []⟩)) held
    let left := match revLeft with | [] => [] | x :: xs => x :: xs.reverse
    (left, q.front ++ q.backRev.reverse)

def sortPart : Nat → Option Nat → List Tree → List Tree
  | 0, _, xs => xs.mergeSort (fun a b => a.info.size ≥ b.info.size)
  | _+1, _, [] => []
  | fuel+1, bound, h :: ts =>
    let n := ts.length + 1
    if n ≤ 32 then leaf (h :: ts)
    else
      let a := (h :: ts).toArray
      let i := sample (fun j => (a.getD j h).info.size) 0 n
      let (p, rest) := pull h ts i
      let k := p.info.size
      -- A previous split supplies an inclusive upper bound. If this key
      -- attains it, the entire accepted side is equal and can be skipped.
      let equalSide := bound == some k
      let (left, right) := divide (fun t =>
        if equalSide then t.info.size ≥ k else t.info.size > k) rest
      let hi := if equalSide then left else sortPart fuel bound left
      hi ++ p :: sortPart fuel (some k) right

def runFrom (fits : Nat → Nat → Bool) (last : Nat) : List Tree → Bool
  | [] => true
  | x :: xs => fits last x.info.size && runFrom fits x.info.size xs

/-- Sort siblings by nonincreasing size. Only the top-level run check is
applied to a whole monotone input; a recursively exposed equal run can move. -/
def descSize (xs : List Tree) : List Tree :=
  match xs with
  | [] => []
  | h :: ts =>
    if runFrom (fun a b => a ≥ b) h.info.size ts then xs
    else if runFrom (fun a b => a < b) h.info.size ts then xs.reverse
    else sortPart (2 * (xs.length.log2 + 1)) none xs

end Dutree.Order
