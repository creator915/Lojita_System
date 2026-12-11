import Ztool.Types

namespace Ztool.HuffTree
open Ztool.Types

def histogram (literals : Data) : Array Nat := Id.run do
  let mut fs := Array.replicate 256 0
  for b in literals do fs := fs.modify b.toNat (· + 1)
  return fs

structure Word where
  bits : Nat := 0
  len : Nat := 0
  deriving Inhabited, Repr

structure Book where
  words : Array Word
  weights : Array Nat  -- explicit weights; the highest present symbol is implicit
  height : Nat
  cost : Nat           -- literal payload in bits, before stream end markers
  deriving Inhabited

private inductive Coin where
  | sym (i : Nat)
  | pair (a b : Coin)

private structure Package where
  cost : Nat
  coin : Coin

private def pairOff : List Package → List Package
  | a :: b :: rest => ⟨a.cost + b.cost, .pair a.coin b.coin⟩ :: pairOff rest
  | _ => []

private def tally (t : Coin) (lens : Array Nat) : Array Nat :=
  match t with
  | .sym i => lens.modify i (· + 1)
  | .pair a b => tally b (tally a lens)

/-- Binary package-merge: at each allowed depth combine adjacent cheapest
coins in pairs. At the top take 2n-2 half-unit coins, of total denomination
n-1. Expanding them counts one unit of code length per selected leaf. -/
private def lengthTable (leaves : List Package) : Array Nat := Id.run do
  let cheaper := fun (a b : Package) => decide (a.cost ≤ b.cost)
  let base := leaves.mergeSort cheaper
  let mut level := base
  for _ in [:10] do
    level := List.merge base (pairOff level) cheaper
  return ((level.take (2 * (base.length - 1))).foldl
    (fun lengths p => tally p.coin lengths) (Array.replicate 256 0))

def bookOfHistogram (fs : Array Nat) : Option Book := Id.run do
  if fs.size != 256 then return none
  let mut leaves : List Package := []
  let mut last := 0
  for i in [:256] do
    let f := fs[i]!
    if f != 0 then
      leaves := ⟨f, .sym i⟩ :: leaves
      last := i
  if leaves.length < 2 then return none
  let lengths := lengthTable leaves.reverse
  let mut depth := 0
  let mut counts := Array.replicate 12 0
  let mut cost := 0
  for i in [:last+1] do
    let k := lengths[i]!
    let f := fs[i]!
    if k > 11 || (k == 0) != (f == 0) then return none
    if k != 0 then
      counts := counts.modify k (· + 1)
      depth := max depth k
      cost := cost + k * f
  -- Number codewords from longest to shortest (lowest weight first).
  let mut next := Array.replicate 12 0
  let mut cursor := 0
  for step in [:depth] do
    let k := depth - step
    next := next.set! k cursor
    let top := cursor + counts[k]!
    if top % 2 != 0 then return none
    cursor := top / 2
  if cursor != 1 then return none
  let mut words : Array Word := Array.emptyWithCapacity (last+1)
  let mut explicit := Array.emptyWithCapacity last
  for i in [:last+1] do
    let k := lengths[i]!
    words := words.push ⟨next[k]!, k⟩
    if k != 0 then next := next.modify k (· + 1)
    if i < last then explicit := explicit.push (if k == 0 then 0 else depth + 1 - k)
  return some ⟨words, explicit, depth, cost⟩

def book (literals : Data) : Option Book := bookOfHistogram (histogram literals)

end Ztool.HuffTree
