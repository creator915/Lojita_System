import LojitaCtx.Posix.Types
import Br.EncodeBits
import Br.EncodeHuffman
namespace Br.ContextBook

open Br.EncodeBits Br.EncodeHuffman

private def fillMean (h : Array Nat) (fromPos toPos sum : Nat) : Array Nat := Id.run do
  let n := toPos-fromPos
  if n < 4 && (sum != 0 || n < 3) then return h
  let v := if sum == 0 then 0 else max 1 ((sum+n/2)/n)
  let mut h := h
  for i in [fromPos:toPos] do h := h.set! i v
  return h

/-- Prefer slightly suboptimal data weights when a flatter depth sequence is
    cheaper to transmit. Long constant runs are already cheap: protect them.
    Never introduce trailing symbols or remove a required symbol. The
    neighborhood and tolerance are encoder heuristics, not format rules. -/
def smoothCounts (h : Array Nat) : Array Nat := Id.run do
  let syms := nonzeros h
  if syms.size < 28 then return h
  let n := syms.back! + 1
  let mut locked := Array.replicate n false
  let mut first := 0
  for i in [1:n+1] do
    if i == n || h[i]! != h[first]! then
      if i-first ≥ (if h[first]! == 0 then 5 else 7) then
        for j in [first:i] do locked := locked.set! j true
      first := i
  let mut a := h
  first := 0
  let mut sum := 0
  let mut numerator := 0
  let mut denom := 1
  for i in [0:n+1] do
    let cur := (h[i]?.getD 0) * denom
    let gap := max numerator cur - min numerator cur
    if i == n || locked[i]! || i == first || 32*gap ≥ 155*denom then
      a := fillMean a first i sum
      if i == n then break
      sum := 0
      if locked[i]! then
        first := i+1
        continue
      first := i
      let ahead := min 3 (n-i)
      let mut look := 0
      for j in [i:i+ahead] do look := look+h[j]!
      numerator := 3*look+5*ahead
      denom := 3*ahead
    sum := sum+h[i]!
    let size := i+1-first
    if size ≥ 4 then
      numerator := sum + (if size == 4 then 2 else 0)
      denom := size
  return a

private abbrev Run := Nat × Nat

private def runs (lens : Array Nat) : Array Run := Id.run do
  let mut rs := #[]
  let mut n := 0
  let mut d := 0
  for x in lens do
    if x != d then
      if n != 0 then rs := rs.push (d,n)
      d := x
      n := 0
    n := n+1
  if d != 0 then rs := rs.push (d,n)
  return rs

private structure Item where
  sym : Nat
  extra : Nat := 0
  deriving Inhabited

private def repeatItems (out : Array Item) (w n : Nat) : Array Item := Id.run do
  let mut x := n-3
  let mut rev := #[]
  for _ in [0:x.log2 / w + 2] do
    rev := rev.push (x % (1 <<< w))
    x := x >>> w
    if x == 0 then break
    x := x-1
  let mut a := out
  for v in rev.reverse do a := a.push ⟨14+w,v⟩
  return a

private def lengthPlan (lens : Array Nat) : Array Item := Id.run do
  let rs := runs lens
  let mut zn := 1
  let mut nn := 1
  let mut zlen := 0
  let mut nlen := 0
  if lens.size > 50 then
    for (d,n) in rs do
      if d == 0 && n ≥ 3 then
        zn := zn+1
        zlen := zlen+n
      else if d != 0 && n ≥ 4 then
        nn := nn+1
        nlen := nlen+n
  let mut prev := 8
  let mut items := #[]
  for (d,n) in rs do
    let mut n := n
    if d != 0 && d != prev then
      prev := d
      n := n-1
      items := items.push ⟨d,0⟩
    let rep := if d == 0 then zlen > 2*zn else nlen > 2*nn
    let width := if d == 0 then 3 else 2
    if rep && n == (1 <<< width) + 3 then
      items := items.push ⟨d,0⟩
      n := n-1
    if rep && n ≥ 3 then items := repeatItems items width n
    else for _ in [0:n] do items := items.push ⟨d,0⟩
  return items

/-- High-quality codebook writer. Use shared canonical codes and simple-tree
    format, with an explicit choice of whether the two RFC repeat symbols
    pay off in the complex-tree depth alphabet. The map book is unsmoothed. -/
def store (w : Writer) (hist : Array Nat) (smooth : Bool := false) : Writer × Book := Id.run do
  let h := if smooth then smoothCounts hist else hist
  if (nonzeros h).size ≤ 4 then return storeTree w h
  let lengths := depths h
  let items := lengthPlan lengths
  let counts := items.foldl (fun hs t => bump hs t.sym) (Array.replicate 18 0)
  let cl := depths counts 5
  let skip := if cl[1]! != 0 || cl[2]! != 0 then 0 else if cl[3]! != 0 then 2 else 3
  let order : Array Nat := #[1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]
  let widths : Array Nat := #[2,4,3,2,2,4]
  let values : Array Nat := #[0,7,3,2,1,15]
  let mut w := w.bits 2 skip
  let mut left := 32
  for i in [skip:18] do
    let d := cl[order[i]!]!
    w := w.bits widths[d]! values[d]!
    if d != 0 then left := left - (32 >>> d)
    if left == 0 then break
  let cb := canonical (if left == 0 then cl else Array.replicate 18 0)
  for t in items do
    w := cb.write w t.sym
    if t.sym ≥ 16 then w := w.bits (t.sym-14) t.extra
  return (w,canonical lengths)

end Br.ContextBook

