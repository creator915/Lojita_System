import LojitaCtx.Posix.Types
import Br.EncodeBits
namespace Br.EncodeHuffman

open Br.EncodeBits

structure Book where
  depth : Array Nat
  code : Array Nat
  deriving Inhabited

def bump (a : Array Nat) (i : Nat) : Array Nat :=
  a.modify i (·+1)

private def reverseBits (n x : Nat) : Nat := Id.run do
  let mut v := x
  let mut code := 0
  for _ in [0:n] do
    code := 2*code + v%2
    v := v/2
  return code

/-- Canonical Huffman codes, bit-reversed for a low-bit-first writer. -/
def canonical (lengths : Array Nat) : Book := Id.run do
  let mut counts := Array.replicate 16 0
  for d in lengths do
    if d != 0 then counts := bump counts d
  let mut next := Array.replicate 16 0
  for d in [1:16] do
    next := next.set! d (2 * (next[d-1]! + counts[d-1]!))
  let mut codes := #[]
  for d in lengths do
    codes := codes.push (reverseBits d next[d]!)
    if d != 0 then next := bump next d
  return ⟨lengths, codes⟩

def Book.write (b : Book) (w : Writer) (sym : Nat) : Writer :=
  w.bits b.depth[sym]! b.code[sym]!

private structure Node where
  weight : Nat
  left : Nat := 0
  right : Nat := 0
  deriving Inhabited

private def popMin (nodes : Array Node) (n i j : Nat) : Nat × Nat × Nat :=
  if i < n && (j ≥ nodes.size || nodes[i]!.weight ≤ nodes[j]!.weight) then
    (i,i+1,j)
  else (j,i,j+1)

/-- Two monotone queues: the unmerged leaves, and completed subtrees. -/
private def shellOrder (hist symbols : Array Nat) (floorWeight : Nat) : Array Nat := Id.run do
  let mut order := symbols.reverse
  let gaps := if order.size < 13 then #[1] else #[701,301,132,57,23,10,4,1]
  for g in gaps do
    for i in [g:order.size] do
      let v := order[i]!
      let weight := max floorWeight hist[v]!
      let mut j := i
      for _ in [0:i/g] do
        let prev := order[j-g]!
        if weight ≥ max floorWeight hist[prev]! then break
        order := order.set! j prev
        j := j-g
      order := order.set! j v
  return order

private def makeDepths (hist symbols : Array Nat) (floorWeight : Nat) (fast : Bool) : Array Nat := Id.run do
  let syms := if fast then shellOrder hist symbols floorWeight else symbols.qsort fun x y =>
    let a := max floorWeight hist[x]!
    let b := max floorWeight hist[y]!
    a < b || (a == b && x > y)
  let n := syms.size
  let mut nodes := syms.map fun i => ({weight := max floorWeight hist[i]!} : Node)
  let mut i := 0
  let mut j := n
  for _ in [0:n-1] do
    let (a,i',j') := popMin nodes n i j
    let (b,i'',j'') := popMin nodes n i' j'
    i := i''
    j := j''
    nodes := nodes.push ⟨nodes[a]!.weight + nodes[b]!.weight,a,b⟩
  let mut levels := Array.replicate nodes.size 0
  for k in [0:n-1] do
    let p := nodes.size - 1 - k
    let h := levels[p]! + 1
    levels := (levels.set! nodes[p]!.left h).set! nodes[p]!.right h
  let mut lens := Array.replicate hist.size 0
  for k in [0:n] do lens := lens.set! syms[k]! levels[k]!
  return lens

def nonzeros (a : Array Nat) : Array Nat := Id.run do
  let mut syms := #[]
  for i in [0:a.size] do if a[i]! != 0 then syms := syms.push i
  return syms

/-- Raising the lowest weights bounds the tree height without truncating codes. -/
def depths (hist : Array Nat) (maxDepth : Nat := 15) (fast : Bool := false) : Array Nat := Id.run do
  let syms := nonzeros hist
  if syms.size ≤ 1 then return (Array.replicate hist.size 0).setIfInBounds (syms[0]?.getD 0) 1
  let mut result := #[]
  for k in [0:(hist.foldl max 0).log2 + 2] do
    result := makeDepths hist syms (1 <<< k) fast
    if result.all (· ≤ maxDepth) then break
  return result

/-- Avoid paying for a complicated depth description when a plateau of
    neighboring frequencies can use the same weight. Keep long constant
    runs intact; a positive-frequency symbol is never removed. -/
def smoothHistogram (hist : Array Nat) : Array Nat := Id.run do
  let nz := nonzeros hist
  if nz.size < 16 then return hist
  let n := nz.back!+1
  let mut h := hist
  if n-nz.size < 6 && nz.any (fun s => h[s]! < 4) then
    for i in [1:n-1] do
      if h[i]! == 0 && h[i-1]! != 0 && h[i+1]! != 0 then h := h.set! i 1
  if nz.size < 28 then return h
  let mut protectedRun := Array.replicate n false
  let mut i := 0
  for _ in [0:n] do
    if i ≥ n then break
    let val := h[i]!
    let mut j := i+1
    for k in [i+1:n] do
      if h[k]! != val then break
      j := k+1
    if j-i ≥ (if val == 0 then 5 else 7) then
      for k in [i:j] do protectedRun := protectedRun.set! k true
    i := j
  let mut start := 0
  let mut sum := 0
  for j in [0:n+1] do
    let count := j-start
    let bypass := j == n || protectedRun[j]!
    let c := h[j]?.getD 0
    let split := count > 0 && (4*c*count > 4*sum+5*count || 4*sum > 4*c*count+5*count)
    if bypass || split then
      if count ≥ 4 || (sum == 0 && count ≥ 3) then
        let avg := if sum == 0 then 0 else max 1 ((sum + count/2)/count)
        for k in [start:j] do h := h.set! k avg
      start := if bypass then j+1 else j
      sum := 0
    if !bypass then sum := sum+c
  return h

private structure Run where
  len : Nat
  count : Nat
  deriving Inhabited

private def runsOf (lengths : Array Nat) : Array Run := Id.run do
  let mut runs := #[]
  let mut n := 0
  let mut last := 0
  for d in lengths do
    if last != d && n != 0 then
      runs := runs.push ⟨last,n⟩
      n := 0
    last := d
    n := n + 1
  if n != 0 && last != 0 then runs := runs.push ⟨last,n⟩
  return runs

private structure Rle where
  sym : Nat
  extra : Nat := 0
  deriving Inhabited

private def repeatCode (out : Array Rle) (bits count : Nat) : Array Rle := Id.run do
  let mut low := #[]
  let mut x := count - 3
  for _ in [0:x.log2 / bits + 2] do
    low := low.push (x % (1 <<< bits))
    x := x >>> bits
    if x == 0 then break
    x := x - 1
  let mut out := out
  for v in low.reverse do out := out.push ⟨14+bits,v⟩
  return out

private def planLengths (lengths : Array Nat) (fast : Bool) : Array Rle := Id.run do
  let runs := runsOf lengths
  let mut nr := 1
  let mut zr := 1
  let mut nt := 0
  let mut zt := 0
  for ⟨d,n⟩ in runs do
    if n ≥ 3 then
      if d == 0 then
        zr := zr+1
        zt := zt+n
      else if n ≥ 4 then
        nr := nr+1
        nt := nt+n
  let repZero := fast || zt > 2*zr
  let repSame := fast || nt > 2*nr
  let mut prev := 8
  let mut out := #[]
  for ⟨d,n⟩ in runs do
    let mut cnt := n
    if d != 0 && prev != d then
      prev := d
      out := out.push ⟨d,0⟩
      cnt := cnt - 1
    let useRep := if d == 0 then repZero else repSame
    if useRep && (!fast || d == 0) && cnt == (if d == 0 then 11 else 7) then
      out := out.push ⟨d,0⟩
      cnt := cnt - 1
    if useRep && cnt ≥ 3 then out := repeatCode out (if d == 0 then 3 else 2) cnt
    else for _ in [0:cnt] do out := out.push ⟨d,0⟩
  return out

private def order : Array Nat := #[1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]
private def clWidth : Array Nat := #[2,4,3,2,2,4]
private def clValue : Array Nat := #[0,7,3,2,1,15]

/-- Send the depth alphabet, using Kraft completion to omit trailing zeroes. -/
def complex (w : Writer) (lengths : Array Nat) (fast : Bool := false) : Writer := Id.run do
  let plan := planLengths lengths fast
  let counts := plan.foldl (fun hs t => bump hs t.sym) (Array.replicate 18 0)
  let cl := if fast then #[4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,0,4,4] else depths counts 5
  let skip := if cl[1]! != 0 || cl[2]! != 0 then 0 else if cl[3]! != 0 then 2 else 3
  let mut w := w.bits 2 skip
  let mut total := 0
  for j in [skip:18] do
    let d := cl[order[j]!]!
    w := w.bits clWidth[d]! clValue[d]!
    if d != 0 then total := total + (32 >>> d)
    if total == 32 then break
  let table := canonical (if total < 32 then Array.replicate 18 0 else cl)
  for t in plan do
    w := (table.write w t.sym).bits (if t.sym ≥ 16 then t.sym-14 else 0) t.extra
  return w

private def orderSimple (lengths : Array Nat) (syms : Array Nat) : Array Nat := Id.run do
  let mut ss := syms
  for i in [0:ss.size] do
    for j in [i+1:ss.size] do
      if lengths[ss[j]!]! < lengths[ss[i]!]! then ss := ss.swapIfInBounds i j
  return ss

/-- Emit a codebook description, returning the matching symbol writer. -/
def storeTree (w : Writer) (hist : Array Nat) (fast : Bool := false) : Writer × Book := Id.run do
  let width := (hist.size - 1).log2 + 1
  let syms := nonzeros hist
  if syms.size ≤ 1 then
    let zeros := Array.replicate hist.size 0
    return ((w.bits 4 1).bits width (syms[0]?.getD 0), ⟨zeros,zeros⟩)
  let lengths := depths hist (if fast then 14 else 15) fast
  let book := canonical lengths
  if syms.size > 4 then return (complex w lengths fast, book)
  let sorted := orderSimple lengths syms
  let mut w := (w.bits 2 1).bits 2 (syms.size-1)
  for sym in sorted do w := w.bits width sym
  if syms.size == 4 then w := w.bits 1 (if lengths[sorted[0]!]! == 1 then 1 else 0)
  return (w,book)

end Br.EncodeHuffman

