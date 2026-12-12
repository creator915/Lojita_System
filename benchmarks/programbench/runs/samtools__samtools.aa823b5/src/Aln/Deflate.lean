import LojitaCtx.Posix.Types
import Aln.Core
namespace Aln.Deflate
open LojitaCtx.Posix
open Aln.Core

abbrev Nums := Array Nat

-- good match, lazy threshold, nice match, chain budget
def tuning : Array (Nat × Nat × Nat × Nat) :=
  #[(0,0,0,0),(4,4,8,4),(4,5,16,8),(4,6,32,32),(4,4,16,16),
    (8,16,32,32),(8,16,128,128),(8,32,128,256),(32,128,258,1024),(32,258,258,4096)]

def longest (a prev : Nums) (p first best nice budget : Nat) : Nat × Nat := Id.run do
  let cap := min 258 (a.size - p)
  let mut q := first
  let mut n := best
  let mut d := 0
  for _ in [0:budget] do
    if q == 0 || p-q > 32506 || n >= cap then break
    if a[q+n]! == a[p+n]! && a[q+n-1]! == a[p+n-1]! then
      let mut k := 0
      for i in [0:cap] do
        if a[q+i]! != a[p+i]! then break
        k := k+1
      if k > n then
        n := k
        d := p-q
        if n >= nice then break
    q := prev[q]!
    if p-q >= 32506 then break
  return (n,d)

-- Distance zero denotes a literal; otherwise the first field is the copy length.
abbrev Tokens := Array (Nat × Nat)

def tokenize (a : Nums) (level : Nat) : Tokens := Id.run do
  let (good, threshold, nice, budget) := tuning[level]!
  let slow := level >= 4
  let mut head := Array.replicate 32768 0
  let mut prev := Array.replicate a.size 0
  let mut out : Tokens := #[]
  let mut resume := 0
  let mut insert := 0
  let mut len := 2
  let mut dist := 0
  for p in [0:a.size] do
    if p < insert then continue
    let mut first := 0
    if p+2 < a.size then
      let h := ((a[p]! <<< 10) ^^^ (a[p+1]! <<< 5) ^^^ a[p+2]!) &&& 32767
      first := head[h]!
      head := head.set! h p
      prev := prev.set! p first
    if p < resume then continue
    let (n,d) := if first != 0 && len < threshold then
        longest a prev p first len nice (if len >= good then budget / 4 else budget)
      else (2,0)
    if !slow then
      if d == 0 then out := out.push (a[p]!,0)
      else
        out := out.push (n,d)
        resume := p+n
        if n > threshold then insert := resume
    else if d != 0 && !(n == 3 && d > 4096) then
      if dist != 0 then out := out.push (a[p-1]!,0)
      len := n
      dist := d
    else if dist != 0 then
      out := out.push (len,dist)
      resume := p-1+len
      len := 2
      dist := 0
    else out := out.push (a[p]!,0)
  return out

-- One-based heap; on ties prefer the shallower node, then the right child.
def smaller (f depth : Nums) (x y : Nat) : Bool :=
  f[x]! < f[y]! || (f[x]! == f[y]! && depth[x]! <= depth[y]!)

def sift (f depth heap : Nums) (start : Nat) : Nums := Id.run do
  let mut h := heap
  let mut i := start
  let x := h[i]!
  for _ in [0:h.size] do
    let mut j := 2*i
    if j >= h.size then break
    if j+1 < h.size && smaller f depth h[j+1]! h[j]! then j := j+1
    if smaller f depth x h[j]! then break
    let y := h[j]!
    h := h.set! i y
    i := j
  return h.set! i x

def lengths (freq : Nums) (limit : Nat) : Nums := Id.run do
  let m := freq.size
  let mut f := freq
  let mut h := #[0]
  for i in [0:m] do
    if f[i]! != 0 then h := h.push i
  for _ in [h.size:3] do
    let i := if h.size == 1 then 0 else if h[1]! < 2 then h[1]!+1 else 0
    h := h.push i
    f := f.set! i 1
  let mut depth := Array.replicate m 0
  let mut parent := Array.replicate (2*m) 0
  let mut order := #[]
  for i in [0:(h.size-1)/2] do
    h := sift f depth h ((h.size-1)/2-i)
  for _ in [2:h.size] do
    let x := h[1]!
    let last := h.back!
    h := sift f depth (h.pop.set! 1 last) 1
    let y := h[1]!
    let k := f.size
    order := (order.push x).push y
    parent := (parent.set! x k).set! y k
    let sum := f[x]! + f[y]!
    let z := max depth[x]! depth[y]! + 1
    f := f.push sum
    depth := depth.push z
    h := sift f depth (h.set! 1 k) 1
  let mut lens := Array.replicate (2*m) 0
  let mut counts := Array.replicate (limit+1) 0
  let mut overflow := 0
  for x in order.reverse do
    let n := lens[parent[x]!]! + 1
    if n > limit then overflow := overflow+1
    let b := min limit n
    lens := lens.set! x b
    if x < m then counts := counts.modify b (· + 1)
  if overflow > 0 then
    -- Split shorter codes and redistribute widths in extraction order.
    for _ in [0:(overflow+1)/2] do
      let mut b := limit-1
      for _ in [0:limit] do
        if counts[b]! != 0 then break
        b := b-1
      counts := ((counts.modify b (· - 1)).modify (b+1) (· + 2)).modify limit (· - 1)
    let mut b := limit
    for x in order do
      if x >= m then continue
      for _ in [0:limit] do
        if counts[b]! != 0 then break
        b := b-1
      lens := lens.set! x b
      counts := counts.modify b (· - 1)
  return lens.extract 0 m

-- Low bits are sent first. Only Huffman codes are bit-reversed.
structure Bits where
  rev : Bytes := []
  val : Nat := 0
  n : Nat := 0

def Bits.put (b : Bits) (v width : Nat) : Bits :=
  let x := b.val ||| (v <<< b.n)
  let n := b.n + width
  if n < 8 then ⟨b.rev,x,n⟩
  else if n < 16 then ⟨x.toUInt8 :: b.rev,x >>> 8,n-8⟩
  else ⟨(x >>> 8).toUInt8 :: x.toUInt8 :: b.rev,x >>> 16,n-16⟩

def Bits.finish (b : Bits) : Bytes :=
  (if b.n == 0 then b.rev else b.val.toUInt8 :: b.rev).reverse

def codes (lens : Nums) : Array (Nat × Nat) := Id.run do
  let mut next := Array.replicate 17 0
  for n in lens do
    if n > 0 then next := next.modify (n+1) (· + 1)
  let mut k := 0
  for i in [1:16] do
    k := (k + next[i]!) * 2
    next := next.set! i k
  let mut result := #[]
  for n in lens do
    let mut x := next[n]!
    next := next.modify n (· + 1)
    let mut r := 0
    for _ in [0:n] do
      r := 2*r + x%2
      x := x / 2
    result := result.push (r,n)
  return result

-- A symbol followed by a value and its extra bit count.
abbrev Stream := Array (Nat × Nat × Nat)

def Bits.send (b : Bits) (lens : Nums) (s : Stream) (dist : Nums := #[]) : Bits := Id.run do
  -- The two alphabets have independent canonical codes.
  let table := if dist.isEmpty then codes lens else codes lens ++ codes dist
  let mut w := b
  for (i,v,e) in s do
    let (c,n) := table[i]!
    w := w.put c n
    if e > 0 then w := w.put v e
  return w

def lenBase : Nums :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def distBase : Nums :=
  #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,
    4097,6145,8193,12289,16385,24577]

def bucket (a : Nums) (x : Nat) : Nat := Id.run do
  for i in [1:a.size] do
    if x < a[i]! then return i-1
  return a.size-1

-- Distance symbols live at offset 288 in the combined coding table.
def symbols (ts : Tokens) : Stream := Id.run do
  let mut s := #[]
  for (v,d) in ts do
    if d == 0 then s := s.push (v,0,0)
    else
      let i := bucket lenBase v
      let j := bucket distBase d
      s := s.push (257+i,v-lenBase[i]!,if i == 28 then 0 else i/4-1)
      s := s.push (288+j,d-distBase[j]!,j/2-1)
  return s.push (256,0,0)

def hist (s : Stream) (n : Nat) : Nums :=
  s.foldl (fun a t => a.modify t.1 (· + 1)) (Array.replicate n 0)

def used (a : Nums) (least : Nat) : Nat := Id.run do
  let mut n := least
  for i in [least:a.size] do
    if a[i]! != 0 then n := i+1
  return n

def runs (a : Nums) (n : Nat) : Stream := Id.run do
  let mut out := #[]
  let mut stop := 0
  for i in [0:n] do
    if i < stop then continue
    let x := a[i]!
    let same := i > 0 && a[i-1]! == x
    let cap := if x == 0 then 138 else if same then 6 else 7
    stop := i+1
    for j in [i+1:min (i+cap) n] do
      if a[j]! != x then break
      stop := stop+1
    let count := stop-i
    if count < (if same || x == 0 then 3 else 4) then
      for _ in [0:count] do out := out.push (x,0,0)
    else if x == 0 then
      out := out.push (if count < 11 then (17,count-3,3) else (18,count-11,7))
    else
      if !same then out := out.push (x,0,0)
      out := out.push (16,count-(if same then 3 else 4),2)
  return out

def permutation : Nums := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def dynamicBlock (s : Stream) : Bytes := Id.run do
  let f := hist s 318
  let lit := lengths (f.extract 0 286) 15
  let dst := lengths (f.extract 288 318) 15
  let nl := used lit 257
  let nd := used dst 1
  let r := runs lit nl ++ runs dst nd
  let cl := lengths (hist r 19) 7
  let perm := permutation.map fun i => cl[i]!
  let nc := used perm 4
  let mut w := ((((Bits.put {} 5 3).put (nl-257) 5).put (nd-1) 5).put (nc-4) 4)
  for i in [0:nc] do w := w.put perm[i]! 3
  w := w.send cl r
  return (w.send (lit ++ #[0,0]) s dst).finish

def fixedLit : Nums :=
  Array.replicate 144 8 ++ Array.replicate 112 9 ++ Array.replicate 24 7 ++ Array.replicate 8 8

def stored (bs : Bytes) : Bytes :=
  let n := bs.length
  let m := 65535-n
  1 :: n.toUInt8 :: (n/256).toUInt8 :: m.toUInt8 :: (m/256).toUInt8 :: bs

def encode (bs : Bytes) (level : Nat) : Bytes :=
  if level == 0 then stored bs
  else
    let a := bs.toArray.map UInt8.toNat
    let s := symbols (tokenize a (if level > 9 then 6 else level))
    let fixed := ((Bits.put {} 3 3).send fixedLit s (Array.replicate 32 5)).finish
    let dyn := dynamicBlock s
    let best := if fixed.length <= dyn.length then fixed else dyn
    if a.size + 4 <= best.length then stored bs else best

end Aln.Deflate
