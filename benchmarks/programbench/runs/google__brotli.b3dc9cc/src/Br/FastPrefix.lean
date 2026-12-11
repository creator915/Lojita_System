import Br.Types
namespace Br.FastPrefix

open Br.Types

-- Low bits not yet flushed are kept separately so a raw block can align
-- without revisiting the last byte of a preceding compressed block.
structure Sink where
  bytes : Octets := #[]
  low : Nat := 0
  used : Nat := 0
  deriving Inhabited

def Sink.sizeBits (s : Sink) := s.bytes.size * 8 + s.used

def Sink.put (s : Sink) (n v : Nat) : Sink := Id.run do
  let k := s.used + n
  let val := s.low ||| ((v % (1 <<< n)) <<< s.used)
  let mut a := s.bytes
  for j in [0:k/8] do
    a := a.push (val >>> (8*j)).toUInt8
  return ⟨a, val >>> (k/8*8), k%8⟩

def Sink.aligned (s : Sink) : Sink :=
  if s.used == 0 then s else ⟨s.bytes.push s.low.toUInt8, 0, 0⟩

def bumps (a : Array Nat) (i : Nat) : Array Nat := a.modify i (·+1)

def reverseBits (n v : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [0:n] do acc := (acc <<< 1) ||| ((v >>> i) &&& 1)
  return acc

structure Code where
  depth : Array Nat
  word : Array Nat
  deriving Inhabited

def mkCode (d : Array Nat) : Code := Id.run do
  let mut hist := Array.replicate 16 0
  for l in d do if l > 0 then hist := bumps hist l
  let mut next := Array.replicate 16 0
  for i in [1:16] do next := next.set! i ((next[i-1]! + hist[i-1]!) * 2)
  let mut vals := #[]
  for l in d do
    vals := vals.push (reverseBits l next[l]!)
    if l > 0 then next := bumps next l
  return ⟨d, vals⟩

def Sink.sym (s : Sink) (c : Code) (i : Nat) := s.put c.depth[i]! c.word[i]!

structure Node where
  wt : Nat
  idx : Nat := 0
  left : Nat := 0
  right : Nat := 0
  deriving Inhabited

def sift (gap : Nat) (v : Node) (nodes : Array Node) (j fuel : Nat) : Array Node :=
  match fuel with
  | 0 => nodes.set! j v
  | f+1 =>
    if j >= gap && nodes[j-gap]!.wt > v.wt then
      sift gap v (nodes.set! j nodes[j-gap]!) (j-gap) f
    else nodes.set! j v

def sortByWeight (a : Array Node) (fast : Bool) : Array Node := Id.run do
  let mut a := a
  let gaps := if fast && a.size >= 13 then #[132,57,23,10,4,1] else #[1]
  for gap in gaps do
    for i in [gap:a.size] do a := sift gap a[i]! a i (i/gap)
  return a

-- Two sorted queues (remaining leaves, then constructed parents).  The
-- tie between an equal-weight leaf and a parent is resolved at the leaf.
def depthPass (weights : Array Nat) (floor : Nat) (fast : Bool) : Array Nat := Id.run do
  let mut tree := #[]
  for j in [0:weights.size] do
    let i := weights.size - 1 - j
    if weights[i]! != 0 then
      tree := tree.push { wt := max floor weights[i]!, idx := i : Node }
  let mut ds := Array.replicate weights.size 0
  let cnt := tree.size
  if cnt <= 1 then return ds
  tree := sortByWeight tree fast
  let mut leaf := 0
  let mut parent := cnt
  for _ in [1:cnt] do
    let a := if leaf < cnt && (parent >= tree.size || tree[leaf]!.wt <= tree[parent]!.wt) then leaf else parent
    if a == leaf && leaf < cnt then leaf := leaf+1 else parent := parent+1
    let b := if leaf < cnt && (parent >= tree.size || tree[leaf]!.wt <= tree[parent]!.wt) then leaf else parent
    if b == leaf && leaf < cnt then leaf := leaf+1 else parent := parent+1
    tree := tree.push { wt := tree[a]!.wt + tree[b]!.wt, left := a, right := b }
  let mut internal := Array.replicate tree.size 0
  for j in [0:tree.size] do
    let i := tree.size-1-j
    let t := tree[i]!
    let d := internal[i]!
    if i < cnt then ds := ds.set! t.idx d
    else internal := (internal.set! t.left (d+1)).set! t.right (d+1)
  return ds

def depths (weights : Array Nat) (maxDepth : Nat) (fast : Bool) : Array Nat := Id.run do
  for power in [0:25] do
    let ds := depthPass weights (1 <<< power) fast
    if ds.all (· <= maxDepth) then return ds
  return depthPass weights (weights.foldl max 1) fast

structure RunSym where
  sym : Nat
  extra : Nat := 0
  deriving Inhabited

def emitRun (old : Array RunSym) (value count : Nat) (enable special : Bool) (prev : Nat) : Array RunSym := Id.run do
  let mut dst := old
  if !enable then
    for _ in [0:count] do dst := dst.push ⟨value,0⟩
    return dst
  let mut n := count
  if value != 0 && value != prev then
    dst := dst.push ⟨value,0⟩
    n := n-1
  let zero := value == 0
  let width := if zero then 3 else 2
  if (zero || special) && n == (1 <<< width) + 3 then
    dst := dst.push ⟨value,0⟩
    n := n-1
  if n < 3 then
    for _ in [0:n] do dst := dst.push ⟨value,0⟩
    return dst
  n := n-3
  let mut stack := []
  for _ in [0:16] do
    stack := (n % (1 <<< width)) :: stack
    if n < (1 <<< width) then break
    n := (n >>> width)-1
  for e in stack do dst := dst.push ⟨if zero then 17 else 16,e⟩
  return dst

def packRuns (ds : Array Nat) (repeatZ repeatD : Bool) (special : Bool := true) : Array RunSym := Id.run do
  let mut dst := #[]
  let mut start := 0
  let mut prev := 8
  for i in [0:ds.size] do
    let v := ds[i]!
    if ds[i+1]? != some v then
      if v != 0 || i+1 != ds.size then
        dst := emitRun dst v (i+1-start) (if v == 0 then repeatZ else repeatD) special prev
        if v != 0 then prev := v
      start := i+1
  return dst

def codeOrder : Array Nat := #[1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]

def writeLengthTree (s : Sink) (lens : Array Nat) (one : Bool) : Sink := Id.run do
  let skip := if lens[1]! + lens[2]! != 0 then 0 else if lens[3]! != 0 then 2 else 3
  let mut s := s.put 2 skip
  let mut stop := if one then 18 else 0
  if !one then
    for j in [0:18] do if lens[codeOrder[j]!]! != 0 then stop := j+1
  let vals := #[0,7,3,2,1,15]
  let widths := #[2,4,3,2,2,4]
  for j in [skip:stop] do
    let d := lens[codeOrder[j]!]!
    s := s.put widths[d]! vals[d]!
  return s

def writeSymbols (s : Sink) (c : Code) (rs : Array RunSym) : Sink := Id.run do
  let mut s := s
  for r in rs do
    s := s.sym c r.sym
    if r.sym == 16 then s := s.put 2 r.extra
    if r.sym == 17 then s := s.put 3 r.extra
  return s

def fixedLengthCode : Array Nat := #[4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,0,4,4]

def literalTree (s : Sink) (hist : Array Nat) (c : Code) : Sink := Id.run do
  let mut syms := #[]
  for j in [0:hist.size] do if hist[j]! > 0 then syms := syms.push j
  if syms.size <= 4 then
    if syms.size == 0 then syms := #[0]
    for i in [0:syms.size] do
      for j in [i+1:syms.size] do
        if c.depth[syms[i]!]! > c.depth[syms[j]!]! then
          syms := syms.swapIfInBounds i j
    let mut s := s.put 4 (1 + 4*(syms.size-1))
    for x in syms do s := s.put 8 x
    if syms.size == 4 then s := s.put 1 (if c.depth[syms[0]!]! == 1 then 1 else 0)
    return s
  let header := writeLengthTree s fixedLengthCode false
  return writeSymbols header (mkCode fixedLengthCode) (packRuns c.depth true true false)

def repeatProfitable (ds : Array Nat) (wantZero : Bool) : Bool := Id.run do
  let mut start := 0
  let mut total := 0
  let mut cnt := 1
  for i in [0:ds.size] do
    let v := ds[i]!
    if ds[i+1]? != some v then
      let n := i+1-start
      if (v == 0) == wantZero && (v != 0 || i+1 != ds.size) &&
          n >= (if wantZero then 3 else 4) then
        total := total+n
        cnt := cnt+1
      start := i+1
  return total > cnt*2

def metaTree (s : Sink) (ds : Array Nat) (repeatD : Bool) : Sink := Id.run do
  let rs := packRuns ds (repeatProfitable ds true) repeatD
  let mut hist := Array.replicate 18 0
  for r in rs do hist := bumps hist r.sym
  let ls := depths hist 5 false
  let one := ls.all (· == 0)
  let header := writeLengthTree s (if one then hist.map (fun w => min w 1) else ls) one
  return writeSymbols header (mkCode ls) rs

end Br.FastPrefix

