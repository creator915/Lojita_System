import Pig.Types
namespace Pig.Trees

open Pig.Types

/-- Drain complete bytes from a low-bit-first staging register. -/
private def drain : Nat → ByteArray → Nat → ByteArray × Nat
  | 0, bs, v => (bs, v)
  | k+1, bs, v => drain k (bs.push v.toUInt8) (v >>> 8)

private def putBits (w : Bits) (v n : Nat) : Bits :=
  let reg := w.hold ||| (v <<< w.count)
  let cnt := w.count + n
  if cnt < 8 then ⟨w.bytes, reg, cnt⟩
  else
    let (bs, reg') := drain (cnt / 8) w.bytes reg
    ⟨bs, reg', cnt % 8⟩

/-- Pad the pending byte with zeroes, if there is one. -/
def align (w : Bits) : Bits :=
  if w.count == 0 then w else ⟨w.bytes.push w.hold.toUInt8, 0, 0⟩

private def little16 (bs : ByteArray) (v : Nat) : ByteArray :=
  (bs.push v.toUInt8).push (v >>> 8).toUInt8

/-- Write one or more byte-aligned stored blocks; even an empty slice emits a block. -/
def emitStored (w : Bits) (input : ByteArray) (start len : Nat) (last : Bool) : Bits := Id.run do
  let n := min len (input.size - start)
  let chunks := max 1 ((n + 65534) / 65535)
  let mut w := w
  for i in [:chunks] do
    let pos := i * 65535
    let part := min 65535 (n - pos)
    let fin := if last && i + 1 == chunks then 1 else 0
    let head := align (putBits w fin 3)
    let bs := little16 (little16 head.bytes part) (65535 - part)
    w := ⟨bs ++ input.extract (start + pos) (start + pos + part), 0, 0⟩
  return w

@[inline] private def addAt (a : Array Nat) (i v : Nat) : Array Nat :=
  a.set! i (a[i]! + v)

/-- Depth breaks equal frequencies. Equality here is intentional: the right
    child wins child-vs-child ties, but the incumbent wins incumbent-vs-child. -/
private def noLarger (freq depth : Array Nat) (a b : Nat) : Bool :=
  freq[a]! < freq[b]! || (freq[a]! == freq[b]! && depth[a]! <= depth[b]!)

private def sift (freq depth heap : Array Nat) (size root : Nat) : Array Nat := Id.run do
  let val := heap[root]!
  let mut heap := heap
  let mut pos := root
  for _ in [:size] do
    let left := 2 * pos
    if left > size then break
    let j := if left < size && noLarger freq depth (heap[left+1]!) (heap[left]!)
             then left + 1 else left
    let child := heap[j]!
    if noLarger freq depth val child then break
    heap := heap.set! pos child
    pos := j
  return heap.set! pos val

/-- Produce bounded code lengths, including zlib's mandatory second leaf
    for empty and singleton histograms. The returned alphabet stops at the
    highest nonzero length. -/
private def lengths (hist : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let elems := hist.size
  let capacity := 2 * elems
  let mut freq := hist ++ Array.replicate elems 0
  let mut depth := Array.replicate capacity 0
  let mut parent := Array.replicate capacity 0
  let mut heap := #[0]  -- heap indices start at one
  let mut used := 0
  for i in [:elems] do
    if freq[i]! != 0 then
      heap := heap.push i
      used := i + 1
  for _ in [:3 - heap.size] do
    let i := if used < 3 then used else 0
    heap := heap.push i
    freq := freq.set! i 1
    used := max used (i + 1)
  let leaves := heap.size - 1
  for k in [:leaves / 2] do
    heap := sift freq depth heap leaves (leaves / 2 - k)

  -- Record both children of every merge in pop order. Reverse traversal
  -- visits parents before children; forward traversal handles overflow ties.
  let mut order : Array Nat := #[]
  let mut size := leaves
  for k in [:leaves - 1] do
    let a := heap[1]!
    let tailVal := heap[size]!
    size := size - 1
    heap := sift freq depth (heap.set! 1 tailVal) size 1
    let b := heap[1]!
    order := (order.push a).push b
    let node := elems + k
    parent := (parent.set! a node).set! b node
    freq := freq.set! node (freq[a]! + freq[b]!)
    depth := depth.set! node (max (depth[a]!) (depth[b]!) + 1)
    heap := sift freq depth (heap.set! 1 node) size 1

  let mut lens := Array.replicate capacity 0
  let mut counts := Array.replicate (limit + 1) 0
  let mut overflow := 0
  for k in [:order.size] do
    let node := order[order.size - 1 - k]!
    let width := lens[parent[node]!]! + 1
    if width > limit then overflow := overflow + 1
    let width := min width limit
    lens := lens.set! node width
    if node < elems then counts := addAt counts width 1

  if overflow != 0 then
    for _ in [:(overflow + 1) / 2] do
      let mut b := limit - 1
      for _ in [:limit] do
        if counts[b]! != 0 then break
        b := b - 1
      counts := counts.set! b (counts[b]! - 1)
      counts := addAt counts (b + 1) 2
      counts := counts.set! limit (counts[limit]! - 1)
    let mut pos := 0
    for k in [:limit] do
      let width := limit - k
      for _ in [:counts[width]!] do
        for _ in [:order.size] do
          if order[pos]! < elems then break
          pos := pos + 1
        lens := lens.set! order[pos]! width
        pos := pos + 1
  return lens.extract 0 used

private def reverseBits (word n : Nat) : Nat := Id.run do
  let mut rev := 0
  let mut v := word
  for _ in [:n] do
    rev := (rev <<< 1) ||| (v &&& 1)
    v := v >>> 1
  return rev

private structure Alphabet where
  width : Array Nat
  word : Array Nat

private def alphabet (lens : Array Nat) : Alphabet := Id.run do
  let mut count := Array.replicate 16 0
  for n in lens do
    if n != 0 then count := addAt count n 1
  let mut next := Array.replicate 16 0
  let mut code := 0
  for i in [1:16] do
    code := (code + count[i-1]!) <<< 1
    next := next.set! i code
  let mut words := #[]
  for n in lens do
    if n == 0 then words := words.push 0
    else
      let w := next[n]!
      words := words.push (reverseBits w n)
      next := next.set! n (w + 1)
  return ⟨lens, words⟩

private def symbol (w : Bits) (a : Alphabet) (i : Nat) : Bits :=
  putBits w (a.word[i]!) (a.width[i]!)


private def fixedLit : Alphabet :=
  alphabet ((Array.replicate 144 8) ++ Array.replicate 112 9 ++
    Array.replicate 24 7 ++ Array.replicate 8 8)

private def fixedDist : Alphabet := alphabet (Array.replicate 32 5)

/-- Length and distance groups are aligned powers of two in the coordinates
    len-3 and dist-1. Length 258 has its own zero-extra-bit code. -/
private def lengthSlot (len : Nat) : Nat :=
  let x := len - 3
  if len >= 258 then 28
  else if x < 8 then x
  else
    let e := x.log2 - 2
    4 * e + (x >>> e)

private def distanceSlot (dist : Nat) : Nat :=
  let x := min 32767 (dist - 1)
  if x < 4 then x
  else
    let e := x.log2 - 1
    2 * e + (x >>> e)

private def lengthExtra (slot : Nat) : Nat := if slot == 28 then 0 else slot / 4 - 1
private def distanceExtra (slot : Nat) : Nat := slot / 2 - 1

private structure Tally where
  lit : Array Nat
  dist : Array Nat
  extra : Nat

private def tally (tokens : Array Token) : Tally := Id.run do
  let mut lf := (Array.replicate 286 0).set! 256 1
  let mut df := Array.replicate 30 0
  let mut extra := 0
  for tok in tokens do
    match tok with
    | .lit c => lf := addAt lf (c &&& 255) 1
    | .copy n d =>
      let l := lengthSlot n
      let r := distanceSlot d
      lf := addAt lf (257+l) 1
      df := addAt df r 1
      extra := extra + lengthExtra l + distanceExtra r
  return ⟨lf, df, extra⟩

private def lowBits (w : Bits) (v n : Nat) : Bits :=
  if n == 0 then w else putBits w (v &&& ((1 <<< n) - 1)) n

private def emitData (w : Bits) (tokens : Array Token) (lit dist : Alphabet) : Bits := Id.run do
  let mut w := w
  for tok in tokens do
    match tok with
    | .lit c => w := symbol w lit (c &&& 255)
    | .copy n d =>
      let l := lengthSlot n
      let r := distanceSlot d
      w := lowBits (symbol w lit (257+l)) (n-3) (lengthExtra l)
      w := lowBits (symbol w dist r) (d-1) (distanceExtra r)
  return symbol w lit 256

private structure Run where
  sym : Nat
  val : Nat

private def repeatWidth : Nat → Nat
  | 16 => 2
  | 17 => 3
  | 18 => 7
  | _ => 0

/-- Form the run sequence once, so the code-length histogram, cost and
    writing pass all describe the same header. Each alphabet starts a new run. -/
private def codeRuns (acc : Array Run) (lens : Array Nat) : Array Run := Id.run do
  let mut out := acc
  let mut prev := 65535
  let mut count := 0
  let mut lo := if lens[0]! == 0 then 3 else 4
  let mut hi := if lens[0]! == 0 then 138 else 7
  for i in [:lens.size] do
    let cur := lens[i]!
    let next := lens[i+1]?.getD 65535
    count := count + 1
    if cur != next || count >= hi then
      if count < lo then
        for _ in [:count] do out := out.push ⟨cur, 0⟩
      else if cur != 0 then
        if cur != prev then
          out := out.push ⟨cur, 0⟩
          count := count - 1
        out := out.push ⟨16, count - 3⟩
      else if count <= 10 then out := out.push ⟨17, count - 3⟩
      else out := out.push ⟨18, count - 11⟩
      count := 0
      prev := cur
      hi := if next == 0 then 138 else if next == cur then 6 else 7
      lo := if next == 0 || next == cur then 3 else 4
  return out

private def blOrder : Array Nat := #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

private def blCount (lens : Array Nat) : Nat := Id.run do
  let mut used := 4
  for i in [4:19] do
    if (lens[blOrder[i]!]?).getD 0 != 0 then used := i + 1
  return used

private def cost (freq lens : Array Nat) : Nat := Id.run do
  let mut bits := 0
  for i in [:min freq.size lens.size] do
    bits := bits + freq[i]! * lens[i]!
  return bits

private def emitDescription (w : Bits) (nLit nDist nBl : Nat) (bl : Alphabet)
    (runs : Array Run) : Bits := Id.run do
  let hdr := (nLit - 257) ||| ((nDist - 1) <<< 5) ||| ((nBl - 4) <<< 10)
  let mut w := putBits w hdr 14
  for i in [:nBl] do
    w := putBits w ((bl.width[blOrder[i]!]?).getD 0) 3
  for r in runs do
    w := putBits (symbol w bl r.sym) r.val (repeatWidth r.sym)
  return w

/-- Append a DEFLATE block, setting BFINAL to `last`. Fixed and dynamic
    blocks return the exact unpadded bit position: call `align` before
    extracting the final bytes. Block choice compares rounded byte costs
    independently of the bit position inherited from the preceding block. -/
def emit (w : Bits) (tokens : Array Token) (input : ByteArray) (start len : Nat)
    (last : Bool) : Bits := Id.run do
  let h := tally tokens
  let ll := lengths h.lit 15
  let dl := lengths h.dist 15
  let runs := codeRuns (codeRuns #[] ll) dl
  let mut bf := Array.replicate 19 0
  let mut repeatBits := 0
  for r in runs do
    bf := addAt bf r.sym 1
    repeatBits := repeatBits + repeatWidth r.sym
  let bl := lengths bf 7
  let nBl := blCount bl
  let fixedBytes := (3 + h.extra + cost h.lit fixedLit.width + cost h.dist fixedDist.width + 7) / 8
  let descBits := 14 + 3*nBl + cost bf bl + repeatBits
  let dynBytes := (3 + h.extra + cost h.lit ll + cost h.dist dl + descBits + 7) / 8
  if start + len <= input.size && len + 4 <= min fixedBytes dynBytes then
    return emitStored w input start len last
  let fin := if last then 1 else 0
  if fixedBytes <= dynBytes then
    return emitData (putBits w (2 + fin) 3) tokens fixedLit fixedDist
  let w := emitDescription (putBits w (4 + fin) 3) ll.size dl.size nBl (alphabet bl) runs
  return emitData w tokens (alphabet ll) (alphabet dl)

end Pig.Trees
