import Ditaa.Types
import LojitaCtx.Posix.Types
namespace Ditaa.Deflate

open Ditaa.Types LojitaCtx.Posix

-- The buffer always holds fewer than eight bits between writes. A single
-- field is at most 15 bits, so two byte extractions suffice.
structure Bits where
  out : Array UInt8 := #[0x78, 0x5e]
  buf : Nat := 0
  used : Nat := 0

def Bits.put (w : Bits) (x width : Nat) : Bits := Id.run do
  let v := w.buf ||| (x <<< w.used)
  let n := w.used + width
  if n < 8 then return ⟨w.out, v, n⟩
  let out := w.out.push (UInt8.ofNat v)
  if n < 16 then return ⟨out, v >>> 8, n - 8⟩
  return ⟨out.push (UInt8.ofNat (v >>> 8)), v >>> 16, n - 16⟩

def Bits.align (w : Bits) : Array UInt8 :=
  if w.used == 0 then w.out else w.out.push (UInt8.ofNat w.buf)

def num (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 0

def addAt (a : Array Nat) (i n : Nat) : Array Nat :=
  a.setIfInBounds i (num a i + n)

structure Tree where
  widths : Array Nat
  codes : Array Nat

def Tree.send (t : Tree) (w : Bits) (s : Nat) : Bits :=
  w.put (num t.codes s) (num t.widths s)

-- Canonical Huffman codes are sent most significant bit first, unlike
-- the integer fields. Reverse each code once at table construction.
def canonical (lens : Array Nat) : Tree := Id.run do
  let mut counts := Array.replicate 16 0
  for n in lens do
    if n != 0 then counts := addAt counts n 1
  let mut start := #[0]
  let mut code := 0
  for n in [0:15] do
    code := (code + num counts n) * 2
    start := start.push code
  let mut codes := Array.mkEmpty lens.size
  for n in lens do
    let mut v := num start n
    let mut rev := 0
    for _ in [0:n] do
      rev := rev * 2 + v % 2
      v := v / 2
    codes := codes.push rev
    start := addAt start n 1
  return ⟨lens, codes⟩

def fixedLit : Tree := canonical <| Id.run do
  let mut lens := Array.mkEmpty 288
  for i in [0:288] do
    lens := lens.push (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  return lens

def fixedDist : Tree := canonical (Array.replicate 32 5)

-- Frequency ties favor shallower subtrees. The non-strict comparison
-- selects the right child on a tie, but keeps an equally ranked parent.
def before (freq depth : Array Nat) (i j : Nat) : Bool :=
  num freq i < num freq j ||
    (num freq i == num freq j && num depth i <= num depth j)

def sift (freq depth heap : Array Nat) (root : Nat) : Array Nat := Id.run do
  let v := num heap root
  let mut a := heap
  let mut i := root
  for _ in [0:heap.size] do
    let left := 2*i + 1
    if left >= a.size then break
    let j := if left + 1 < a.size && before freq depth (num a (left+1)) (num a left)
             then left + 1 else left
    let u := num a j
    if before freq depth v u then break
    a := a.setIfInBounds i u
    i := j
  return a.setIfInBounds i v

-- Leaves are numbered by symbol. Internal nodes follow in merge order.
-- 'order' contains both children of each merge, lightest first.
def huffman (weights : Array Nat) (limit : Nat) : Tree := Id.run do
  let n := weights.size
  let mut freq := weights
  let mut heap := Array.mkEmpty n
  let mut size := 0
  for i in [0:n] do
    if num weights i != 0 then
      heap := heap.push i
      size := i + 1
  -- A one-symbol alphabet still needs two one-bit codes.
  for _ in [0:2 - heap.size] do
    let i := if size < 3 then size else 0
    size := max size (i+1)
    freq := freq.setIfInBounds i 1
    heap := heap.push i
  let mut depth := Array.replicate n 0
  for k in [0:heap.size / 2] do
    heap := sift freq depth heap (heap.size / 2 - 1 - k)
  let mut parent := Array.replicate (2*n) 0
  let mut order := Array.mkEmpty (2*n)
  for _ in [1:heap.size] do
    let i := num heap 0
    let last := num heap (heap.size-1)
    heap := sift freq depth (heap.pop.setIfInBounds 0 last) 0
    let j := num heap 0
    order := (order.push i).push j
    let p := freq.size
    freq := freq.push (num freq i + num freq j)
    depth := depth.push (1 + max (num depth i) (num depth j))
    parent := (parent.setIfInBounds i p).setIfInBounds j p
    heap := sift freq depth (heap.setIfInBounds 0 p) 0
  let mut lens := Array.replicate (2*n) 0
  let mut counts := Array.replicate (limit+1) 0
  let mut overflow := 0
  for k in [0:order.size] do
    let i := num order (order.size - 1 - k)
    let raw := num lens (num parent i) + 1
    if raw > limit then overflow := overflow + 1
    let width := min raw limit
    lens := lens.setIfInBounds i width
    if i < n then counts := addAt counts width 1
  if overflow != 0 then
    -- Split the nearest shorter code, removing one saturated code per
    -- split. Then reassign lengths in the original deletion order.
    for _ in [0:(overflow+1)/2] do
      let mut b := limit-1
      for _ in [0:limit] do
        if num counts b != 0 then break
        b := b-1
      counts := counts.setIfInBounds b (num counts b - 1)
      counts := addAt counts (b+1) 2
      counts := counts.setIfInBounds limit (num counts limit - 1)
    let mut b := limit
    for i in order do
      if i < n then
        for _ in [0:limit] do
          if num counts b != 0 then break
          b := b-1
        lens := lens.setIfInBounds i b
        counts := counts.setIfInBounds b (num counts b - 1)
  return canonical (lens.extract 0 size)

structure Run where
  sym : Nat
  value : Nat := 0
  width : Nat := 0

-- The literal and distance alphabets restart their runs independently.
def encodeWidths (runs : Array Run) (lens : Array Nat) : Array Run := Id.run do
  let mut a := runs
  let mut count := 0
  for i in [0:lens.size] do
    let x := num lens i
    count := count + 1
    if i + 1 < lens.size && num lens (i+1) == x then continue
    if x != 0 then
      a := a.push { sym := x }
      count := count - 1
    for _ in [0:count] do
      if count == 0 then break
      if count < 3 then
        a := a.push { sym := x }
        count := count - 1
      else if x != 0 then
        let k := min count 6
        a := a.push ⟨16, k-3, 2⟩
        count := count-k
      else if count <= 10 then
        a := a.push ⟨17, count-3, 3⟩
        count := 0
      else
        let k := min count 138
        a := a.push ⟨18, k-11, 7⟩
        count := count-k
  return a

def permutation : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

structure Header where
  runs : Array Run
  tree : Tree
  count : Nat
  cost : Nat

def makeHeader (lit dist : Tree) : Header := Id.run do
  let runs := encodeWidths (encodeWidths #[] lit.widths) dist.widths
  let mut freq := Array.replicate 19 0
  for r in runs do freq := addAt freq r.sym 1
  let tree := huffman freq 7
  let mut count := 4
  for i in [4:19] do
    if num tree.widths (num permutation i) != 0 then count := i+1
  let mut cost := 14 + 3 * count
  for r in runs do cost := cost + num tree.widths r.sym + r.width
  return ⟨runs, tree, count, cost⟩

def sendHeader (w : Bits) (lit dist : Tree) (h : Header) : Bits := Id.run do
  let mut b := w.put (lit.widths.size-257) 5
  b := b.put (dist.widths.size-1) 5
  b := b.put (h.count-4) 4
  for i in [0:h.count] do
    b := b.put (num h.tree.widths (num permutation i)) 3
  for r in h.runs do
    b := (h.tree.send b r.sym).put r.value r.width
  return b

-- Literal tokens only need a symbol; matches use the two symbol
-- alphabets plus their respective low-order extra bits.
structure Token where
  sym : Nat
  lenBits : Nat := 0
  dsym : Nat := 0
  distBits : Nat := 0

def copyToken (len dist : Nat) : Token :=
  let l := len - 3
  let d := dist - 1
  let a := l.log2 - 2
  let b := d.log2 - 1
  let lc := if l == 255 then 28 else 4*a + (l >>> a)
  let dc := 2*b + (d >>> b)
  ⟨257 + lc, if l == 255 then 0 else l % (1 <<< a), dc, d % (1 <<< b)⟩

def lenWidth (sym : Nat) := if sym == 285 then 0 else (sym - 257) / 4 - 1
def distWidth (sym : Nat) := sym / 2 - 1

def sendTokens (w : Bits) (tokens : Array Token) (lit dist : Tree) : Bits := Id.run do
  let mut b := w
  for t in tokens do
    b := lit.send b t.sym
    if t.sym > 256 then
      b := b.put t.lenBits (lenWidth t.sym)
      b := dist.send b t.dsym
      b := b.put t.distBits (distWidth t.dsym)
  return lit.send b 256

def cost (freq : Array Nat) (t : Tree) : Nat := Id.run do
  let mut total := 0
  for i in [0:freq.size] do
    total := total + num freq i * num t.widths i
  return total

def storeBlock (w : Bits) (data : Array UInt8) (start length : Nat) : Bits := Id.run do
  let mut out := w.align
  for k in #[length, 65535-length] do
    out := (out.push (UInt8.ofNat k)).push (UInt8.ofNat (k >>> 8))
  return { out := out ++ data.extract start (start+length) }

def flushBlock (w : Bits) (data : Array UInt8) (start length : Nat)
    (tokens : Array Token) (last : Bool) : Bits := Id.run do
  let mut lf := (Array.replicate 286 0).setIfInBounds 256 1
  let mut df := Array.replicate 30 0
  let mut extra := 0
  for t in tokens do
    lf := addAt lf t.sym 1
    if t.sym > 256 then
      df := addAt df t.dsym 1
      extra := extra + lenWidth t.sym + distWidth t.dsym
  let lit := huffman lf 15
  let dist := huffman df 15
  let h := makeHeader lit dist
  -- zlib compares rounded byte costs (including three block bits).
  let fixed := (10 + extra + cost lf fixedLit + cost df fixedDist) / 8
  let dyn := (10 + extra + cost lf lit + cost df dist + h.cost) / 8
  let w := w.put (if last then 1 else 0) 1
  if length <= 65535 && length + 4 <= min fixed dyn then
    return storeBlock (w.put 0 2) data start length
  if fixed <= dyn then
    return sendTokens (w.put 1 2) tokens fixedLit fixedDist
  return sendTokens (sendHeader (w.put 2 2) lit dist h) tokens lit dist

def byte (data : Array UInt8) (i : Nat) := (data[i]?.getD 0).toNat

-- With a 15-bit table and hash shift 5 only the last three bytes
-- contribute. Positions are absolute; zero is the empty-chain sentinel.
def hash3 (data : Array UInt8) (i : Nat) : Nat :=
  ((byte data i <<< 10) ^^^ (byte data (i+1) <<< 5) ^^^ byte data (i+2)) &&& 32767

def longest (data : Array UInt8) (links : Array Nat) (i head prev : Nat) :
    Nat × Nat := Id.run do
  let cap := min 258 (data.size-i)
  let limit := i - 32506
  if head == 0 || head < limit || cap <= prev then return (2, 0)
  let mut pos := head
  let mut best := prev
  let mut distance := 0
  -- Level 4: up to 16 links, stopping at a nice length of 16.
  for _ in [0:16] do
    if byte data (pos+best) == byte data (i+best) &&
       byte data (pos+best-1) == byte data (i+best-1) &&
       byte data pos == byte data i && byte data (pos+1) == byte data (i+1) then
      let mut len := 2
      for k in [2:cap] do
        if byte data (pos+k) != byte data (i+k) then break
        len := k+1
      if len > best then
        best := len
        distance := i-pos
        if best >= 16 || best == cap then break
    pos := num links (pos &&& 32767)
    if pos <= limit then break
  if distance == 0 || (best == 3 && distance > 4096) then return (2, 0)
  return (best, distance)

-- 'doneBytes' tracks bytes already covered by tokens. If i > doneBytes,
-- the previous byte is pending a one-step lazy decision. If i < doneBytes,
-- keep inserting the interiors of matches without probing for new ones.
def deflate (data : Array UInt8) : Array UInt8 := Id.run do
  let mut heads := Array.replicate 32768 0
  let mut links := Array.replicate 32768 0
  let mut doneBytes := 0
  let mut blockStart := 0
  let mut prev := 2
  let mut distance := 0
  let mut tokens : Array Token := #[]
  let mut w : Bits := {}
  for i in [0:data.size+1] do
    let mut head := 0
    if i+2 < data.size then
      let h := hash3 data i
      head := num heads h
      heads := heads.setIfInBounds h i
      links := links.setIfInBounds (i &&& 32767) head
    if i < doneBytes then continue
    let candidate := if prev < 4 && head != 0 then longest data links i head prev
                     else (2, 0)
    if prev >= 3 && candidate.1 <= prev then
      tokens := tokens.push (copyToken prev distance)
      doneBytes := doneBytes + prev
      prev := 2
    else
      if i > doneBytes then
        tokens := tokens.push { sym := byte data doneBytes }
        doneBytes := doneBytes + 1
      prev := candidate.1
      distance := candidate.2
    -- A trailing literal is tallied as part of the final flush, even
    -- when it exactly fills the symbol buffer.
    if i < data.size && tokens.size == 16383 then
      w := flushBlock w data blockStart (doneBytes-blockStart) tokens false
      blockStart := doneBytes
      tokens := #[]
  return (flushBlock w data blockStart (doneBytes-blockStart) tokens true).align

-- Unbounded natural sums allow reduction modulo 65521 just once at the end.
def adler32 (data : Array UInt8) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for v in data do
    a := a + v.toNat
    b := b + a
  return (b % 65521) * 65536 + a % 65521

-- A complete zlib stream: CMF/FLG, DEFLATE blocks and big-endian Adler-32.
def compress (data : Array UInt8) : Array UInt8 := Id.run do
  let mut out := deflate data
  let sum := adler32 data
  for i in #[24, 16, 8, 0] do
    out := out.push (UInt8.ofNat (sum >>> i))
  return out

end Ditaa.Deflate
