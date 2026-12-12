import Caesium.Types
namespace Caesium.Zlib
open Caesium.Types

private def crcTable : Array UInt32 := Id.run do
  let mut t := #[]
  for i in [:256] do
    let mut c := UInt32.ofNat i
    for _ in [:8] do
      c := (c >>> 1) ^^^ (if c &&& 1 == 1 then 0xedb88320 else 0)
    t := t.push c
  return t

def crc32 (bs : ByteArray) : Nat := Id.run do
  let mut c : UInt32 := 0xffffffff
  for b in bs.data do
    c := (c >>> 8) ^^^ crcTable[((c ^^^ b.toUInt32) &&& 255).toNat]!
  return (c ^^^ 0xffffffff).toNat

private def adler (bs : ByteArray) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for x in bs.data do
    a := (a + x.toNat) % 65521
    b := (b + a) % 65521
  return b * 65536 + a

private abbrev Ns := Array Nat
private def lens : Ns :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
private def dists : Ns :=
  #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
private def lbits (i : Nat) := if i == 28 then 0 else i / 4 - 1
private def dbits (i : Nat) := i / 2 - 1
private def order : Ns := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
private def fixedLit : Ns := Id.run do
  let mut a := #[]
  for i in [:288] do
    a := a.push (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  return a
private def fixedDist : Ns := Array.replicate 32 5

-- The bit cursor is absolute. Up to 15 bits are read at once; lookahead
-- past the payload is harmless since consuming such bits is rejected.
private def bits (s : ByteArray) (p n : Nat) : Nat :=
  let k := p / 8
  ((u16le s k + (read8 s (k+2) <<< 16)) >>> (p % 8)) &&& ((1 <<< n) - 1)

private structure Decoder where
  buckets : Array Ns
  width : Nat

private def decoder (ls : Ns) (strict := false) : Except String Decoder := do
  let mut a : Array Ns := Array.replicate 16 #[]
  let mut used := 0
  let mut w := 0
  for i in [:ls.size] do
    let n := ls[i]!
    if n != 0 then
      w := max w n
      used := used + (1 <<< (15 - n))
      a := a.modify n (·.push i)
  if used > 32768 || (used < 32768 && (strict || w > 1)) then
    throw "invalid Huffman tree"
  return ⟨a,w⟩

private def symbol (s : ByteArray) (p : Nat) (t : Decoder) :
    Except String (Nat × Nat) := do
  let mut x := bits s p t.width
  let mut code := 0
  for w in [1:t.width+1] do
    code := 2 * code + (x &&& 1)
    let b := t.buckets[w]!
    if code < b.size then return (b[code]!, p+w)
    code := code - b.size
    x := x >>> 1
  throw "invalid Huffman code"

private def dynamicTrees (s : ByteArray) (p : Nat) :
    Except String (Decoder × Decoder × Nat) := do
  let nl := bits s p 5 + 257
  let nd := bits s (p+5) 5 + 1
  let nc := bits s (p+10) 4 + 4
  if nl > 286 || nd > 30 then throw "bad dynamic header"
  let mut atBit := p+14
  let mut cl : Ns := Array.replicate 19 0
  for i in [:nc] do
    cl := cl.set! order[i]! (bits s atBit 3)
    atBit := atBit + 3
  let tree ← decoder cl true
  let mut a : Ns := #[]
  for _ in [:nl+nd] do
    if a.size == nl+nd then break
    let (v,q) ← symbol s atBit tree
    atBit := q
    if v < 16 then
      a := a.push v
    else
      if v == 16 && a.isEmpty then throw "missing previous length"
      let n := if v == 16 then 2 else if v == 17 then 3 else 7
      let count := bits s q n + (if v == 18 then 11 else 3)
      atBit := q+n
      if a.size + count > nl+nd then throw "excess tree lengths"
      let value := if v == 16 then a[a.size-1]! else 0
      for _ in [:count] do a := a.push value
  if a[256]! == 0 then throw "absent end code"
  return (← decoder (a.extract 0 nl), ← decoder (a.extract nl (nl+nd)), atBit)

private def outputLimit : Nat := 536870912

private def compressed (s : ByteArray) (start stop : Nat)
    (lit dist : Decoder) (buf : ByteArray) : Except String (ByteArray × Nat) := do
  let mut p := start
  let mut out := buf
  for _ in [:stop-start] do
    if p >= stop then throw "short deflate stream"
    let (v,q) ← symbol s p lit
    p := q
    if v < 256 then
      if out.size >= outputLimit then throw "inflate size limit"
      out := out.push (byte v)
    else if v == 256 then
      return (out,p)
    else
      if v > 285 then throw "reserved length"
      let i := v-257
      let len := lens[i]! + bits s p (lbits i)
      let (d,k) ← symbol s (p+lbits i) dist
      if d > 29 then throw "reserved distance"
      let off := dists[d]! + bits s k (dbits d)
      p := k + dbits d
      if off > out.size || p > stop then throw "bad back reference"
      if out.size + len > outputLimit then throw "inflate size limit"
      for _ in [:len] do
        let x := read8 out (out.size - off)
        out := out.push (byte x)
  throw "missing end code"

private def fixedTrees : Except String (Decoder × Decoder) := do
  return (← decoder fixedLit, ← decoder fixedDist)

def inflate (src : ByteArray) : Except String ByteArray := do
  if src.size < 8 || read8 src 0 % 16 != 8 || read8 src 0 > 120 ||
      u16be src 0 % 31 != 0 || read8 src 1 &&& 32 != 0 then
    throw "bad or unsupported zlib header"
  let stop := 8 * (src.size - 4)
  let mut p := 16
  let mut out := ByteArray.empty
  for _ in [:src.size] do
    if p+3 > stop then throw "truncated block"
    let last := bits src p 1
    let kind := bits src (p+1) 2
    p := p+3
    if kind == 0 then
      let k := (p+7)/8
      let len := u16le src k
      p := (k+4+len)*8
      if p > stop || len + u16le src (k+2) != 65535 then throw "bad stored block"
      if out.size + len > outputLimit then throw "inflate size limit"
      for i in [k+4:k+4+len] do out := out.push (byte (read8 src i))
    else
      if kind == 3 then throw "reserved block"
      let (lit,dist,start) ← if kind == 1 then do
          let (a,b) ← fixedTrees
          pure (a,b,p)
        else dynamicTrees src p
      let (o,q) ← compressed src start stop lit dist out
      out := o
      p := q
    if last == 1 then
      if (p+7)/8 != src.size-4 then throw "bad deflate payload size"
      if adler out != u32be src (src.size-4) then throw "bad Adler checksum"
      return out
  throw "missing final block"

-- Build canonical encoder tables. Send the first (high) code bit in
-- the lowest free position of the accumulator.
private structure Writer where
  buf : ByteArray := ByteArray.empty
  acc : Nat := 0
  n : Nat := 0

private def put (w : Writer) (v n : Nat) : Writer := Id.run do
  let mut acc := w.acc ||| (v <<< w.n)
  let mut k := w.n + n
  let mut out := w.buf
  for _ in [:k/8] do
    out := out.push (byte acc)
    acc := acc >>> 8
    k := k-8
  return ⟨out,acc,k⟩

private def aligned (w : Writer) : ByteArray :=
  if w.n == 0 then w.buf else w.buf.push (byte w.acc)

private structure Codes where
  lengths : Ns
  codes : Ns

private def inc (a : Ns) (i : Nat) := a.modify i (· + 1)

private def canonical (ls : Ns) : Codes := Id.run do
  let mut next : Ns := Array.replicate 16 0
  for n in ls do
    if n != 0 then next := inc next n
  let mut base := 0
  for i in [1:16] do
    let count := next[i]!
    next := next.set! i base
    base := (base + count)*2
  let mut codes := #[]
  for n in ls do
    let mut x := next[n]!
    next := inc next n
    let mut rev := 0
    for _ in [:n] do
      rev := 2*rev + x%2
      x := x/2
    codes := codes.push rev
  return ⟨ls,codes⟩

private def send (w : Writer) (t : Codes) (sym : Nat) :=
  put w t.codes[sym]! t.lengths[sym]!

private def lessNode (freq depth : Ns) (i j : Nat) : Bool :=
  freq[i]! < freq[j]! || (freq[i]! == freq[j]! && depth[i]! <= depth[j]!)

private def sift (freq depth heap : Ns) (root : Nat) : Ns := Id.run do
  let mut h := heap
  let mut i := root
  let v := h[i]!
  for _ in [:h.size] do
    let mut c := 2*i
    if c >= h.size then break
    if c+1 < h.size && lessNode freq depth h[c+1]! h[c]! then c := c+1
    let child := h[c]!
    if lessNode freq depth v child then break
    h := h.set! i child
    i := c
  return h.set! i v

-- Huffman merging with subtree depth as a secondary key. Keep extraction
-- order so overflow redistribution can preserve the frequency ordering.
private def makeLengths (counts : Ns) (limit : Nat) : Ns := Id.run do
  let mut freq := counts
  let mut heap : Ns := #[0]
  let mut n := 0
  for i in [:counts.size] do
    if counts[i]! != 0 then
      heap := heap.push i
      n := i+1
  for _ in [:2] do
    if heap.size >= 3 then break
    let j := if n < 3 then n else 0
    n := max n (j+1)
    freq := freq.set! j 1
    heap := heap.push j
  let mut depth : Ns := Array.replicate counts.size 0
  let mid := (heap.size-1)/2
  for j in [:mid] do heap := sift freq depth heap (mid-j)
  let mut children : Ns := #[]
  for _ in [:heap.size-2] do
    let a := heap[1]!
    let last := heap[heap.size-1]!
    heap := sift freq depth (heap.pop.set! 1 last) 1
    let b := heap[1]!
    children := (children.push a).push b
    let root := freq.size
    freq := freq.push (freq[a]! + freq[b]!)
    depth := depth.push (1 + max depth[a]! depth[b]!)
    heap := sift freq depth (heap.set! 1 root) 1
  let mut ls : Ns := Array.replicate freq.size 0
  let mut hist : Ns := Array.replicate (limit+1) 0
  let mut overflow := 0
  for j in [:children.size] do
    let p := children.size-1-j
    let a := children[p]!
    let w := ls[counts.size+p/2]! + 1
    if w > limit then overflow := overflow+1
    let k := min w limit
    ls := ls.set! a k
    if a < counts.size then hist := inc hist k
  if overflow > 0 then
    for _ in [:(overflow+1)/2] do
      let mut k := limit-1
      for _ in [:limit] do
        if hist[k]! > 0 then break
        k := k-1
      hist := hist.modify k (· - 1)
      hist := hist.modify (k+1) (· + 2)
      hist := hist.modify limit (· - 1)
    let mut k := limit
    for a in children do
      if a < counts.size then
        for _ in [:limit] do
          if hist[k]! > 0 then break
          k := k-1
        hist := hist.modify k (· - 1)
        ls := ls.set! a k
  return ls.extract 0 n

private structure Run where
  sym : Nat
  val : Nat := 0
  width : Nat := 0

private def runs (ls : Ns) (init : Array Run) : Array Run := Id.run do
  let mut a := init
  let mut i := 0
  for _ in [:ls.size] do
    if i >= ls.size then break
    let v := ls[i]!
    let same := i != 0 && ls[i-1]! == v
    let cap := if v == 0 then 138 else if same then 6 else 7
    let mut k := 1
    for j in [1:cap] do
      if i+j >= ls.size || ls[i+j]! != v then break
      k := k+1
    i := i+k
    if v == 0 && k >= 3 then
      a := a.push (if k < 11 then ⟨17,k-3,3⟩ else ⟨18,k-11,7⟩)
    else if k >= (if same then 3 else 4) then
      if !same then
        a := a.push {sym := v}
        k := k-1
      a := a.push ⟨16,k-3,2⟩
    else
      for _ in [:k] do a := a.push {sym := v}
  return a

private def treeHeader (ls ds : Ns) : Writer := Id.run do
  let rs := runs ds (runs ls #[])
  let mut freq := Array.replicate 19 0
  for r in rs do freq := inc freq r.sym
  let t := canonical (makeLengths freq 7)
  let mut n := 4
  for i in [4:19] do
    if t.lengths[order[i]!]?.getD 0 != 0 then n := i+1
  let mut w := put (put (put {} (ls.size-257) 5) (ds.size-1) 5) (n-4) 4
  for i in [:n] do w := put w (t.lengths[order[i]!]?.getD 0) 3
  for r in rs do w := put (send w t r.sym) r.val r.width
  return w

-- Literal or length/distance pair, already classified by code.
private structure Token where
  sym : Nat
  extraLen : Nat := 0
  dist : Nat := 0
  extraDist : Nat := 0

private def classify (bases : Ns) (x : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := bases.size
  for _ in [:5] do
    let m := (lo+hi)/2
    if x < bases[m]! then hi := m else lo := m
  return lo

private def pair (len off : Nat) : Token :=
  let i := classify lens len
  let j := classify dists off
  ⟨257+i, len-lens[i]!, j, off-dists[j]!⟩

private def cost (counts ls : Ns) : Nat := Id.run do
  let mut n := 0
  for i in [:counts.size] do
    if counts[i]! > 0 then n := n + counts[i]! * ls[i]!
  return n

private def stored (w : Writer) (src : ByteArray) (a b last : Nat) : Writer := Id.run do
  let len := b-a
  let mut buf := aligned (put w last 3)
  buf := (buf ++ le16 len) ++ le16 (65535-len)
  for i in [a:b] do buf := buf.push (byte (read8 src i))
  return {buf}

private def fixedL := canonical fixedLit
private def fixedD := canonical fixedDist

private def block (init : Writer) (src : ByteArray) (a b last : Nat)
    (tokens : Array Token) : Writer := Id.run do
  let mut lc := (Array.replicate 286 0).set! 256 1
  let mut dc := Array.replicate 30 0
  let mut bitsNeeded := 3
  for t in tokens do
    lc := inc lc t.sym
    if t.sym >= 257 then
      dc := inc dc t.dist
      bitsNeeded := bitsNeeded + lbits (t.sym-257) + dbits t.dist
  let ls := makeLengths lc 15
  let ds := makeLengths dc 15
  let header := treeHeader ls ds
  let dynamicBytes := (bitsNeeded + cost lc ls + cost dc ds + header.n + 7)/8 + header.buf.size
  let fixedBytes := (bitsNeeded + cost lc fixedLit + cost dc fixedDist + 7)/8
  if b-a <= 65535 && b-a+4 <= min fixedBytes dynamicBytes then
    return stored init src a b last
  let useDyn := dynamicBytes < fixedBytes
  let l := if useDyn then canonical ls else fixedL
  let d := if useDyn then canonical ds else fixedD
  let mut w := put init (last + (if useDyn then 4 else 2)) 3
  if useDyn then
    for x in header.buf.data do w := put w x.toNat 8
    w := put w header.acc header.n
  for t in tokens do
    w := send w l t.sym
    if t.sym >= 257 then
      w := put w t.extraLen (lbits (t.sym-257))
      w := put (send w d t.dist) t.extraDist (dbits t.dist)
  return send w l 256

private structure Tuning where
  good : Nat
  lazyLen : Nat
  nice : Nat
  chain : Nat

private def tuning : Nat → Tuning
  | 1 => ⟨4,4,8,4⟩
  | 2 => ⟨4,5,16,8⟩
  | 3 => ⟨4,6,32,32⟩
  | 4 => ⟨4,4,16,16⟩
  | 5 => ⟨8,16,32,32⟩
  | 6 => ⟨8,16,128,128⟩
  | 7 => ⟨8,32,128,256⟩
  | 8 => ⟨32,128,258,1024⟩
  | _ => ⟨32,258,258,4096⟩

private def key (s : ByteArray) (i : Nat) :=
  ((read8 s i <<< 10) ^^^ (read8 s (i+1) <<< 5) ^^^ read8 s (i+2)) &&& 32767

-- A circular chain of previous positions; size is the sentinel. Newer
-- positions win equal length ties, and the matches can overlap.
private def search (s : ByteArray) (prev : Ns) (cfg : Tuning)
    (i start threshold : Nat) : Nat × Nat := Id.run do
  let cap := min (s.size-i) 258
  if cap <= threshold then return (0,0)
  let mut best := threshold
  let mut off := 0
  let mut j := start
  let effort := if threshold >= cfg.good then cfg.chain/4 else cfg.chain
  for _ in [:effort] do
    if j >= s.size || i-j > 32506 then break
    if read8 s (j+best) == read8 s (i+best) &&
        read8 s j == read8 s i && read8 s (j+1) == read8 s (i+1) then
      let mut len := 2
      for k in [2:cap] do
        if read8 s (j+k) != read8 s (i+k) then break
        len := len+1
      if len > best then
        best := len
        off := i-j
        if best >= min cfg.nice cap then break
    j := prev[j%32768]!
  if off == 0 then return (0,0)
  return (best,off)

-- Shortest-path parsing for high-effort compression. Each position has a
-- literal edge and all prefixes of its best dictionary match. The DP can
-- be rerun with prices estimated from the previous parse's Huffman trees.
private def matchList (src : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut head := Array.replicate 32768 src.size
  let mut prev := Array.replicate (min 32768 src.size) 0
  let mut pairs := Array.emptyWithCapacity src.size
  for i in [:src.size] do
    let h := key src i
    let first := head[h]!
    pairs := pairs.push (search src prev (tuning 9) i first 2)
    prev := prev.set! (i%32768) first
    head := head.set! h i
  return pairs

private def price (widths : Ns) (k : Nat) : Nat :=
  let width := widths[k]?.getD 0
  if width == 0 then 13 else width

private def bestPath (src : ByteArray) (pairs : Array (Nat × Nat)) (ls ds : Ns) :
    Array Token := Id.run do
  let n := src.size
  let lenCost := (Array.range 259).map fun l =>
    let j := classify lens l
    price ls (257+j) + lbits j
  let mut costs := (Array.replicate (n+1) (16*n+1)).set! 0 0
  let mut steps := Array.replicate (n+1) 1
  for i in [:n] do
    let cost := costs[i]!
    let lit := cost + price ls (read8 src i)
    if lit < costs[i+1]! then
      costs := costs.set! (i+1) lit
      steps := steps.set! (i+1) 1
    let (cap,off) := pairs[i]!
    if cap < 3 then continue
    let j := classify dists off
    let base := cost + price ds j + dbits j
    for len in [3:cap+1] do
      let bits := base + lenCost[len]!
      if bits < costs[i+len]! then
        costs := costs.set! (i+len) bits
        steps := steps.set! (i+len) len
  let mut pos := n
  let mut ts := #[]
  for _ in [:n] do
    if pos == 0 then break
    let len := steps[pos]!
    pos := pos-len
    ts := ts.push (if len == 1 then {sym := read8 src pos} else pair len pairs[pos]!.2)
  return ts.reverse

private def optimize (src : ByteArray) (w : Writer) : Writer := Id.run do
  let pairs := matchList src
  let mut ls := fixedLit
  let mut ds := fixedDist
  let mut best := w
  for pass in [:4] do
    let ts := bestPath src pairs ls ds
    let stream := block w src 0 src.size 1 ts
    if pass != 0 && (stream.buf.size*8+stream.n >= best.buf.size*8+best.n) then break
    best := stream
    if stream.buf.size < 24 then break
    let mut literal := (Array.replicate 286 0).set! 256 1
    let mut distance := Array.replicate 30 0
    for t in ts do
      literal := inc literal t.sym
      if t.sym >= 257 then distance := inc distance t.dist
    ls := makeLengths literal 15
    ds := makeLengths distance 15
  return best

private def encode (src : ByteArray) (level : Nat) (initial : Writer) : Writer := Id.run do
  let cfg := tuning level
  let slow := level >= 4
  let mut head := Array.replicate 32768 src.size
  let mut prev := Array.replicate (min 32768 src.size) 0
  let mut w := initial
  let mut tokens : Array Token := #[]
  let mut beginPos := 0
  let mut nextPos := 0
  let mut insertPos := 0
  let mut pending := (0,0)
  for i in [:src.size] do
    if i < insertPos then continue
    let mut first := src.size
    if (level == 11 || i != 0 || level == 10 && u16be src 0 == u16be src 2 &&
        read8 src 0 == read8 src 1) && i+3 <= src.size then
      let h := key src i
      first := head[h]!
      prev := prev.set! (i%32768) first
      head := head.set! h i
    if i < nextPos then continue
    let (len,off) := if pending.1 != 0 then pending else search src prev cfg i first 2
    pending := (0,0)
    -- Lazy matching: prefer a longer match one literal later.
    if slow && len >= 3 && len < cfg.lazyLen && i+4 <= src.size then
      pending := search src prev cfg (i+1) head[key src (i+1)]! len
    if len < (if level == 9 then 4 else 3) || pending.1 > len || (slow && len == 3 && off > 4096) then
      tokens := tokens.push {sym := read8 src i}
      nextPos := i+1
    else
      tokens := tokens.push (pair len off)
      nextPos := i+len
      if !slow && len > cfg.lazyLen then insertPos := nextPos
    if tokens.size == 16383 then
      w := block w src beginPos nextPos 0 tokens
      beginPos := nextPos
      tokens := #[]
  return block w src beginPos src.size 1 tokens

def deflate (src : ByteArray) (level : Nat := 9) : ByteArray := Id.run do
  let flg := if level <= 1 then 1 else if level <= 5 then 94 else if level == 6 then 156 else 218
  let mut w : Writer := {buf := ⟨#[120,byte flg]⟩}
  if level == 0 || (level == 10 && src.size < 11) then
    for i in [:max 1 ((src.size+65534)/65535)] do
      let b := min src.size ((i+1)*65535)
      w := stored w src (i*65535) b (if b == src.size then 1 else 0)
  else if level == 11 && src.size <= 32768 then
    w := optimize src w
  else
    w := encode src level w
  return aligned w ++ be32 (adler src)

end Caesium.Zlib

