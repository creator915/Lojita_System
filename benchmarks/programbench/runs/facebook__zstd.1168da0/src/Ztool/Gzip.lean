import Ztool.Types
namespace Ztool.Gzip
open Ztool.Types

-- RFC 1951 integers are sent low bit first; a canonical Huffman word is
-- sent high bit first. All positions in the inflater are absolute bit offsets.
private abbrev Result := Except String

private def num (a : Array Nat) (i : Nat) := a[i]?.getD 0
private def octet (a : Data) (i : Nat) := (a[i]?.getD 0).toNat

private def crcTable : Array UInt32 := Id.run do
  let mut t := #[]
  for i in [:256] do
    let mut x := i.toUInt32
    for _ in [:8] do
      x := (x >>> 1) ^^^ (if x &&& 1 == 1 then 0xedb88320 else 0)
    t := t.push x
  return t

private def crcRange (a : Data) (lo hi : Nat) : Nat := Id.run do
  let mut x : UInt32 := 0xffffffff
  for i in [lo:hi] do
    let idx := ((x ^^^ (a[i]?.getD 0).toUInt32) &&& 255).toNat
    x := (x >>> 8) ^^^ (crcTable[idx]?.getD 0)
  return (x ^^^ 0xffffffff).toNat

-- Peek may zero-extend at EOF; every consumer checks the bits it commits.
private def peek (src : Data) (bit : Nat) : Nat :=
  let p := bit / 8
  (octet src p ||| (octet src (p+1) <<< 8) ||| (octet src (p+2) <<< 16)) >>> (bit%8)

private def readBits (src : Data) (bit n : Nat) : Result Nat :=
  if bit+n > src.size*8 then .error "gzip: truncated deflate stream"
  else .ok (peek src bit &&& ((1 <<< n)-1))

private def reverseBits (n w : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:n] do r := 2*r + ((w >>> i) &&& 1)
  return r

private def lengthExtra (i : Nat) := if i == 28 then 0 else i/4-1
private def lengthBase (i : Nat) :=
  if i < 8 then i+3 else if i == 28 then 258 else 3 + ((4+i%4) <<< lengthExtra i)
private def distExtra (i : Nat) := i/2-1
private def distBase (i : Nat) :=
  if i < 4 then i+1 else 1 + ((2+i%2) <<< distExtra i)

private def clOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def fixedWidths : Array Nat :=
  Array.replicate 144 8 ++ Array.replicate 112 9 ++
  Array.replicate 24 7 ++ Array.replicate 8 8

private structure Codes where
  widths : Array Nat
  words : Array Nat
  counts : Array Nat
  first : Array Nat
  height : Nat

-- The first code at depth n is twice the next unused code at depth n-1.
private def canonical (widths : Array Nat) : Codes := Id.run do
  let mut cnt := Array.replicate 16 0
  let mut height := 0
  for n in widths do
    if n > 0 then
      cnt := cnt.set! n (num cnt n + 1)
      height := max height n
  let mut first := #[0]
  let mut nextCode := 0
  for n in [1:16] do
    nextCode := (nextCode + num cnt (n-1)) * 2
    first := first.push nextCode
  let mut cursor := first
  let mut words := #[]
  for n in widths do
    let c := num cursor n
    words := words.push (reverseBits n c)
    if n > 0 then cursor := cursor.set! n (c+1)
  return ⟨widths, words, cnt, first, height⟩

private def fixedLit := canonical fixedWidths
private def fixedDist := canonical (Array.replicate 32 5)

-- A short lookup table handles words up to nine bits. Longer words use
-- their canonical interval and a compact, length-ordered symbol vector.
private structure Tree where
  quick : Array Nat
  mask : Nat
  codes : Codes
  starts : Array Nat
  symbols : Array Nat

private def unpacker (c : Codes) : Tree := Id.run do
  let k := min c.height 9
  let mut q := Array.replicate (1 <<< k) 0
  let mut starts := #[0]
  let mut acc := 0
  for n in [1:16] do
    starts := starts.push acc
    acc := acc + num c.counts n
  let mut curs := starts
  let mut syms := Array.replicate acc 0
  for s in [:c.widths.size] do
    let n := num c.widths s
    if n != 0 then
      let i := num curs n
      syms := syms.set! i s
      curs := curs.set! n (i+1)
      if n <= k then
        let w := num c.words s
        for j in [:(1 <<< (k-n))] do q := q.set! (w + (j <<< n)) (16*s+n)
  return ⟨q, (1 <<< k)-1, c, starts, syms⟩

private def fixedLitTree := unpacker fixedLit
private def fixedDistTree := unpacker fixedDist

private def checkedTree (widths : Array Nat) (allowSingle allowEmpty : Bool) : Result Tree := do
  let c := canonical widths
  let n := c.height
  if n == 0 then
    if allowEmpty then return unpacker c
    throw "gzip: missing Huffman codes"
  let used := num c.first n + num c.counts n
  if used > (1 <<< n) then throw "gzip: oversubscribed Huffman tree"
  if used < (1 <<< n) && !(allowSingle && n == 1) then throw "gzip: incomplete Huffman tree"
  return unpacker c

private def readSym (src : Data) (bit : Nat) (t : Tree) : Result (Nat × Nat) := do
  let w := peek src bit
  let entry := num t.quick (w &&& t.mask)
  if entry != 0 then
    let stop := bit + entry%16
    if stop > 8*src.size then throw "gzip: truncated Huffman code"
    return (entry/16, stop)
  let mut v := 0
  for j in [:t.codes.height] do
    let n := j+1
    v := 2*v + ((w >>> j) &&& 1)
    let f := num t.codes.first n
    if f <= v && v-f < num t.codes.counts n then
      if bit+n > 8*src.size then throw "gzip: truncated Huffman code"
      return (num t.symbols (num t.starts n + (v-f)), bit+n)
  throw "gzip: invalid Huffman code"

private def dynamicTrees (src : Data) (bit : Nat) : Result (Nat × Tree × Tree) := do
  let hdr ← readBits src bit 14
  let nl := 257 + (hdr &&& 31)
  let nd := 1 + ((hdr >>> 5) &&& 31)
  let nc := 4 + (hdr >>> 10)
  if nl > 286 then throw "gzip: invalid literal alphabet size"
  let mut p := bit+14
  let mut c := Array.replicate 19 0
  for i in [:nc] do
    let n ← readBits src p 3
    c := c.set! (num clOrder i) n
    p := p+3
  let t ← checkedTree c false false
  let mut lens : Array Nat := #[]
  for _ in [:nl+nd] do
    if lens.size == nl+nd then break
    let (s, after) ← readSym src p t
    p := after
    if s <= 15 then lens := lens.push s
    else
      if s == 16 && lens.isEmpty then throw "gzip: no preceding code length"
      let (bits, base) := if s == 18 then (7, 11) else if s == 17 then (3, 3) else (2, 3)
      let d ← readBits src p bits
      let copies := base+d
      p := p+bits
      if lens.size + copies > nl+nd then throw "gzip: code lengths overrun alphabet"
      let value := if s == 16 then num lens (lens.size-1) else 0
      for _ in [:copies] do lens := lens.push value
  if num lens 256 == 0 then throw "gzip: missing end-of-block code"
  let lit ← checkedTree (lens.extract 0 nl) true false
  let dist ← checkedTree (lens.extract nl (nl+nd)) true true
  return (p, lit, dist)

private def readTokens (src : Data) (bit memberStart : Nat) (lit dist : Tree) (dst : Data) :
    Result (Nat × Data) := do
  let mut out := dst
  let mut p := bit
  -- Each iteration consumes at least one input bit, including end-of-block.
  for _ in [:8*src.size-bit+1] do
    let (s, after) ← readSym src p lit
    p := after
    if s < 256 then out := out.push s.toUInt8
    else if s == 256 then return (p, out)
    else
      if s > 285 then throw "gzip: reserved length symbol"
      let i := s-257
      let extra ← readBits src p (lengthExtra i)
      let n := lengthBase i + extra
      let (d, more) ← readSym src (p+lengthExtra i) dist
      if d >= 30 then throw "gzip: reserved distance symbol"
      let off ← readBits src more (distExtra d)
      p := more+distExtra d
      let back := distBase d + off
      if back > out.size-memberStart then throw "gzip: back-reference before member start"
      -- Reading the growing output implements overlapping LZ77 copies.
      for _ in [:n] do
        let b := out[out.size-back]?.getD 0
        out := out.push b
  throw "gzip: missing end of block"

private def inflate (src : Data) (pos : Nat) (dst : Data) : Result (Nat × Data) := do
  let start := dst.size
  let mut out := dst
  let mut p := 8*pos
  for _ in [:(8*(src.size-pos))/3+1] do
    let hdr ← readBits src p 3
    p := p+3
    match hdr/2 with
    | 0 =>
      let i := (p+7)/8
      if i+4 > src.size then throw "gzip: truncated stored block"
      let n := getLE src i 2
      if getLE src (i+2) 2 != 65535-n then throw "gzip: stored length mismatch"
      if i+4+n > src.size then throw "gzip: truncated stored data"
      for j in [i+4:i+4+n] do out := out.push (src[j]?.getD 0)
      p := 8*(i+4+n)
    | 1 =>
      let (after, data) ← readTokens src p start fixedLitTree fixedDistTree out
      p := after
      out := data
    | 2 =>
      let (more, lit, dist) ← dynamicTrees src p
      let (after, data) ← readTokens src more start lit dist out
      p := after
      out := data
    | _ => throw "gzip: reserved block type"
    if hdr%2 == 1 then return ((p+7)/8, out)
  throw "gzip: missing final block"

private def skipString (src : Data) (pos : Nat) : Result Nat := do
  for i in [pos:src.size] do
    if octet src i == 0 then return i+1
  throw "gzip: unterminated header string"

private def headerEnd (src : Data) (pos : Nat) : Result Nat := do
  if pos+10 > src.size then throw "gzip: truncated header"
  if getLE src pos 2 != 0x8b1f then throw "gzip: invalid magic"
  if octet src (pos+2) != 8 then throw "gzip: unsupported compression method"
  let flags := octet src (pos+3)
  if flags >= 32 then throw "gzip: reserved header flags"
  let mut p := pos+10
  if flags &&& 4 != 0 then
    if p+2 > src.size then throw "gzip: missing extra length"
    p := p+2+getLE src p 2
    if p > src.size then throw "gzip: truncated extra field"
  if flags &&& 8 != 0 then p ← skipString src p
  if flags &&& 16 != 0 then p ← skipString src p
  if flags &&& 2 != 0 then
    if p+2 > src.size then throw "gzip: truncated header checksum"
    if crcRange src pos p % 65536 != getLE src p 2 then throw "gzip: header CRC mismatch"
    p := p+2
  return p

/-- Decode one or more RFC 1952 members. Window and checksum reset per member. -/
def decode (src : Data) : Except String Data := do
  let mut out : Data := #[]
  let mut p := 0
  for _ in [:src.size/18+1] do
    let lo := out.size
    let start ← headerEnd src p
    let (tailPos, data) ← inflate src start out
    if tailPos+8 > src.size then throw "gzip: truncated trailer"
    if (data.size-lo) % 0x100000000 != getLE src (tailPos+4) 4 then throw "gzip: size mismatch"
    if crcRange data lo data.size != getLE src tailPos 4 then throw "gzip: CRC mismatch"
    p := tailPos+8
    if p == src.size then return data
    out := data
  throw "gzip: invalid member boundary"

-- Deflater. The sink keeps at most seven pending bits between writes.
private structure Sink where
  data : Data
  carry : Nat := 0
  used : Nat := 0

private def putBits (s : Sink) (n v : Nat) : Sink :=
  let k := s.used+n
  let w := s.carry ||| (v <<< s.used)
  if k < 8 then ⟨s.data, w, k⟩
  else if k < 16 then ⟨s.data.push w.toUInt8, w >>> 8, k-8⟩
  else ⟨(s.data.push w.toUInt8).push (w >>> 8).toUInt8, w >>> 16, k-16⟩

private def aligned (s : Sink) : Data :=
  if s.used == 0 then s.data else s.data.push s.carry.toUInt8

private def sendCode (s : Sink) (c : Codes) (sym : Nat) :=
  putBits s (num c.widths sym) (num c.words sym)

private def lengthIndex (n : Nat) :=
  if n <= 10 then n-3 else if n == 258 then 28 else
  let v := n-3
  let e := v.log2-2
  4*(e+1) + ((v >>> e)%4)

private def distIndex (d : Nat) :=
  if d <= 4 then d-1 else
  let v := d-1
  let e := v.log2-1
  2*(e+1) + ((v >>> e)%2)

private inductive Token where
  | lit (b : UInt8)
  | copy (len dist : Nat)

private def sendTokens (tokens : Array Token) (lit dist : Codes) (sink : Sink) : Sink := Id.run do
  let mut s := sink
  for tok in tokens do
    match tok with
    | .lit b => s := sendCode s lit b.toNat
    | .copy n d =>
      let i := lengthIndex n
      let j := distIndex d
      s := putBits (sendCode s lit (257+i)) (lengthExtra i) (n-lengthBase i)
      s := putBits (sendCode s dist j) (distExtra j) (d-distBase j)
  return sendCode s lit 256

private def add1 (a : Array Nat) (i : Nat) := a.set! i (num a i+1)

private structure Frequencies where
  lit : Array Nat
  dist : Array Nat
  extraBits : Nat

private def histogram (tokens : Array Token) : Frequencies := Id.run do
  let mut lit := (Array.replicate 286 0).set! 256 1
  let mut dist := Array.replicate 30 0
  let mut extra := 0
  for tok in tokens do
    match tok with
    | .lit b => lit := add1 lit b.toNat
    | .copy n d =>
      let i := lengthIndex n
      let j := distIndex d
      lit := add1 lit (257+i)
      dist := add1 dist j
      extra := extra + lengthExtra i + distExtra j
  return ⟨lit, dist, extra⟩

private def dot (weights widths : Array Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:min weights.size widths.size] do v := v + num weights i * num widths i
  return v

private def sendStored (src : Data) (lo hi tag : Nat) (sink : Sink) : Sink := Id.run do
  let n := hi-lo
  let mut out := aligned (putBits sink 3 tag)
  out := out ++ leBytes n 2 ++ leBytes (65535-n) 2
  for i in [lo:hi] do out := out.push (src[i]?.getD 0)
  return ⟨out, 0, 0⟩

-- Build an optimal binary prefix tree with a min-heap of active subtrees.
-- On equal weights, favor the shallower subtree to limit code depth.
private def ahead (weights depths : Array Nat) (a b : Nat) : Bool :=
  num weights a < num weights b ||
    (num weights a == num weights b && num depths a <= num depths b)

private def sift (weights depths h : Array Nat) (atIdx : Nat) : Array Nat := Id.run do
  let item := num h atIdx
  let mut heap := h
  let mut i := atIdx
  for _ in [:h.size] do
    let left := 2*i+1
    if left >= heap.size then break
    let right := left+1
    let j := if right < heap.size && ahead weights depths (num heap right) (num heap left)
      then right else left
    let child := num heap j
    if ahead weights depths item child then break
    heap := heap.set! i child
    i := j
  return heap.set! i item

private def boundedWidths (freq : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let mut weights := freq
  let mut heap := #[]
  let mut high := 0
  for i in [:freq.size] do
    if num freq i != 0 then
      heap := heap.push i
      high := i+1
  -- Keep at least two leaves so the transmitted alphabet is complete.
  for _ in [heap.size:2] do
    let i := if high < 3 then high else 0
    high := max high (i+1)
    heap := heap.push i
    weights := weights.set! i 1
  let mut depths := Array.replicate freq.size 0
  for r in [:heap.size/2] do heap := sift weights depths heap (heap.size/2-1-r)
  let mut parent := Array.replicate (2*freq.size) 0
  let mut rareFirst := #[]
  for _ in [:heap.size-1] do
    let a := num heap 0
    let last := num heap (heap.size-1)
    heap := sift weights depths (heap.pop.set! 0 last) 0
    let b := num heap 0
    if a < freq.size then rareFirst := rareFirst.push a
    if b < freq.size then rareFirst := rareFirst.push b
    let node := weights.size
    weights := weights.push (num weights a + num weights b)
    depths := depths.push (1 + max (num depths a) (num depths b))
    parent := (parent.set! a node).set! b node
    heap := sift weights depths (heap.set! 0 node) 0
  let root := num heap 0
  let mut lens := Array.replicate high 0
  let mut counts := Array.replicate (limit+1) 0
  let mut slots := 0
  depths := depths.set! root 0
  for r in [:root] do
    let i := root-1-r
    if num weights i != 0 then
      let d := num depths (num parent i) + 1
      depths := depths.set! i d
      if i < freq.size then
        let k := min d limit
        lens := lens.set! i k
        counts := add1 counts k
        slots := slots + (1 <<< (limit-k))
  if slots <= (1 <<< limit) then return lens
  -- Clipping long words can exceed Kraft capacity. Split a shorter
  -- leaf in two and remove one deepest leaf: leaf count is unchanged
  -- and one slot is recovered at the limiting depth.
  for _ in [:slots-(1 <<< limit)] do
    let mut k := 0
    for j in [1:limit] do
      if num counts j != 0 then k := j
    counts := counts.set! k (num counts k-1)
    counts := counts.set! (k+1) (num counts (k+1)+2)
    counts := counts.set! limit (num counts limit-1)
  let mut leaf := 0
  for r in [:limit] do
    let k := limit-r
    for _ in [:num counts k] do
      lens := lens.set! (num rareFirst leaf) k
      leaf := leaf+1
  return lens

private structure Run where
  sym : Nat
  extra : Nat := 0
  value : Nat := 0

private def lengthRuns (widths : Array Nat) : Array Run := Id.run do
  let mut runs := #[]
  let mut i := 0
  for _ in [:widths.size] do
    if i >= widths.size then break
    let w := num widths i
    let mut stop := i+1
    for j in [i+1:widths.size] do
      if num widths j != w then break
      stop := j+1
    let mut left := stop-i
    if w != 0 then
      runs := runs.push ⟨w, 0, 0⟩
      left := left-1
    for _ in [:left] do
      if left == 0 then break
      if left < 3 then
        runs := runs.push ⟨w, 0, 0⟩
        left := left-1
      else if w != 0 then
        let n := min left 6
        runs := runs.push ⟨16, 2, n-3⟩
        left := left-n
      else if left <= 10 then
        runs := runs.push ⟨17, 3, left-3⟩
        left := 0
      else
        let n := min left 138
        runs := runs.push ⟨18, 7, n-11⟩
        left := left-n
    i := stop
  return runs

private structure DynamicPlan where
  lit : Codes
  dist : Codes
  cl : Codes
  count : Nat
  runs : Array Run
  bits : Nat

private def dynamicPlan (f : Frequencies) : DynamicPlan := Id.run do
  let lit := canonical (boundedWidths f.lit 15)
  let dist := canonical (boundedWidths f.dist 15)
  let runs := lengthRuns lit.widths ++ lengthRuns dist.widths
  let mut freq := Array.replicate 19 0
  let mut extra := 0
  for r in runs do
    freq := add1 freq r.sym
    extra := extra+r.extra
  let cl := canonical (boundedWidths freq 7)
  let mut nc := 4
  for i in [:19] do
    if num cl.widths (num clOrder i) != 0 then nc := max nc (i+1)
  let bits := 3+14+3*nc + dot freq cl.widths + extra +
    dot f.lit lit.widths + dot f.dist dist.widths + f.extraBits
  return ⟨lit, dist, cl, nc, runs, bits⟩

private def sendDescription (p : DynamicPlan) (sink : Sink) : Sink := Id.run do
  let mut s := putBits sink 5 (p.lit.widths.size-257)
  s := putBits s 5 (p.dist.widths.size-1)
  s := putBits s 4 (p.count-4)
  for i in [:p.count] do s := putBits s 3 (num p.cl.widths (num clOrder i))
  for r in p.runs do s := putBits (sendCode s p.cl r.sym) r.extra r.value
  return s

private def sendBlock (src : Data) (lo hi tag : Nat) (tokens : Array Token) (sink : Sink) : Sink :=
  let f := histogram tokens
  let fixedBits := 3 + dot f.lit fixedLit.widths + dot f.dist fixedDist.widths + f.extraBits
  let p := dynamicPlan f
  let nf := (fixedBits+7)/8
  let nd := (p.bits+7)/8
  if hi-lo <= 65535 && hi-lo+4 <= min nf nd then sendStored src lo hi tag sink
  else if nf <= nd then sendTokens tokens fixedLit fixedDist (putBits sink 3 (tag+2))
  else sendTokens tokens p.lit p.dist (sendDescription p (putBits sink 3 (tag+4)))

private structure Tuning where
  lazyMode : Bool
  good : Nat
  defer : Nat
  nice : Nat
  probes : Nat

private def tuning (level : Nat) : Tuning :=
  match level with
  | 1 => ⟨false, 4, 4, 8, 4⟩
  | 2 => ⟨false, 4, 5, 16, 8⟩
  | 3 => ⟨false, 4, 6, 32, 32⟩
  | 4 => ⟨true, 4, 4, 16, 16⟩
  | 5 => ⟨true, 8, 16, 32, 32⟩
  | 6 => ⟨true, 8, 16, 128, 128⟩
  | 7 => ⟨true, 8, 32, 128, 256⟩
  | 8 => ⟨true, 32, 128, 258, 1024⟩
  | _ => ⟨true, 32, 258, 258, 4096⟩

-- Three-byte prefixes lead to a newest-first chain in a 32 KiB ring.
-- Offset zero is the empty link; no byte before the member is referenced.
private structure Links where
  heads : Array Nat
  older : Array Nat

private def bucket (src : Data) (p : Nat) :=
  ((octet src p <<< 10) ^^^ (octet src (p+1) <<< 5) ^^^ octet src (p+2)) &&& 32767

private def register (src : Data) (p : Nat) (tr : Links) : Links :=
  if p+3 > src.size then tr else
  let k := bucket src p
  let old := num tr.heads k
  ⟨tr.heads.set! k p, tr.older.set! (p%32768) old⟩

private def commonPrefix (src : Data) (p q cap : Nat) : Nat := Id.run do
  for i in [:cap] do
    if octet src (p+i) != octet src (q+i) then return i
  return cap

-- A result is returned only for a strictly longer match than the threshold.
private def longest (src : Data) (t : Tuning) (p threshold : Nat) (tr : Links) :
    Nat × Nat := Id.run do
  let cap := min 258 (src.size-p)
  if threshold >= cap then return (0, 0)
  let limit := if threshold >= t.good then t.probes/4 else t.probes
  let mut best := threshold
  let mut back := 0
  let mut q := num tr.heads (bucket src p)
  for _ in [:limit] do
    if q == 0 || p-q > 32506 then break
    if octet src (q+best) == octet src (p+best) && octet src q == octet src p then
      let n := commonPrefix src p q cap
      if n > best then
        best := n
        back := p-q
        if best >= t.nice || best == cap then break
    q := num tr.older (q%32768)
  if back == 0 || (t.lazyMode && best == 3 && back > 4096) then return (0, 0)
  return (best, back)

private def compress (src : Data) (level : Nat) (header : Data) : Data := Id.run do
  let mut s : Sink := ⟨header, 0, 0⟩
  if level == 0 then
    let blocks := max 1 ((src.size+65534)/65535)
    for j in [:blocks] do
      s := sendStored src (j*65535) (min ((j+1)*65535) src.size) (if j+1 == blocks then 1 else 0) s
    return aligned s
  let t := tuning level
  let mut tr : Links := ⟨Array.replicate 32768 0, Array.replicate (min 32768 src.size) 0⟩
  let mut p := 0
  let mut start := 0
  let mut tokens : Array Token := #[]
  let mut pending : Option (Nat × Nat) := none
  for _ in [:src.size] do
    if p >= src.size then break
    let (n, d) := match pending with
      | some m => m
      | none => longest src t p 2 tr
    pending := none
    tr := register src p tr
    if t.lazyMode && n >= 3 && n < t.defer then
      let m := longest src t (p+1) n tr
      if m.1 > n then pending := some m
    if n >= 3 && pending.isNone then
      tokens := tokens.push (.copy n d)
      if t.lazyMode || (n <= t.defer && p+n+3 <= src.size) then
        for j in [p+1:p+n] do tr := register src j tr
      p := p+n
    else
      tokens := tokens.push (.lit (src[p]?.getD 0))
      p := p+1
    if tokens.size == 16383 then
      s := sendBlock src start p 0 tokens s
      start := p
      tokens := #[]
  return aligned (sendBlock src start src.size 1 tokens s)

/-- Produce a deterministic RFC 1952 member. Unlike optional zstd checksums,
    the CRC in a gzip trailer is mandatory. -/
def encode (o : Options) (src : Data) : Data :=
  let level := if o.level < 0 then 1 else min 9 o.level.toNat
  let xfl := if level == 9 then 2 else if level <= 1 then 4 else 0
  let frame := compress src level #[31,139,8,0,0,0,0,0,xfl,3]
  frame ++ leBytes (crcRange src 0 src.size) 4 ++ leBytes src.size 4


def decodeMember (src : Data) (pos : Nat) : Except String (Data × Nat) := do
  let start ← headerEnd src pos
  let (tailPos, data) ← inflate src start #[]
  if tailPos+8 > src.size then throw "gzip: truncated trailer"
  if data.size % 0x100000000 != getLE src (tailPos+4) 4 then throw "gzip: size mismatch"
  if crcRange data 0 data.size != getLE src tailPos 4 then throw "gzip: CRC mismatch"
  return (data,tailPos+8)

end Ztool.Gzip
