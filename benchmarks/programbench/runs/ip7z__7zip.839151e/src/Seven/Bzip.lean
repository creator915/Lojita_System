import LojitaCtx.Posix.Types
namespace Seven.Bzip
open LojitaCtx.Posix

-- BZip2 uses the non-reflected, most-significant-bit-first CRC-32.
private def crcTable : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun x _ =>
    (x <<< 1) ^^^ (if x &&& 0x80000000 == 0 then 0 else 0x04c11db7))
    (UInt32.ofNat n <<< 24)

private def crc (a : Array UInt8) : UInt32 :=
  (a.foldl (fun (c : UInt32) v => (c <<< 8) ^^^
    crcTable[((c >>> 24) ^^^ v.toUInt32).toNat]!) 0xffffffff) ^^^ 0xffffffff

private def combine (total blk : UInt32) : UInt32 :=
  ((total <<< 1) ||| (total >>> 31)) ^^^ blk

private def mask (n : Nat) := (1 <<< n) - 1

private def front {α : Type} [Inhabited α] (a : Array α) (i : Nat) : Array α := Id.run do
  if i == 0 then return a
  let x := a[i]!
  let mut r := a
  for k in [:i] do
    let j := i-k
    r := r.set! j r[j-1]!
  return r.set! 0 x

private structure Cursor where
  src : Array UInt8
  bit : Nat := 0

private abbrev Reader := StateT Cursor (Except String)

private def bits (n : Nat) : Reader Nat := fun s => do
  let stop := s.bit+n
  if stop > s.src.size*8 then throw "Unexpected end of BZip2 stream"
  let last := (stop+7)/8
  let mut acc := 0
  for i in [s.bit/8:last] do acc := (acc <<< 8) ||| s.src[i]!.toNat
  return ((acc >>> (last*8-stop)) &&& mask n, { s with bit := stop })

-- For each code length: its first canonical code, the count at that
-- length, and the first associated symbol's offset in the permutation.
private structure Table where
  first : Array Nat
  count : Array Nat
  offset : Array Nat
  perm : Array Nat
  lo : Nat
  hi : Nat
  deriving Inhabited

private def table (lens : Array Nat) : Except String Table := do
  let mut count := Array.replicate 21 0
  let mut lo := 20
  let mut hi := 0
  for n in lens do
    if n < 1 || n > 20 then throw "Invalid BZip2 code length"
    count := count.modify n (·+1)
    lo := min lo n
    hi := max hi n
  let mut first := Array.replicate 21 0
  let mut offset := Array.replicate 21 0
  let mut perm := #[]
  let mut code := 0
  for n in [1:hi+1] do
    first := first.set! n code
    offset := offset.set! n perm.size
    if code+count[n]! > 1 <<< n then throw "Oversubscribed BZip2 Huffman table"
    for s in [:lens.size] do
      if lens[s]! == n then perm := perm.push s
    code := (code+count[n]!) <<< 1
  return ⟨first,count,offset,perm,lo,hi⟩

private def symbol (t : Table) : Reader Nat := do
  let mut code ← bits t.lo
  for n in [t.lo:t.hi+1] do
    let fstCode := t.first[n]!
    if code ≥ fstCode && code < fstCode+t.count[n]! then
      return t.perm[t.offset[n]!+(code-fstCode)]!
    if n < t.hi then code := (code <<< 1) ||| (← bits 1)
  throw "Invalid BZip2 Huffman code"

private def alphabet : Reader (Array UInt8) := do
  let used ← bits 16
  let mut chars := #[]
  for g in [:16] do
    if used.testBit (15-g) then
      let lows ← bits 16
      for k in [:16] do
        if lows.testBit (15-k) then chars := chars.push (UInt8.ofNat (16*g+k))
  if chars.isEmpty then throw "Empty BZip2 alphabet"
  return chars

private def unary (limit : Nat) : Reader Nat := do
  for i in [:limit] do
    if (← bits 1) == 0 then return i
  throw "Invalid BZip2 selector"

private def selectors (groups n : Nat) : Reader (Array Nat) := do
  let mut q := Array.range groups
  let mut a := #[]
  for _ in [:n] do
    let i ← unary groups
    q := front q i
    a := a.push q[0]!
  return a

private def readLen : Nat → Nat → Reader Nat
  | 0, _ => throw "Truncated BZip2 code lengths"
  | fuel+1, n => do
    if n < 1 || n > 20 then throw "Invalid BZip2 code length"
    if (← bits 1) == 0 then return n
    let sign ← bits 1
    readLen fuel (if sign == 0 then n+1 else n-1)

private def readTable (alpha : Nat) : Reader Table := do
  let fuel := 1 + 8*(← get).src.size
  let mut n ← bits 5
  let mut lens := #[]
  for _ in [:alpha] do
    n ← readLen fuel n
    lens := lens.push n
  match table lens with
  | .ok t => return t
  | .error e => throw e

private def column (chars : Array UInt8) (tabs : Array Table) (sels : Array Nat)
    (limit : Nat) : Reader (Array UInt8) := do
  let mut mtf := chars
  let mut col := #[]
  let mut run := 0
  let mut weight := 1
  for g in sels do
    let t := tabs[g]!
    for _ in [:50] do
      let v ← symbol t
      if v < 2 then
        run := run + (v+1)*weight
        if col.size+run > limit then throw "BZip2 block exceeds declared size"
        weight := weight*2
      else
        if run > 0 then
          let x := mtf[0]!
          for _ in [:run] do col := col.push x
          run := 0
          weight := 1
        if v == chars.size+1 then return col
        if col.size == limit || v-1 ≥ mtf.size then throw "Invalid BZip2 block"
        mtf := front mtf (v-1)
        col := col.push mtf[0]!
  throw "Missing BZip2 end-of-block"

-- Stable occurrence ranks pair each row in the sorted first column with a
-- row in the last column. Following this permutation reads bytes forwards.
private def undoBlock (last : Array UInt8) (origin : Nat) : Except String (Array UInt8) := do
  if origin ≥ last.size then throw "Invalid BZip2 primary index"
  let mut freq := Array.replicate 256 0
  for c in last do freq := freq.modify c.toNat (·+1)
  let mut nextAt := Array.replicate 256 0
  let mut off := 0
  for i in [:256] do
    nextAt := nextAt.set! i off
    off := off + freq[i]!
  let mut perm := Array.replicate last.size 0
  for i in [:last.size] do
    let c := last[i]!.toNat
    let j := nextAt[c]!
    perm := perm.set! j i
    nextAt := nextAt.set! c (j+1)
  let mut row := origin
  let mut out := #[]
  let mut copies := 0
  let mut prev : UInt8 := 0
  for _ in [:last.size] do
    row := perm[row]!
    let x := last[row]!
    if copies == 4 then
      for _ in [:x.toNat] do out := out.push prev
      copies := 0
    else
      out := out.push x
      copies := if x == prev then copies+1 else 1
      prev := x
  if copies == 4 then throw "Truncated BZip2 byte run"
  return out

private def readBlock (limit : Nat) : Reader (Bytes × UInt32) := do
  let expect := UInt32.ofNat (← bits 32)
  if (← bits 1) != 0 then throw "Legacy randomized BZip2 block is unsupported"
  let origin ← bits 24
  let chars ← alphabet
  let groups ← bits 3
  let n ← bits 15
  if groups < 2 || groups > 6 || n == 0 || n > 18002 then throw "Invalid BZip2 group count"
  let sels ← selectors groups n
  let mut tabs := #[]
  for _ in [:groups] do tabs := tabs.push (← readTable (chars.size+2))
  let last ← column chars tabs sels limit
  match undoBlock last origin with
  | .error e => throw e
  | .ok raw =>
    if crc raw != expect then throw "BZip2 block CRC error"
    return (raw.toList,expect)

private def readHeader : Reader Nat := do
  if (← bits 24) != 0x425a68 then throw "Invalid BZip2 header"
  let v ← bits 8
  if v < 49 || v > 57 then throw "Invalid BZip2 block size"
  return 100000*(v-48)

private def readBlocks : Nat → Nat → UInt32 → List Bytes → Reader Bytes
  | 0, _, _, _ => throw "Invalid BZip2 block count"
  | fuel+1, limit, acc, chunks => do
    let marker ← bits 48
    if marker == 0x314159265359 then
      let (out,c) ← readBlock limit
      readBlocks fuel limit (combine acc c) (out :: chunks)
    else if marker == 0x177245385090 then
      if (← bits 32) != acc.toNat then throw "BZip2 stream CRC error"
      let pos := (← get).bit
      let _ ← bits ((8-pos%8)%8)
      let s ← get
      if s.bit == 8*s.src.size then return chunks.reverse.flatten
      readBlocks fuel (← readHeader) 0 chunks
    else throw "Invalid BZip2 block marker"

/-- Decode one or more consecutive byte-aligned BZh streams, checking both CRC levels. -/
def decodeData (bs : Bytes) : Except String Bytes := do
  let a := bs.toArray
  let read : Reader Bytes := do readBlocks (a.size+1) (← readHeader) 0 []
  let (raw,_) ← read.run ⟨a,0⟩
  return raw


private structure Sink where
  data : Array UInt8 := #[]
  tailBits : Nat := 0
  width : Nat := 0

private def putBits (s : Sink) (n v : Nat) : Sink := Id.run do
  let w := s.width+n
  let x := (s.tailBits <<< n) ||| (v &&& mask n)
  let mut data := s.data
  for j in [:w/8] do data := data.push (UInt8.ofNat (x >>> (w-8*(j+1))))
  return ⟨data,x &&& mask (w%8),w%8⟩

private def emitRun (dst : Array UInt8) (x : UInt8) (n : Nat) : Array UInt8 := Id.run do
  let mut a := dst
  for _ in [:min n 4] do a := a.push x
  return if n ≥ 4 then a.push (UInt8.ofNat (n-4)) else a

private def packRuns (raw : Array UInt8) : Array UInt8 := Id.run do
  let mut dst := #[]
  let mut prev : UInt8 := 0
  let mut n := 0
  for x in raw do
    if x != prev || n == 255 then
      dst := emitRun dst prev n
      prev := x
      n := 0
    n := n+1
  return emitRun dst prev n

-- Stable counting sort. At each doubling step the input is already ordered
-- by the class of the second half of the cyclic prefix.
private def countOrder (src : Array Nat) (key : Nat → Nat) (k : Nat) : Array Nat := Id.run do
  let mut bins := Array.replicate k 0
  for i in src do bins := bins.modify (key i) (·+1)
  let mut pos := 0
  for i in [:k] do
    let nx := pos+bins[i]!
    bins := bins.set! i pos
    pos := nx
  let mut out := Array.replicate src.size 0
  for x in src do
    let i := key x
    let j := bins[i]!
    out := out.set! j x
    bins := bins.set! i (j+1)
  return out

private def advance (i delta n : Nat) : Nat :=
  if i+delta ≥ n then i+delta-n else i+delta

private def sortBlock (a : Array UInt8) : Array UInt8 × Nat := Id.run do
  let n := a.size
  if n == 0 then return (#[],0)
  let mut order := countOrder (Array.range n) (fun i => a[i]!.toNat) 256
  let mut rank := Array.replicate n 0
  let mut k := 1
  for j in [1:n] do
    let i := order[j]!
    if a[i]! != a[order[j-1]!]! then k := k+1
    rank := rank.set! i (k-1)
  let mut stride := 1
  for _ in [:n.log2+1] do
    if k == n || stride ≥ n then break
    let shifted := order.map fun i => if i < stride then i+n-stride else i-stride
    order := countOrder shifted (fun i => rank[i]!) k
    let mut updated := Array.replicate n 0
    k := 1
    for j in [1:n] do
      let x := order[j]!
      let y := order[j-1]!
      if rank[x]! != rank[y]! || rank[advance x stride n]! != rank[advance y stride n]! then
        k := k+1
      updated := updated.set! x (k-1)
    rank := updated
    stride := stride*2
  let mut last := #[]
  let mut origin := 0
  for j in [:n] do
    let i := order[j]!
    if i == 0 then origin := j
    last := last.push a[if i == 0 then n-1 else i-1]!
  return (last,origin)

private def inventory (col : Array UInt8) : Array UInt8 × Array Nat := Id.run do
  let present := col.foldl (fun seen c => seen.set! c.toNat true) (Array.replicate 256 false)
  let mut chars := #[]
  let mut masks := #[]
  for g in [:16] do
    let mut v := 0
    for j in [:16] do
      let i := g*16+j
      if present[i]! then
        chars := chars.push (UInt8.ofNat i)
        v := v ||| (1 <<< (15-j))
    masks := masks.push v
  return (chars,masks)

private def emitZeros (dst : Array Nat) (run : Nat) : Array Nat := Id.run do
  let mut v := run
  let mut a := dst
  for _ in [:run.log2+1] do
    if v == 0 then break
    let q := v-1
    a := a.push (q%2)
    v := q/2
  return a

private def mtfSymbols (last chars : Array UInt8) : Array Nat := Id.run do
  let mut alphabet := chars
  let mut out := #[]
  let mut run := 0
  for x in last do
    if x == alphabet[0]! then run := run+1 else
      out := emitZeros out run
      run := 0
      let i := alphabet.idxOf x
      alphabet := front alphabet i
      out := out.push (i+1)
  return (emitZeros out run).push (chars.size+1)

private inductive CodeTree where
  | leaf (symbol : Nat)
  | branch (a b : CodeTree)

private abbrev Weighted := Nat × CodeTree

private def insertTree (t : Weighted) : List Weighted → List Weighted
  | [] => [t]
  | h :: tl => if t.1 < h.1 then t :: h :: tl else h :: insertTree t tl

private def joinTree : Nat → List Weighted → CodeTree
  | fuel+1, a :: b :: tl => joinTree fuel (insertTree (a.1+b.1, .branch a.2 b.2) tl)
  | _, h :: _ => h.2
  | _, [] => .leaf 0

private def codeDepths : CodeTree → Nat → Array Nat → Array Nat
  | .leaf s, d, acc => acc.set! s d
  | .branch a b, d, acc => codeDepths b (d+1) (codeDepths a (d+1) acc)

private def balanced (alpha : Nat) : Array Nat :=
  let w := (alpha-1).log2+1
  (Array.range alpha).map fun i => if i < 2*alpha-(1 <<< w) then w else w-1

private def frequencyLengths (counts : Array Nat) : Array Nat := Id.run do
  let alpha := counts.size
  let mut q := []
  for i in [:alpha] do q := insertTree (max 1 counts[i]!, .leaf i) q
  let lens := codeDepths (joinTree alpha q) 0 (Array.replicate alpha 0)
  if lens.any (· > 20) then return balanced alpha
  return lens

private def codes (lens : Array Nat) : Array Nat := Id.run do
  let mut c := 0
  let mut a := Array.replicate lens.size 0
  for n in [1:21] do
    c := c*2
    for i in [:lens.size] do
      if lens[i]! == n then
        a := a.set! i c
        c := c+1
  return a

private def writeLengths (s : Sink) (lens : Array Nat) : Sink := Id.run do
  let mut prev := lens[0]!
  let mut out := putBits s 5 prev
  for v in lens do
    for _ in [:v-prev] do out := putBits out 2 2
    for _ in [:prev-v] do out := putBits out 2 3
    out := putBits out 1 0
    prev := v
  return out

private def trainTables (syms : Array Nat) (alpha : Nat) : Array (Array Nat) × Array Nat := Id.run do
  let n := syms.size
  let k := if n<200 then 2 else if n<600 then 3 else if n<1200 then 4 else if n<2400 then 5 else 6
  let freq := syms.foldl (fun a i => a.modify i (·+1)) (Array.replicate alpha 0)
  let mut remain := n
  let mut start := 0
  let mut tables := Array.replicate k (Array.replicate alpha 15)
  for j in [:k] do
    let need := remain/(k-j)
    let mut stop := start
    let mut sum := 0
    for _ in [start:alpha] do
      if sum >= need then break
      sum := sum + freq[stop]!
      stop := stop+1
    if stop>start+1 && j != 0 && j+1 != k && j%2 == 1 then
      stop := stop-1
      sum := sum-freq[stop]!
    tables := tables.set! (k-j-1) ((Array.range alpha).map fun i => if start ≤ i && i < stop then 0 else 15)
    remain := remain-sum
    start := stop
  let mut selectors := #[]
  for _ in [:4] do
    selectors := #[]
    let mut hist := Array.replicate k (Array.replicate alpha 0)
    for j in [:(n+49)/50] do
      let fromPos := j*50
      let lim := min (fromPos+50) n
      let mut ix := 0
      let mut cost := 10000000
      for t in [:k] do
        let ls := tables[t]!
        let mut val := 0
        for pos in [fromPos:lim] do val := val+ls[syms[pos]!]!
        if val < cost then cost := val; ix := t
      selectors := selectors.push ix
      let mut sub := hist[ix]!
      for pos in [fromPos:lim] do sub := sub.modify syms[pos]! (·+1)
      hist := hist.set! ix sub
    tables := hist.map frequencyLengths
  return (tables,selectors)

private def writeBlock (start : Sink) (raw : Array UInt8) (c : UInt32) : Sink := Id.run do
  let (col,origin) := sortBlock (packRuns raw)
  let (chars,masks) := inventory col
  let syms := mtfSymbols col chars
  let (tables,selectors) := trainTables syms (chars.size+2)
  let words := tables.map codes
  let mut s := putBits start 48 0x314159265359
  s := putBits s 32 c.toNat
  s := putBits s 1 0
  s := putBits s 24 origin
  let used := masks.foldl (fun n v => n*2+(if v == 0 then 0 else 1)) 0
  s := putBits s 16 used
  for m in masks do
    if m != 0 then s := putBits s 16 m
  s := putBits (putBits s 3 tables.size) 15 selectors.size
  let mut mtf := Array.range tables.size
  for table in selectors do
    let idx := mtf.idxOf table
    for _ in [:idx] do s := putBits s 1 1
    s := putBits s 1 0
    mtf := #[table] ++ mtf.extract 0 idx ++ mtf.extract (idx+1) mtf.size
  for ls in tables do s := writeLengths s ls
  for j in [:syms.size] do
    let t := selectors[j/50]!
    let x := syms[j]!
    s := putBits s tables[t]![x]! words[t]![x]!
  return s

/-- Encode with a BZh block-size digit in 1..9 (values outside the interval clamp). -/
def encodeLevel (digit : Nat) (bs : Bytes) : Bytes := Id.run do
  let a := bs.toArray
  let level := min 9 (max 1 digit)
  -- Four input literals can expand to five bytes at the first RLE stage.
  let cap := level*80000
  let mut s := putBits (putBits {} 24 0x425a68) 8 (48+level)
  let mut total := 0
  for k in [:(a.size+cap-1)/cap] do
    let raw := a.extract (k*cap) ((k+1)*cap)
    let check := crc raw
    s := writeBlock s raw check
    total := combine total check
  s := putBits (putBits s 48 0x177245385090) 32 total.toNat
  return (putBits s ((8-s.width)%8) 0).data.toList

/-- Encode a deterministic BZh9 stream, without filesystem or process calls. -/
def encodeData (bs : Bytes) : Bytes := encodeLevel 9 bs

end Seven.Bzip
