import Std
namespace Env.Zlib

private def adler (xs : ByteArray) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for x in xs do
    a := (a + x.toNat) % 65521
    b := (b + a) % 65521
  return b * 65536 + a

private def byte (xs : ByteArray) (i : Nat) : Nat :=
  if h : i < xs.size then xs[i].toNat else 0

private def lenBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]

private def lenBits (i : Nat) : Nat :=
  if i == 28 then 0 else i / 4 - 1

private def distBits (i : Nat) : Nat := i / 2 - 1

private def distBase (i : Nat) : Nat :=
  if i < 4 then i + 1 else 1 + ((2 + i % 2) <<< distBits i)

private def fixedLL : Array Nat :=
  (Array.range 288).map fun x => if x < 144 then 8 else if x < 256 then 9 else if x < 280 then 7 else 8

private def fixedD : Array Nat := Array.replicate 32 5

private def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def counts (lens : Array Nat) : Array Nat := Id.run do
  let mut c := Array.replicate 16 0
  for n in lens do
    if n != 0 then c := c.modify n (· + 1)
  return c

-- Canonical codes in increasing length, then increasing symbol number.
private structure Tree where
  cnt : Array Nat
  symbols : Array Nat
  depth : Nat

private def tree (lens : Array Nat) : Except String Tree := do
  let c := counts lens
  let mut depth := 0
  let mut space := 1
  let mut syms := #[]
  for n in [1:16] do
    if c[n]! > 2 * space then throw "oversubscribed code"
    space := 2 * space - c[n]!
    if c[n]! != 0 then
      depth := n
      for i in [:lens.size] do
        if lens[i]! == n then syms := syms.push i
  if space != 0 && depth > 1 then throw "incomplete code"
  return ⟨c, syms, depth⟩

-- Positions are absolute bit offsets. Integer fields are least-significant bit first.
private def bits (xs : ByteArray) (p n : Nat) : Nat :=
  let i := p / 8
  let word := byte xs i + 256 * byte xs (i+1) + 65536 * byte xs (i+2)
  (word >>> (p % 8)) % (1 <<< n)

private def decode (xs : ByteArray) (start : Nat) (t : Tree) :
    Except String (Nat × Nat) := do
  let mut v := 0
  let mut base := 0
  let mut p := start
  for n in [1:t.depth+1] do
    if p >= 8 * xs.size then throw "short Huffman code"
    v := v * 2 + ((byte xs (p / 8) >>> (p % 8)) % 2)
    p := p + 1
    let k := t.cnt[n]!
    if v < k then return (t.symbols[base + v]!, p)
    base := base + k
    v := v - k
  throw "invalid Huffman code"

private def dynamicTrees (xs : ByteArray) (start : Nat) :
    Except String (Tree × Tree × Nat) := do
  let nl := bits xs start 5 + 257
  let nd := bits xs (start+5) 5 + 1
  let nc := bits xs (start+10) 4 + 4
  if nl > 286 || nd > 30 then throw "invalid Huffman table sizes"
  let mut cl := Array.replicate 19 0
  let mut p := start + 14
  for j in [:nc] do
    cl := cl.set! codeOrder[j]! (bits xs p 3)
    p := p + 3
  let ct ← tree cl
  let mut lengths : Array Nat := #[]
  for _ in [:nl+nd] do
    if lengths.size == nl + nd then break
    let (x, next) ← decode xs p ct
    p := next
    if x < 16 then
      lengths := lengths.push x
    else
      if x == 16 && lengths.isEmpty then throw "missing previous length"
      let value := if x == 16 then lengths.back! else 0
      let n := if x == 16 then 2 else if x == 17 then 3 else 7
      let run := bits xs p n + (if x == 18 then 11 else 3)
      p := p + n
      if lengths.size + run > nl + nd then throw "excess code lengths"
      for _ in [:run] do lengths := lengths.push value
  if lengths[256]! == 0 then throw "missing end code"
  return (← tree (lengths.extract 0 nl), ← tree (lengths.extract nl (nl+nd)), p)

private def inflateCodes (xs : ByteArray) (start : Nat) (out : ByteArray)
    (ll dd : Tree) : Except String (ByteArray × Nat) := do
  let mut buf := out
  let mut p := start
  -- Every symbol consumes at least one bit.
  for _ in [:xs.size * 8 - start + 1] do
    let (x, next) ← decode xs p ll
    p := next
    if x < 256 then
      buf := buf.push x.toUInt8
    else if x == 256 then
      return (buf, p)
    else
      if x > 285 then throw "invalid length symbol"
      let n := lenBits (x-257)
      let len := lenBase[x-257]! + bits xs p n
      let (y, q) ← decode xs (p+n) dd
      if y >= 30 then throw "invalid distance symbol"
      let d := distBase y + bits xs q (distBits y)
      p := q + distBits y
      if d > buf.size || p > 8 * xs.size then throw "invalid back-reference"
      for _ in [:len] do
        let b := buf[buf.size - d]!
        buf := buf.push b
  throw "missing end of block"

private def inflateBlock (xs : ByteArray) (p : Nat) (out : ByteArray) :
    Except String (ByteArray × Nat) := do
  match bits xs (p+1) 2 with
  | 0 =>
    let i := (p+10) / 8
    let n := bits xs (8*i) 16
    if i + 4 + n > xs.size || n + bits xs (8*i + 16) 16 != 65535 then
      throw "invalid stored block"
    return (out ++ xs.extract (i+4) (i+4+n), (i+4+n)*8)
  | 1 => inflateCodes xs (p+3) out (← tree fixedLL) (← tree fixedD)
  | 2 =>
    let (ll, dd, q) ← dynamicTrees xs (p+3)
    inflateCodes xs q out ll dd
  | _ => throw "invalid block type"

-- Decode the first zlib stream (no preset dictionary), verifying its Adler-32.
def decompress (input : ByteArray) : Except String ByteArray := do
  let cm := byte input 0
  let flg := byte input 1
  if cm % 16 != 8 || cm > 120 || (cm * 256 + flg) % 31 != 0 then
    throw "invalid zlib header"
  if flg &&& 32 != 0 then throw "preset dictionary not supported"
  let mut buf := ByteArray.empty
  let mut p := 16
  for _ in [:input.size] do
    let last := bits input p 1
    let (b, q) ← inflateBlock input p buf
    buf := b
    p := q
    if last == 1 then
      let i := (p+7) / 8
      if i + 4 > input.size then throw "short zlib checksum"
      let mut sum := 0
      for j in [i:i+4] do sum := sum * 256 + byte input j
      if sum != adler buf then throw "bad zlib checksum"
      return buf
  throw "short zlib stream"

-- Go's default deflater hashes four bytes, with a chain of previous
-- positions for each hash. Precomputing links also indexes skipped matches.
private def links (xs : ByteArray) : Array Nat := Id.run do
  let mut head : Std.HashMap Nat Nat := {}
  let mut prev := #[]
  for p in [:xs.size-3] do
    let w := (byte xs p <<< 24) + (byte xs (p+1) <<< 16) +
             (byte xs (p+2) <<< 8) + byte xs (p+3)
    let h := ((w * 0x1e35a7bd) >>> 15) &&& 131071
    prev := prev.push (head.getD h 0)
    head := head.insert h (p+1)
  return prev

-- A link is stored as position + 1; 0 means end of chain.
private def findMatch (xs : ByteArray) (prev : Array Nat) (p old : Nat) :
    Nat × Nat := Id.run do
  let limit := min 258 (xs.size - p)
  if old >= 16 || limit <= old then return (3,0)
  let mut k := prev[p]!
  let mut best := old
  let mut dist := 0
  let mut last := byte xs (p+old)
  for _ in [:(if old >= 8 then 32 else 128)] do
    if k == 0 || k + 32768 <= p then break
    let j := k - 1
    if byte xs (j+best) == last then
      let mut n := 0
      for i in [:limit] do
        if byte xs (j+i) != byte xs (p+i) then break
        n := n + 1
      if n > best && (n > 4 || p - j <= 4096) then
        best := n
        dist := p - j
        if n >= min 128 limit then break
        last := byte xs (p+n)
    k := prev[j]!
  return (best, dist)

private structure Token where
  x : Nat
  y : Nat := 0
  lenExtra : Nat := 0
  distExtra : Nat := 0

private def refToken (n d : Nat) : Token := Id.run do
  let mut i := 0
  for k in [1:29] do
    if lenBase[k]! > n then break
    i := k
  let mut j := 0
  for k in [1:30] do
    if distBase k > d then break
    j := k
  return ⟨257 + i, j, n - lenBase[i]!, d - distBase j⟩

-- Delay emission by one byte for a better match starting at p+1.
private def parseBlock (xs : ByteArray) (prev : Array Nat) (start : Nat) :
    Array Token × Nat := Id.run do
  let mut tokens : Array Token := #[]
  let mut p := start
  let mut len := 3
  let mut dist := 0
  for _ in [:min 16384 (xs.size-start)] do
    if p >= xs.size then break
    if len < 4 then
      let (n,d) := findMatch xs prev p 3
      len := n
      dist := d
    if len >= 4 then
      let (n,d) := findMatch xs prev (p+1) len
      if n <= len then
        tokens := tokens.push (refToken len dist)
        p := p + len
        len := 3
        continue
      len := n
      dist := d
    tokens := tokens.push { x := byte xs p }
    p := p + 1
  return (tokens.push { x := 256 }, p)

private structure Sink where
  data : ByteArray
  bits : Nat := 0
  used : Nat := 0

-- Writes up to 16 bits. At most seven bits remain buffered.
private def Sink.put (s : Sink) (x n : Nat) : Sink :=
  let v := s.bits + (x <<< s.used)
  let k := s.used + n
  if k < 8 then ⟨s.data,v,k⟩
  else if k < 16 then ⟨s.data.push v.toUInt8,v >>> 8,k-8⟩
  else ⟨(s.data.push v.toUInt8).push (v >>> 8).toUInt8,v >>> 16,k-16⟩

private def Sink.flush (s : Sink) : ByteArray :=
  if s.used == 0 then s.data else s.data.push s.bits.toUInt8

private def reverseBits (x n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:n] do r := 2 * r + ((x >>> i) % 2)
  return r

private abbrev Codes := Array (Nat × Nat)

private def codes (lens : Array Nat) : Codes := Id.run do
  let cnt := counts lens
  let mut first := #[0]
  for n in [:15] do
    first := first.push (2 * (first.back! + cnt[n]!))
  let mut cs := #[]
  for n in lens do
    cs := cs.push (reverseBits first[n]! n, n)
    if n > 0 then first := first.modify n (· + 1)
  return cs

private def Sink.emit (s : Sink) (cs : Codes) (x : Nat) : Sink :=
  let (val,n) := cs[x]!
  s.put val n

private def writeTokens (s : Sink) (tokens : Array Token) (ll dd : Codes) : Sink := Id.run do
  let mut w := s
  for t in tokens do
    w := w.emit ll t.x
    if t.x > 256 then
      w := w.put t.lenExtra (lenBits (t.x-257))
      w := w.emit dd t.y
      w := w.put t.distExtra (distBits t.y)
  return w

private def fixedCodes := codes fixedLL
private def fixedDCodes := codes fixedD

-- Length-limited Huffman construction by package merge. Each row records
-- the number of leaves in each prefix of the merged stream; the remaining
-- items are pairs from the preceding row. Go takes pairs first on ties.
private def huffman (freq : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let mut leaves : Array (Nat × Nat) := #[]
  let mut size := 0
  for i in [:freq.size] do
    if freq[i]! != 0 then
      leaves := leaves.push (freq[i]!, i)
      size := i + 1
  let n := leaves.size
  let mut lens : Array Nat := Array.replicate size 0
  if n <= 2 then
    for e in leaves do lens := lens.set! e.2 1
    return lens
  leaves := leaves.qsort fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut prior : Array Nat := #[]
  let mut rows : Array (Array Nat) := #[]
  for _ in [:min limit (n-1)] do
    let mut row := #[0]
    let mut weights : Array Nat := #[]
    let mut i := 0
    let mut j := 0
    for _ in [:n + prior.size / 2] do
      if j + 1 < prior.size &&
          (i == n || prior[j]! + prior[j+1]! <= leaves[i]!.1) then
        weights := weights.push (prior[j]! + prior[j+1]!)
        j := j + 2
      else
        weights := weights.push leaves[i]!.1
        i := i + 1
      row := row.push i
    prior := weights
    rows := rows.push row
  let mut take := 2*n - 2
  let mut hi := n
  let mut width := 0
  for row in rows.reverse do
    -- The k lightest leaves gain another bit. Each selected pair
    -- requires two items from the next row down.
    let k := row[take]!
    for i in [k:hi] do lens := lens.set! leaves[i]!.2 width
    hi := k
    take := 2 * (take - k)
    width := width + 1
  for i in [:hi] do lens := lens.set! leaves[i]!.2 width
  return lens

private structure Run where
  sym : Nat
  val : Nat := 0
  width : Nat := 0

-- Encode the concatenated literal/length and distance widths.
private def runs (lens : Array Nat) : Array Run := Id.run do
  let mut r : Array Run := #[]
  let mut j := 0
  for i in [:lens.size] do
    if i < j then continue
    let x := lens[i]!
    j := i+1
    for k in [j:lens.size] do
      if lens[k]! != x then break
      j := j+1
    let mut n := j-i
    if x == 0 then
      for _ in [:(n+137)/138] do
        if n < 11 then break
        let m := min n 138
        r := r.push ⟨18,m-11,7⟩
        n := n-m
      if n >= 3 then
        r := r.push ⟨17,n-3,3⟩
        n := 0
    else
      r := r.push { sym := x }
      n := n-1
      for _ in [:(n+5)/6] do
        if n < 3 then break
        let m := min n 6
        r := r.push ⟨16,m-3,2⟩
        n := n-m
    for _ in [:n] do r := r.push { sym := x }
  return r

private def cost (freq lens : Array Nat) : Nat := Id.run do
  let mut total := 0
  for f in freq, n in lens do total := total + f*n
  return total

private def writeDynamic (s : Sink) (ts : Array Token) (ll dd cl : Array Nat)
    (nc : Nat) (r : Array Run) : Sink := Id.run do
  let mut w := s.put 4 3
  w := w.put (ll.size-257) 5
  w := w.put (dd.size-1) 5
  w := w.put (nc-4) 4
  for i in [:nc] do w := w.put cl[codeOrder[i]!]! 3
  let cc := codes cl
  for item in r do
    w := (w.emit cc item.sym).put item.val item.width
  return writeTokens w ts (codes ll) (codes dd)

private def writeStored (s : Sink) (xs : ByteArray) (start stop : Nat) : Sink :=
  let n := stop-start
  let w : Sink := { data := (s.put 0 3).flush }
  let data := ((w.put n 16).put (65535-n) 16).data
  { data := data ++ xs.extract start stop }

private def writeBlock (s : Sink) (xs : ByteArray) (start stop : Nat)
    (tokens : Array Token) : Sink := Id.run do
  let mut lf := Array.replicate 286 0
  let mut df := Array.replicate 30 0
  let mut matched := false
  let mut extra := 0
  for t in tokens do
    lf := lf.modify t.x (· + 1)
    if t.x > 256 then
      matched := true
      df := df.modify t.y (· + 1)
      extra := extra + lenBits (t.x-257) + distBits t.y
  if !matched then df := df.set! 0 1
  let fixed := 3 + cost lf fixedLL + cost df fixedD + extra
  let ll := huffman lf 15
  let dd := huffman df 15
  let r := runs (ll ++ dd)
  let mut cf := Array.replicate 19 0
  let mut overhead := 17
  for item in r do
    cf := cf.modify item.sym (· + 1)
    overhead := overhead + item.width
  let cl := huffman cf 7
  let cl := cl ++ Array.replicate (19-cl.size) 0
  let mut nc := 4
  for i in [4:19] do
    if cl[codeOrder[i]!]! != 0 then nc := i+1
  let dyn := overhead + 3*nc + cost cf cl + cost lf ll + cost df dd + extra
  if stop-start <= 65535 && (stop-start+5)*8 < min dyn fixed then
    return writeStored s xs start stop
  if dyn < fixed then return writeDynamic s tokens ll dd cl nc r
  return writeTokens (s.put 2 3) tokens fixedCodes fixedDCodes

-- Single-write, default-level zlib stream for direnv dumps and watches.
def compress (input : ByteArray) : ByteArray := Id.run do
  let prev := links input
  let mut s : Sink := { data := ⟨#[120,156]⟩ }
  let mut start := 0
  for _ in [:(input.size + 16383) / 16384] do
    if start >= input.size then break
    let (ts, stop) := parseBlock input prev start
    s := writeBlock s input start stop ts
    start := stop
  -- Close with a separate final empty stored block, then big-endian Adler-32.
  let tail := ((s.put 1 3).flush ++ (⟨#[0,0,255,255]⟩ : ByteArray))
  let sum := adler input
  return tail ++ ⟨#[(sum >>> 24).toUInt8, (sum >>> 16).toUInt8,
                   (sum >>> 8).toUInt8, sum.toUInt8]⟩

end Env.Zlib
