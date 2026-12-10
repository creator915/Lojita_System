import Fig.Types
namespace Fig.Archive

private abbrev Result := Except String

-- A bound on the expanded *first member*, not on plain (non-ZIP) files.
private def maxExpanded : Nat := 16 * 1024 * 1024

private def octet (b : ByteArray) (p : Nat) : Nat :=
  (b[p]?.getD 0).toNat

private def le16 (b : ByteArray) (p : Nat) : Nat :=
  octet b p ||| (octet b (p+1) <<< 8)

private def le32 (b : ByteArray) (p : Nat) : Nat :=
  le16 b p ||| (le16 b (p+2) <<< 16)

private def le64 (b : ByteArray) (p : Nat) : Nat :=
  le32 b p ||| (le32 b (p+4) <<< 32)

private def crcTable : Array UInt32 := Id.run do
  let mut t := #[]
  for i in [:256] do
    let mut c := UInt32.ofNat i
    for _ in [:8] do
      c := if c &&& 1 == 0 then c >>> 1 else (c >>> 1) ^^^ 0xedb88320
    t := t.push c
  return t

private def crc32 (b : ByteArray) : Nat := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [:b.size] do
    let j := (c.toNat ^^^ octet b i) &&& 255
    c := (c >>> 8) ^^^ (crcTable[j]?.getD 0)
  return (c ^^^ 0xffffffff).toNat

-- Absolute bit cursor. stop is the exclusive end of the compressed bytes.
private structure Bits where
  bytes : ByteArray
  pos   : Nat
  stop  : Nat

-- At least 16 low-order bits of lookahead, zero-padded off the end.
-- Advancing a cursor always requires that the consumed bits really exist.
private def peek (r : Bits) : Nat :=
  let i := r.pos / 8
  let atByte := fun j => if j < r.stop then octet r.bytes j else 0
  (atByte i ||| (atByte (i+1) <<< 8) ||| (atByte (i+2) <<< 16)) >>> (r.pos % 8)

private def bits (r : Bits) (n : Nat) : Result (Nat × Bits) := do
  if n > 16 || r.pos + n > r.stop * 8 then throw "deflate: truncated bit field"
  return (peek r &&& ((1 <<< n) - 1), { r with pos := r.pos + n })

-- Canonical codes at each length form one consecutive interval. Store the
-- symbols by increasing length, preserving symbol order within each length.
private structure Huff where
  depth   : Nat
  counts  : Array Nat
  symbols : Array Nat

private def huffman (lens : Array Nat) (allowSingle allowEmpty : Bool) : Result Huff := do
  let mut counts := Array.replicate 16 0
  let mut depth := 0
  for n in lens do
    if n > 15 then throw "deflate: code too long"
    if n != 0 then
      counts := counts.setIfInBounds n (counts[n]?.getD 0 + 1)
      depth := max depth n
  if depth == 0 then
    if allowEmpty then return ⟨0, counts, #[]⟩
    throw "deflate: empty Huffman alphabet"
  let mut free := 1
  let mut total := 0
  let mut starts := Array.replicate 16 0
  for n in [1:depth+1] do
    let ct := counts[n]?.getD 0
    if ct > free * 2 then throw "deflate: oversubscribed Huffman alphabet"
    free := free * 2 - ct
    starts := starts.setIfInBounds n total
    total := total + ct
  if free != 0 && !(allowSingle && depth == 1) then
    throw "deflate: incomplete Huffman alphabet"
  let mut syms := Array.replicate total 0
  for i in [:lens.size] do
    let n := lens[i]?.getD 0
    if n != 0 then
      let k := starts[n]?.getD 0
      syms := syms.setIfInBounds k i
      starts := starts.setIfInBounds n (k + 1)
  return ⟨depth, counts, syms⟩

-- Unlike integer fields, Huffman codewords arrive most-significant bit first.
private def symbol (h : Huff) (r : Bits) : Result (Nat × Bits) := do
  let mut look := peek r
  let mut code := 0
  let mut lo := 0
  let mut base := 0
  for n in [1:h.depth+1] do
    code := code * 2 + (look &&& 1)
    let ct := h.counts[n]?.getD 0
    if code < lo + ct then
      if r.pos + n > r.stop * 8 then throw "deflate: truncated codeword"
      let some s := h.symbols[base + (code - lo)]? | throw "deflate: bad code index"
      return (s, { r with pos := r.pos + n })
    lo := (lo + ct) * 2
    base := base + ct
    look := look >>> 1
  throw "deflate: unassigned codeword"

private def fixedTrees : Result (Huff × Huff) := do
  let mut lens := #[]
  for i in [:288] do
    lens := lens.push (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  return (← huffman lens false false, ← huffman (Array.replicate 32 5) false false)

private def clOrder : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

private def dynamicTrees (input : Bits) : Result (Huff × Huff × Bits) := do
  let (nl, r) ← bits input 5
  let (nd, r) ← bits r 5
  let (nc, r) ← bits r 4
  if nl > 29 then throw "deflate: reserved literal alphabet size"
  let litCount := nl + 257
  let wanted := litCount + nd + 1
  let mut r := r
  let mut cl := Array.replicate 19 0
  for i in [:nc+4] do
    let (n, next) ← bits r 3
    r := next
    cl := cl.setIfInBounds (clOrder[i]?.getD 0) n
  let alphabet ← huffman cl false false
  let mut lens : Array Nat := #[]
  -- Each code adds at least one length. Repeats may straddle the two trees.
  for _ in [:wanted] do
    if lens.size == wanted then break
    let (s, next) ← symbol alphabet r
    r := next
    if s < 16 then
      lens := lens.push s
    else
      if s == 16 && lens.isEmpty then throw "deflate: repeat without a previous length"
      let (x, next) ← bits r (if s == 16 then 2 else if s == 17 then 3 else 7)
      r := next
      let count := x + (if s == 18 then 11 else 3)
      if lens.size + count > wanted then throw "deflate: too many code lengths"
      let value := if s == 16 then lens.back?.getD 0 else 0
      for _ in [:count] do lens := lens.push value
  if lens.size != wanted || lens[256]?.getD 0 == 0 then throw "deflate: missing end code"
  let lt ← huffman (lens.extract 0 litCount) true false
  let dt ← huffman (lens.extract litCount wanted) true true
  return (lt, dt, r)

private def matchLength (s : Nat) (r : Bits) : Result (Nat × Bits) := do
  if s < 265 then return (s - 257 + 3, r)
  if s == 285 then return (258, r)
  if s > 285 then throw "deflate: reserved length code"
  let i := s - 265
  let n := i / 4 + 1
  let (x, next) ← bits r n
  return (((4 + i % 4) <<< n) + 3 + x, next)

private def matchDistance (s : Nat) (r : Bits) : Result (Nat × Bits) := do
  if s < 4 then return (s + 1, r)
  if s >= 30 then throw "deflate: reserved distance code"
  let n := s / 2 - 1
  let (x, next) ← bits r n
  return (((2 + s % 2) <<< n) + 1 + x, next)

private def codedBlock (lt dt : Huff) (input : Bits) (history : ByteArray) (limit : Nat) :
    Result (ByteArray × Bits) := do
  let mut r := input
  let mut out := history
  -- Each token except EOB consumes both a bit and output space.
  for _ in [:min (r.stop * 8 - r.pos) (limit - out.size) + 1] do
    let (s, next) ← symbol lt r
    if s == 256 then return (out, next)
    if s < 256 then
      if out.size >= limit then throw "deflate: output limit exceeded"
      out := out.push (UInt8.ofNat s)
      r := next
    else
      let (n, next) ← matchLength s next
      let (d, next) ← symbol dt next
      let (dist, next) ← matchDistance d next
      if dist > out.size then throw "deflate: distance before start of member"
      if out.size + n > limit then throw "deflate: output limit exceeded"
      -- Read relative to the growing end, including newly appended bytes.
      for _ in [:n] do
        let b := out[out.size - dist]?.getD 0
        out := out.push b
      r := next
  throw "deflate: no end-of-block code"

private def storedBlock (r : Bits) (history : ByteArray) (limit : Nat) :
    Result (ByteArray × Bits) := do
  let p := (r.pos + 7) / 8
  if p + 4 > r.stop then throw "deflate: truncated stored block header"
  let n := le16 r.bytes p
  if n + le16 r.bytes (p+2) != 65535 then throw "deflate: bad stored length complement"
  let start := p + 4
  if start + n > r.stop then throw "deflate: truncated stored block"
  if history.size + n > limit then throw "deflate: output limit exceeded"
  let mut out := history
  for j in [start:start+n] do out := out.push (r.bytes[j]?.getD 0)
  return (out, { r with pos := (start + n) * 8 })

-- Return the end of the final block rounded up to a byte (a ZIP descriptor
-- can start there). History is shared across blocks but not across members.
private def inflate (b : ByteArray) (start stop limit : Nat) : Result (ByteArray × Nat) := do
  if start > stop || stop > b.size then throw "deflate: invalid input range"
  let mut r : Bits := ⟨b, start * 8, stop⟩
  let mut out := ByteArray.empty
  for _ in [:(stop - start) * 8 / 3 + 1] do
    let (tag, next) ← bits r 3
    let (v, next) ← match tag / 2 with
      | 0 => storedBlock next out limit
      | 1 => do
        let (lt, dt) ← fixedTrees
        codedBlock lt dt next out limit
      | 2 => do
        let (lt, dt, body) ← dynamicTrees next
        codedBlock lt dt body out limit
      | _ => throw "deflate: reserved block type"
    if tag % 2 == 1 then return (v, (next.pos + 7) / 8)
    out := v
    r := next
  throw "deflate: no final block"


private def wideMark : Nat := 0xffffffff

private structure Sizes where
  packed : Nat
  plain : Nat
  offset : Nat
  disk : Nat

-- Find the ZIP64 extended information field inside a length-delimited TLV area.
private def wideField (b : ByteArray) (start stop : Nat) : Result (Nat × Nat) := do
  let mut p := start
  for _ in [:(stop - start) / 4] do
    if p + 4 > stop then break
    let next := p + 4 + le16 b (p+2)
    if next > stop then throw "zip: extra field exceeds its boundary"
    if le16 b p == 1 then return (p + 4, next)
    p := next
  throw "zip: missing ZIP64 sizes"

-- Only fields with a sentinel in the ordinary header consume a ZIP64 slot.
private def sizes (b : ByteArray) (extra stop packed plain offset disk : Nat) : Result Sizes := do
  if packed != wideMark && plain != wideMark && offset != wideMark && disk != 65535 then
    return ⟨packed, plain, offset, disk⟩
  let (p, e) ← wideField b extra stop
  let slot := fun (v i : Nat) => do
    if v != wideMark then return (v, i)
    if i + 8 > e then throw "zip: short ZIP64 extra field"
    return (le64 b i, i + 8)
  let (u, p) ← slot plain p
  let (c, p) ← slot packed p
  let (o, p) ← slot offset p
  if disk == 65535 then
    if p + 4 > e then throw "zip: short ZIP64 disk field"
    return ⟨c, u, o, le32 b p⟩
  return ⟨c, u, o, disk⟩

private def dirAtEndRecord (b : ByteArray) (p : Nat) : Result (Nat × Nat) := do
  let checked := fun (start len before : Nat) => do
    if len < 46 || start + len > before || le32 b start != 0x02014b50 then
      throw "zip: invalid central directory range"
    return (start, start + len)
  let len := le32 b (p+12)
  let off := le32 b (p+16)
  if le16 b (p+4) == 0 && le16 b (p+6) == 0 && len != wideMark && off != wideMark then
    return ← checked off len p
  if p < 20 then throw "zip: missing ZIP64 locator"
  let loc := p - 20
  if le32 b loc != 0x07064b50 || le32 b (loc+4) != 0 || le32 b (loc+16) != 1 then
    throw "zip: not a single-disk ZIP64 directory"
  let q := le64 b (loc+8)
  if q + 56 > loc || le32 b q != 0x06064b50 then throw "zip: missing ZIP64 end record"
  let n := le64 b (q+4)
  if n < 44 || q + 12 + n > loc || le32 b (q+16) != 0 || le32 b (q+20) != 0 then
    throw "zip: invalid ZIP64 end record"
  checked (le64 b (q+48)) (le64 b (q+40)) q

private def directory (b : ByteArray) : Result (Nat × Nat) := do
  if b.size < 22 then throw "zip: no end record"
  let last := b.size - 22
  for back in [:min 65535 last + 1] do
    let p := last - back
    if le32 b p == 0x06054b50 && p + 22 + le16 b (p+20) == b.size then
      match dirAtEndRecord b p with
      | .ok bounds => return bounds
      | .error _ => pure ()
  throw "zip: no single-disk central directory"

-- A stored member with bit 3 set is not self-delimiting. Use the entry
-- for local offset zero, NOT the first directory entry or a PK signature
-- found by scanning the payload (which can contain arbitrary bytes).
private def firstStoredInfo (b : ByteArray) (flags : Nat) : Result (Sizes × Nat × Nat) := do
  let (start, stop) ← directory b
  let mut p := start
  for _ in [:(stop - start) / 46] do
    if p + 46 > stop || le32 b p != 0x02014b50 then break
    let extra := p + 46 + le16 b (p+28)
    let e := extra + le16 b (p+30)
    let next := e + le16 b (p+32)
    if next > stop then throw "zip: truncated directory entry"
    let off := le32 b (p+42)
    if off == 0 || off == wideMark then
      let s ← sizes b extra e (le32 b (p+20)) (le32 b (p+24)) off (le16 b (p+34))
      if s.offset == 0 && s.disk == 0 then
        if le16 b (p+8) != flags || le16 b (p+10) != 0 then
          throw "zip: inconsistent stored member headers"
        return (s, le32 b (p+16), start)
    p := next
  throw "zip: first local entry missing from directory"

private def sizedPayload (b : ByteArray) (start method : Nat) (s : Sizes) : Result ByteArray := do
  if s.plain > maxExpanded then throw "zip: member exceeds output limit"
  let stop := start + s.packed
  if stop > b.size then throw "zip: truncated member"
  if method == 0 then
    if s.packed != s.plain then throw "zip: inconsistent stored sizes"
    return b.extract start stop
  let (raw, p) ← inflate b start stop s.plain
  if p != stop || raw.size != s.plain then throw "zip: inconsistent deflated sizes"
  return raw

private def hasDescriptor (b : ByteArray) (p stop crc packed plain : Nat) (wide : Bool) : Bool :=
  let matchesAt := fun (q : Nat) =>
    q + 12 <= stop && le32 b q == crc &&
    ((!wide && le32 b (q+4) == packed && le32 b (q+8) == plain) ||
     (q + 20 <= stop && le64 b (q+4) == packed && le64 b (q+12) == plain))
  -- Signature is optional, and it can also be the actual CRC.
  matchesAt p || (le32 b p == 0x08074b50 && matchesAt (p+4))

private def localMember (b : ByteArray) : Result ByteArray := do
  if b.size < 30 then throw "zip: truncated local header"
  let flags := le16 b 6
  let method := le16 b 8
  -- Compression options, data descriptor, and UTF-8 filename are harmless.
  if flags &&& 0x080e != flags then throw "zip: encrypted or unsupported flags"
  if method != 0 && method != 8 then throw "zip: unsupported compression method"
  let extra := 30 + le16 b 26
  let start := extra + le16 b 28
  if start > b.size then throw "zip: truncated filename or extra field"
  let c := le32 b 18
  let u := le32 b 22
  if flags &&& 8 == 0 then
    let s ← sizes b extra start c u 0 0
    let raw ← sizedPayload b start method s
    if crc32 raw != le32 b 14 then throw "zip: first member CRC mismatch"
    return raw
  let (raw, p, crc, stop) ← if method == 0 then do
      let (s, crc, dirStart) ← firstStoredInfo b flags
      if start + s.packed > dirStart then throw "zip: stored member overlaps directory"
      let raw ← sizedPayload b start method s
      if crc32 raw != crc then throw "zip: first member CRC mismatch"
      pure (raw, start + s.packed, crc, dirStart)
    else do
      let (raw, p) ← inflate b start b.size maxExpanded
      pure (raw, p, crc32 raw, b.size)
  if !hasDescriptor b p stop crc (p - start) raw.size (c == wideMark || u == wideMark) then
    throw "zip: missing or incorrect data descriptor"
  return raw

/-- Pass ordinary files through unchanged. For a ZIP, return the first local
member without interpreting its name. Store and Deflate are supported, with a
16 MiB expanded-size limit and CRC/size checks. Only a stored member with a
data descriptor needs the directory to locate the end of its payload. -/
def unpack (data : List UInt8) : Except String (List UInt8) :=
  match data with
  | 80 :: 75 :: 3 :: 4 :: _ => do
    let raw ← localMember (data.foldl ByteArray.push ByteArray.empty)
    return raw.data.toList
  | 80 :: 75 :: 5 :: 6 :: _ => .error "zip: empty archive"
  | 80 :: 75 :: 7 :: 8 :: _ => .error "zip: split archive not supported"
  | _ => .ok data

end Fig.Archive
