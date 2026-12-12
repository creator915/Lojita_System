import LojitaCtx.Posix.Types
namespace Eye.Compress

private abbrev Result := Except String

-- Lookahead may zero-pad, but each parser checks the bits/bytes it consumes.
private def octet (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else 0

private def little (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do
    v := v ||| (octet b (i+j) <<< (8*j))
  return v

private def checkSize (b : ByteArray) (n : Nat) : Result ByteArray :=
  if b.size == n then .ok b else .error "page size mismatch"

private def literals (b : ByteArray) (i len limit : Nat) (out : ByteArray) :
    Result ByteArray := do
  if i + len > b.size || out.size + len > limit then
    throw "invalid literal length"
  return b.copySlice i out out.size len false

-- Read from the growing destination: the source and target can overlap.
private def backref (dist len floor limit : Nat) (out : ByteArray) : Result ByteArray := do
  if dist == 0 || floor + dist > out.size || out.size + len > limit then
    throw "invalid match"
  let mut dst := out
  for _ in [:len] do
    let k := dst.size - dist
    if h : k < dst.size then
      let x := dst[k]
      dst := dst.push x
    else
      throw "invalid match offset"
  return dst

private def snappy (b : ByteArray) (expected : Nat) : Result ByteArray := do
  let mut i := 0
  let mut n := 0
  for k in [:5] do
    let a := octet b i
    if i >= b.size || (k == 4 && a >= 16) then throw "invalid snappy size"
    n := n ||| ((a % 128) <<< (7*k))
    i := i + 1
    if a < 128 then break
  if n != expected then throw "snappy size mismatch"
  let mut out := ByteArray.empty
  for _ in [:b.size] do
    if i == b.size then break
    let tag := octet b i
    i := i + 1
    let code := tag / 4
    if tag % 4 == 0 then
      let extra := code - 59
      let len := if extra == 0 then code + 1 else little b i extra + 1
      i := i + extra
      out ← literals b i len n out
      i := i + len
    else
      let count := if tag % 4 == 1 then 1 else if tag % 4 == 2 then 2 else 4
      if i + count > b.size then throw "truncated snappy offset"
      let off := little b i count
      i := i + count
      if count == 1 then
        out ← backref (off + code / 8 * 256) (4 + code % 8) 0 n out
      else
        out ← backref off (1 + code) 0 n out
  checkSize out n

private def lzLength (b : ByteArray) (i stop nibble : Nat) : Result (Nat × Nat) := do
  if nibble < 15 then return (nibble, i)
  let mut n := nibble
  for j in [i:stop] do
    let a := octet b j
    n := n + a
    if a != 255 then return (n, j+1)
  throw "truncated lz4 length"

private def lzBlock (b : ByteArray) (start stop limit : Nat) (out : ByteArray) :
    Result ByteArray := do
  let floor := out.size
  let mut dst := out
  let mut i := start
  for _ in [start:stop] do
    if i >= stop then break
    let token := octet b i
    let (raw, p) ← lzLength b (i+1) stop (token / 16)
    i := p + raw
    if i > stop then throw "truncated lz4 literal"
    dst ← literals b p raw limit dst
    if i == stop then return dst
    if i + 2 > stop then throw "truncated lz4 offset"
    let dist := little b i 2
    let (len, q) ← lzLength b (i+2) stop (token % 16)
    dst ← backref dist (len+4) floor limit dst
    i := q
  throw "missing final lz4 sequence"

private def lzRaw (b : ByteArray) (expected : Nat) : Result ByteArray := do
  checkSize (← lzBlock b 0 b.size expected .empty) expected

private def big32 (b : ByteArray) (p : Nat) : Nat :=
  octet b p * 16777216 + octet b (p+1) * 65536 + octet b (p+2) * 256 + octet b (p+3)

-- Deprecated Parquet LZ4: a Hadoop block can have several independent chunks.
private def hadoop (b : ByteArray) (expected : Nat) : Result ByteArray := do
  let mut i := 0
  let mut limit := 0
  let mut dst := ByteArray.empty
  for _ in [:b.size] do
    if i == b.size then break
    if i + 4 > b.size then throw "truncated hadoop lz4 header"
    let n := big32 b i
    i := i + 4
    if dst.size == limit then
      limit := limit + n
      if limit > expected then throw "hadoop lz4 size mismatch"
    else
      if n == 0 || i + n > b.size then throw "invalid hadoop lz4 chunk"
      dst ← lzBlock b i (i+n) limit dst
      i := i + n
  checkSize dst expected

-- RFC 1951. All bit positions are absolute, with low bits read first.
private def bits (b : ByteArray) (p n : Nat) : Nat :=
  let i := p / 8
  let w := octet b i + octet b (i+1) * 256 + octet b (i+2) * 65536
  (w >>> (p%8)) &&& ((1 <<< n) - 1)

private structure Huff where
  width : Nat
  table : Array Nat

private def reverseCode (code len : Nat) : Nat := Id.run do
  let mut rev := 0
  for k in [:len] do
    rev := rev * 2 + (code >>> k) % 2
  return rev

-- Canonical codes are transmitted MSB first. Replicate a short code over
-- every suffix of the lookahead word; a zero entry denotes a missing code.
private def makeHuff (lens : Array Nat) (strict : Bool := false) : Result Huff := do
  let mut width := 0
  let mut counts := Array.replicate 16 0
  for n in lens do
    if n > 15 then throw "invalid deflate code length"
    if n != 0 then
      width := max width n
      counts := counts.setIfInBounds n (counts.getD n 0 + 1)
  let mut next := Array.replicate 16 0
  let mut code := 0
  for n in [1:width+1] do
    code := code * 2
    next := next.setIfInBounds n code
    code := code + counts.getD n 0
    if code > 1 <<< n then throw "oversubscribed deflate tree"
  let size := 1 <<< width
  if (strict || width > 1) && code != size then throw "incomplete deflate tree"
  let mut table := Array.replicate size 0
  for sym in [:lens.size] do
    let n := lens.getD sym 0
    if n != 0 then
      let c := next.getD n 0
      next := next.setIfInBounds n (c+1)
      let mut i := reverseCode c n
      let step := 1 <<< n
      for _ in [:(size / step)] do
        table := table.setIfInBounds i (sym * 16 + n)
        i := i + step
  return ⟨width, table⟩

private def symbol (b : ByteArray) (p : Nat) (tree : Huff) : Result (Nat × Nat) := do
  let e := tree.table.getD (bits b p tree.width) 0
  let q := p + e % 16
  if e == 0 || q > b.size * 8 then throw "invalid deflate symbol"
  return (e / 16, q)

private def fixedTrees : Result (Huff × Huff) := do
  let mut lens := #[]
  for n in [:288] do
    lens := lens.push (if n < 144 then 8 else if n < 256 then 9 else if n < 280 then 7 else 8)
  return (← makeHuff lens, ← makeHuff (Array.replicate 32 5))

private def dynamicTrees (b : ByteArray) (start : Nat) : Result (Huff × Huff × Nat) := do
  let nl := 257 + bits b start 5
  let nd := 1 + bits b (start+5) 5
  let nc := 4 + bits b (start+10) 4
  let order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
  let mut p := start + 14
  if nl > 286 || p + 3*nc > b.size * 8 then throw "bad deflate trees"
  let mut cl := Array.replicate 19 0
  for i in [:nc] do
    cl := cl.setIfInBounds (order.getD i 0) (bits b p 3)
    p := p + 3
  let tree ← makeHuff cl true
  let mut lens := #[]
  for _ in [:(nl+nd)] do
    if lens.size == nl+nd then break
    let (s, q) ← symbol b p tree
    p := q
    if s < 16 then
      lens := lens.push s
    else
      if s == 16 && lens.isEmpty then throw "deflate repeat without length"
      let val := if s == 16 then lens.getD (lens.size-1) 0 else 0
      let n := if s == 16 then 2 else if s == 17 then 3 else 7
      let count := (if s == 18 then 11 else 3) + bits b p n
      p := p + n
      if lens.size + count > nl+nd || p > b.size * 8 then throw "bad deflate repeat"
      for _ in [:count] do
        lens := lens.push val
  if lens.getD 256 0 == 0 then throw "deflate missing end code"
  return (← makeHuff (lens.extract 0 nl), ← makeHuff (lens.extract nl (nl+nd)), p)

private def lengthBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]

private def codedBlock (b : ByteArray) (start floor limit : Nat) (lit dist : Huff)
    (out : ByteArray) : Result (ByteArray × Nat) := do
  let mut p := start
  let mut dst := out
  -- Each iteration consumes at least one bit.
  for _ in [start:b.size*8] do
    let (s, q) ← symbol b p lit
    p := q
    if s < 256 then
      if dst.size >= limit then throw "excess deflate output"
      dst := dst.push (UInt8.ofNat s)
    else if s == 256 then
      return (dst, p)
    else
      if s > 285 then throw "reserved deflate length"
      let k := s - 257
      let n := if s == 285 then 0 else (k / 4) - 1
      let len := lengthBase.getD k 0 + bits b p n
      let (d, r) ← symbol b (p+n) dist
      if d > 29 then throw "reserved deflate distance"
      let m := (d / 2) - 1
      let base := if d < 4 then d + 1 else ((2 + d%2) <<< m) + 1
      let offset := base + bits b r m
      p := r + m
      if p > b.size*8 then throw "truncated deflate match"
      dst ← backref offset len floor limit dst
  throw "unterminated deflate block"

private def inflate (b : ByteArray) (start limit : Nat) (out : ByteArray) :
    Result (ByteArray × Nat) := do
  let mut p := start*8
  let floor := out.size
  let mut dst := out
  for _ in [p:b.size*8] do
    if p+3 > b.size*8 then throw "truncated deflate header"
    let last := bits b p 1
    let kind := bits b (p+1) 2
    p := p + 3
    if kind == 0 then
      let i := (p+7)/8
      let len := little b i 2
      if len + little b (i+2) 2 != 65535 then throw "bad stored block length"
      dst ← literals b (i+4) len limit dst
      p := (i+4+len)*8
    else
      if kind == 3 then throw "reserved deflate block type"
      let (lit, dist, q) ← if kind == 1 then do
          let (l, d) ← fixedTrees
          pure (l, d, p)
        else dynamicTrees b p
      let (next, r) ← codedBlock b q floor limit lit dist dst
      dst := next
      p := r
    if last != 0 then return (dst, (p+7)/8)
  throw "missing deflate block"

private def crcTable : Array UInt32 := Id.run do
  let mut table := #[]
  for i in [:256] do
    let mut x := UInt32.ofNat i
    for _ in [:8] do
      x := (x >>> 1) ^^^ (if x &&& 1 == 1 then 0xedb88320 else 0)
    table := table.push x
  return table

private def crc32 (b : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut x : UInt32 := 0xffffffff
  for i in [start:stop] do
    let j := (x.toNat % 256) ^^^ octet b i
    x := (x >>> 8) ^^^ crcTable.getD j 0
  return (x ^^^ 0xffffffff).toNat

private def skipString (b : ByteArray) (start : Nat) : Result Nat := do
  for i in [start:b.size] do
    if octet b i == 0 then return i+1
  throw "unterminated gzip string"

private def gzipHeader (b : ByteArray) (start : Nat) : Result Nat := do
  if start+10 > b.size || little b start 3 != 0x088b1f then throw "invalid gzip header"
  let flags := octet b (start+3)
  if flags >= 32 then throw "reserved gzip flags"
  let mut i := start + 10
  if flags &&& 4 != 0 then
    i := i + 2 + little b i 2
    if i > b.size then throw "truncated gzip extra data"
  if flags &&& 8 != 0 then i ← skipString b i
  if flags &&& 16 != 0 then i ← skipString b i
  if flags &&& 2 != 0 then
    if i + 2 > b.size || crc32 b start i % 65536 != little b i 2 then
      throw "gzip header checksum mismatch"
    i := i + 2
  return i

private def gzip (b : ByteArray) (expected : Nat) : Result ByteArray := do
  if b.size == 0 then throw "empty gzip input"
  let mut dst := ByteArray.empty
  let mut i := 0
  for _ in [:b.size] do
    if i == b.size then break
    let start ← gzipHeader b i
    let floor := dst.size
    let (out, q) ← inflate b start expected dst
    if q+8 > b.size then throw "truncated gzip trailer"
    if (out.size - floor) % 4294967296 != little b (q+4) 4 then
      throw "gzip member size mismatch"
    if crc32 out floor out.size != little b q 4 then throw "gzip checksum mismatch"
    dst := out
    i := q+8
  checkSize dst expected

-- The caller supplies only the compressed portion (no V2 levels) and
-- its exact uncompressed length. Codec 5 also occurs as unframed LZ4.
def decompress (codec : Nat) (bs : ByteArray) (expected : Nat) : Except String ByteArray :=
  match codec with
  | 0 => checkSize bs expected
  | 1 => snappy bs expected
  | 2 => gzip bs expected
  | 5 =>
    match hadoop bs expected with
    | .ok out => .ok out
    | .error _ => lzRaw bs expected
  | 7 => lzRaw bs expected
  | _ => .error "unsupported compression codec"

end Eye.Compress
