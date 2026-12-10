import LojitaCtx.Posix.Types
namespace Hck.Bgzf

open LojitaCtx.Posix

/-- A BGZF member needs an 18-byte header and an 8-byte trailer. One final
    stored DEFLATE block needs 5 more bytes, even on incompressible input. -/
def maxBlockInput : Nat := 65536 - 18 - 8 - 5

private def crcEntry (b : Nat) : UInt32 := Id.run do
  let mut x := b.toUInt32
  for _ in [:8] do
    x := (x >>> 1) ^^^ (if x &&& 1 == 1 then 0xedb88320 else 0)
  return x

private def crcTable : Array UInt32 := (List.range 256).toArray.map crcEntry

private def crcPacked (src : ByteArray) : UInt32 := Id.run do
  let mut x : UInt32 := 0xffffffff
  for b in src do
    let i := ((x ^^^ b.toUInt32) &&& 255).toNat
    x := (x >>> 8) ^^^ (crcTable[i]?.getD 0)
  return x ^^^ 0xffffffff

def crc32 (bs : Bytes) : UInt32 := crcPacked bs.toByteArray

private def le16 (x : Nat) : Bytes := [x.toUInt8, (x >>> 8).toUInt8]
private def le32 (x : Nat) : Bytes := le16 x ++ le16 (x >>> 16)

private def stored (src : ByteArray) : ByteArray :=
  ([1] ++ le16 src.size ++ le16 (65535 - src.size) : Bytes).toByteArray ++ src

private def member (src payload : ByteArray) : Bytes :=
  let bsize := 18 + payload.size + 8 - 1
  let header : Bytes := [31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0] ++ le16 bsize
  header ++ payload.data.toList ++ le32 (crcPacked src).toNat ++ le32 src.size

/-- The standard 28-byte end-of-stream member (empty final fixed-code block). -/
def eofMarker : Bytes :=
  [31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0,27,0,3,0,0,0,0,0,0,0,0,0]

-- count low bits remain in hold; complete octets go out in arrival order.
private structure BitOut where
  out : ByteArray := ByteArray.empty
  hold : Nat := 0
  count : Nat := 0

private def putBits (s : BitOut) (n value : Nat) : BitOut := Id.run do
  let used := s.count + n
  let mut word := s.hold ||| (value <<< s.count)
  let mut out := s.out
  for _ in [:used / 8] do
    out := out.push word.toUInt8
    word := word >>> 8
  return ⟨out, word, used % 8⟩

private def finishBits (s : BitOut) : ByteArray :=
  if s.count == 0 then s.out else s.out.push s.hold.toUInt8

private def reverseBits : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, x, acc => reverseBits n (x >>> 1) ((acc <<< 1) ||| (x &&& 1))

-- DEFLATE packs integers LSB first but Huffman codewords MSB first.
private def fixedCode (sym : Nat) : Nat × Nat :=
  let (n, code) := if sym < 144 then (8, 0x30 + sym)
    else if sym < 256 then (9, 0x190 + (sym - 144))
    else if sym < 280 then (7, sym - 256)
    else (8, 0xc0 + (sym - 280))
  (n, reverseBits n code 0)

private def fixedTable : Array (Nat × Nat) := (List.range 288).toArray.map fixedCode

private def symbol (s : BitOut) (sym : Nat) : BitOut :=
  let (n, word) := fixedTable[sym]?.getD (0,0)
  putBits s n word

private def low (x n : Nat) : Nat := x &&& ((1 <<< n) - 1)

private def putLength (s : BitOut) (len : Nat) : BitOut :=
  if len ≤ 10 then symbol s (257 + (len - 3))
  else if len == 258 then symbol s 285
  else
    let x := len - 3
    let e := x.log2 - 2
    let code := 265 + 4 * (e - 1) + ((x >>> e) - 4)
    putBits (symbol s code) e (low x e)

private def putDistance (s : BitOut) (dist : Nat) : BitOut :=
  let x := dist - 1
  if dist ≤ 4 then putBits s 5 (reverseBits 5 x 0)
  else
    let e := x.log2 - 1
    let code := 4 + 2 * (e - 1) + ((x >>> e) - 2)
    putBits (putBits s 5 (reverseBits 5 code 0)) e (low x e)

private def octet (src : ByteArray) (i : Nat) : Nat := (src[i]?.getD 0).toNat

private def key3 (src : ByteArray) (i mask : Nat) : Nat :=
  (((octet src i * 251 + octet src (i+1)) * 251) + octet src (i+2)) &&& mask

private def common (src : ByteArray) (a b limit : Nat) : Nat := Id.run do
  for k in [:limit] do
    if src[a+k]? != src[b+k]? then return k
  return limit

-- prev and head use position+1; zero is the end of a chain. Hash collisions
-- are harmless: matches are verified against source bytes, including overlaps.
private def longest (src : ByteArray) (prev : Array Nat) (pos head budget : Nat) :
    Nat × Nat := Id.run do
  let limit := min 258 (src.size - pos)
  let mut p := head
  let mut best := 2
  let mut dist := 0
  for _ in [:budget] do
    if p == 0 then break
    let j := p - 1
    if pos - j > 32768 then break
    if src[pos+best]? == src[j+best]? then
      let n := common src pos j limit
      if n > best then
        best := n
        dist := pos - j
        if n == limit then break
    p := prev[j]?.getD 0
  return (best, dist)

private def searchDepth (level : Nat) : Nat :=
  if level ≤ 1 then 2 else if level ≤ 3 then 4 else if level ≤ 5 then 8
  else if level ≤ 7 then 16 else if level ≤ 9 then 32 else if level ≤ 11 then 64 else 96

private def fixed (level : Nat) (src : ByteArray) : ByteArray := Id.run do
  let mut s := putBits { out := ByteArray.emptyWithCapacity (src.size + 4) } 3 3
  if src.size ≤ 3 then
    for b in src do s := symbol s b.toNat
  else
    let slots : Nat := if src.size < 128 then 256 else if src.size < 2048 then 2048 else 16384
    let depth := searchDepth level
    let mut heads := Array.replicate slots (0 : Nat)
    let mut prev : Array Nat := Array.emptyWithCapacity src.size
    let mut next := 0
    for i in [:src.size] do
      let has3 := i + 2 < src.size
      let key := if has3 then key3 src i (slots - 1) else 0
      let head := if has3 then heads[key]?.getD 0 else 0
      if i == next then
        let (len, dist) := if head == 0 then (0, 0) else longest src prev i head depth
        if len ≥ 3 then
          s := putDistance (putLength s len) dist
          next := i + len
        else
          s := symbol s (octet src i)
          next := i + 1
      if has3 then heads := heads.setIfInBounds key (i+1)
      prev := prev.push head
  return finishBits (symbol s 256)

-- Caller bounds src to maxBlockInput. A fixed-code stream is only selected
-- if no larger than stored, so its BSIZE always fits the two-byte BC field.
private def dataMember (level : Nat) (src : ByteArray) : Bytes :=
  if level == 0 then member src (stored src)
  else
    let payload := fixed level src
    member src (if payload.size ≤ src.size + 5 then payload else stored src)

/-- Construct one nonempty BGZF data member, without the EOF marker. Returns
    none for an empty or oversized buffer. Level validation belongs to the CLI. -/
def encodeBlock? (level : Nat) (bs : Bytes) : Option Bytes :=
  if bs.isEmpty || bs.length > maxBlockInput then none
  else some (dataMember level bs.toByteArray)

/-- Arbitrarily many data members, with no EOF marker; [] maps to []. -/
def encodeBlocks (level : Nat) (bs : Bytes) : Bytes := Id.run do
  let count := (bs.length + maxBlockInput - 1) / maxBlockInput
  if count == 1 then return dataMember level bs.toByteArray
  let mut rest := bs
  let mut rev : List Bytes := []
  for _ in [:count] do
    let block := rest.take maxBlockInput
    rest := rest.drop maxBlockInput
    rev := dataMember level block.toByteArray :: rev
  return rev.reverse.flatten

/-- A complete BGZF stream, containing exactly one terminal EOF member. -/
def encode (level : Nat) (bs : Bytes) : Bytes := encodeBlocks level bs ++ eofMarker

private theorem stored_size (src : ByteArray) : (stored src).size = src.size + 5 := by
  simp [stored, le16, Nat.add_comm]

private theorem member_length (src payload : ByteArray) :
    (member src payload).length = payload.size + 26 := by
  simp [member, le16, le32]
  <;> omega

private theorem data_bound (level : Nat) (src : ByteArray) (h : src.size ≤ maxBlockInput) :
    (dataMember level src).length ≤ 65536 := by
  have hs : src.size + 5 + 26 ≤ 65536 := by
    change src.size ≤ 65505 at h
    omega
  unfold dataMember
  split
  · simpa [member_length, stored_size] using hs
  · dsimp only
    split
    · rw [member_length]
      omega
    · simpa [member_length, stored_size] using hs

/-- Successful per-block construction can never overflow the BC size field. -/
theorem encodeBlock_size {level : Nat} {bs m : Bytes} (h : encodeBlock? level bs = some m) :
    m.length ≤ 65536 := by
  unfold encodeBlock? at h
  split at h
  · contradiction
  · cases h
    apply data_bound
    simp_all

end Hck.Bgzf
