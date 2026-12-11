import Std.Data.ByteSlice
namespace Rhit.Gzip

-- Absolute bit offsets let Huffman blocks follow one another without byte
-- alignment. Only stored blocks and the gzip wrapper request alignment.
private structure Cursor where
  data : ByteArray
  bit : Nat

private abbrev Parse := StateT Cursor (Except String)

private def eof := "unexpected end of file"
private def badHeader := "invalid gzip header"
private def badCheck := "corrupt gzip stream does not have a matching checksum"
private def badCode := "corrupt deflate stream: invalid Huffman code"

-- Lookahead can extend past the last byte. Consuming a field or Huffman leaf
-- always checks its actual bit length, not the size of the lookahead word.
private def byteAt (buf : ByteArray) (i : Nat) : Nat :=
  if h : i < buf.size then buf[i].toNat else 0

private def peek (s : Cursor) : Nat :=
  let i := s.bit / 8
  let w := byteAt s.data i ||| (byteAt s.data (i+1) <<< 8) ||| (byteAt s.data (i+2) <<< 16)
  w >>> (s.bit % 8)

-- All callers request at most 16 bits (including unaligned fields).
private def bits (n : Nat) : Parse Nat := fun s =>
  if s.bit + n > s.data.size * 8 then .error eof
  else .ok (peek s &&& ((1 <<< n) - 1), { s with bit := s.bit + n })

private def alignByte : Parse Unit := fun s =>
  .ok ((), { s with bit := (s.bit + 7) / 8 * 8 })

private def leftBits : Parse Nat := fun s => .ok (s.data.size * 8 - s.bit, s)

private inductive Tree where
  | gap
  | leaf (sym : Nat)
  | fork (zero one : Tree)

private inductive Alphabet where
  | precode
  | litLen
  | dist
  deriving DecidableEq

-- In canonical order, the symbols ending at depth d precede all the
-- internal nodes at depth d. Pairing neighbors from the bottom up therefore
-- constructs the tree without reversing or enumerating packed bit strings.
private def siblings : List Tree → Except String (List Tree)
  | [] => .ok []
  | a :: b :: rest => do return .fork a b :: (← siblings rest)
  | [_] => .error "corrupt deflate stream: incomplete Huffman tree"

private def assemble (kind : Alphabet) (rows : Array (List Tree)) :
    Nat → List Tree → Except String Tree
  | 0, row =>
    match row with
    | [a,b] => .ok (.fork a b)
    | [.leaf n] =>
      if kind != .precode then .ok (.fork (.leaf n) .gap) else .error badCode
    | [] => if kind == .dist then .ok .gap else .error badCode
    | _ => .error "corrupt deflate stream: invalid Huffman tree"
  | d+1, deeper => do
    let row := (rows[d+1]?.getD []).reverse ++ deeper
    if d == 0 then assemble kind rows d row
    else assemble kind rows d (← siblings row)

private def build (kind : Alphabet) (maxLen : Nat) (lengths : Array Nat) : Except String Tree := do
  let mut rows := Array.replicate (maxLen+1) ([] : List Tree)
  let mut sym := 0
  for w in lengths do
    if w > maxLen then throw badCode
    if w != 0 then rows := rows.modify w fun r => .leaf sym :: r
    sym := sym + 1
  assemble kind rows maxLen []

-- The low bit is next on the wire, but the path goes root to leaf (the
-- canonical code's most significant bit first).
private def walk (s : Cursor) (w used : Nat) : Tree → Except String (Nat × Cursor)
  | .gap => .error badCode
  | .leaf sym =>
    if s.bit + used > s.data.size * 8 then .error eof
    else .ok (sym, { s with bit := s.bit + used })
  | .fork l r =>
    if w % 2 == 0 then walk s (w >>> 1) (used+1) l else walk s (w >>> 1) (used+1) r

private def symbol (t : Tree) : Parse Nat := fun s => walk s (peek s) 0 t

private def fixed : Except String (Tree × Tree) := do
  let widths := (Array.range 288).map fun i =>
    if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
  return (← build .litLen 15 widths, ← build .dist 15 (Array.replicate 32 5))

private def codeOrder : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def readLengths (pre : Tree) (total : Nat) : Parse (Array Nat) := do
  let mut lens : Array Nat := #[]
  -- Every token writes at least one length. Repeats may straddle the split
  -- between the literal/length and distance tables.
  for _ in [:total] do
    if lens.size == total then break
    let s ← symbol pre
    let (w, n) ← match s with
      | 16 => do
        let some w := lens.back? | throw "corrupt deflate stream: repeat without previous length"
        pure (w, (← bits 2) + 3)
      | 17 => do pure (0, (← bits 3) + 3)
      | 18 => do pure (0, (← bits 7) + 11)
      | w => pure (w, 1)
    if lens.size + n > total then throw "corrupt deflate stream: too many code lengths"
    for _ in [:n] do lens := lens.push w
  return lens

private def dynamicTrees : Parse (Tree × Tree) := do
  let nl := (← bits 5) + 257
  let nd := (← bits 5) + 1
  let nc := (← bits 4) + 4
  if nl > 286 then throw "corrupt deflate stream: too many literal/length codes"
  let mut widths := Array.replicate 19 0
  for i in [:nc] do widths := widths.setIfInBounds (codeOrder[i]?.getD 0) (← bits 3)
  let pre ← liftM (build .precode 7 widths)
  let lens ← readLengths pre (nl + nd)
  if lens[256]?.getD 0 == 0 then throw "corrupt deflate stream: missing end-of-block code"
  return (← liftM (build .litLen 15 (lens.extract 0 nl)),
          ← liftM (build .dist 15 (lens.extract nl (nl + nd))))

-- RFC 1951 §3.2.5 groups four length codes, or two distance codes, at
-- each nonzero extra-bit width. Length code 285 denotes 258 directly.
private def matchLength (s : Nat) : Parse Nat := do
  if s < 257 || s > 285 then throw "corrupt deflate stream: invalid length code"
  if s == 285 then return 258
  let k := s - 257
  if k < 8 then return k + 3
  let e := k / 4 - 1
  return ((4 + k % 4) <<< e) + 3 + (← bits e)

private def matchDistance (s : Nat) : Parse Nat := do
  if s >= 30 then throw "corrupt deflate stream: invalid distance code"
  if s < 4 then return s + 1
  let e := s / 2 - 1
  return ((2 + s % 2) <<< e) + 1 + (← bits e)

-- Re-index the growing buffer for every byte. A match can read bytes it has
-- just written, including the distance-one run-length encoding case.
private def copyMatch (dist : Nat) (pos : 0 < dist) :
    (n : Nat) → (out : ByteArray) → dist ≤ out.size → ByteArray
  | 0, out, _ => out
  | n+1, out, h =>
    let b := out[out.size - dist]'(by omega)
    copyMatch dist pos n (out.push b) (by simp; omega)

-- A Huffman token consumes at least one bit even for singleton alphabets.
-- The bound is input-derived, not a limit on the uncompressed size.
private def compressed (lit dist : Tree) (base : Nat) : Nat → ByteArray → Parse ByteArray
  | 0, _ => throw eof
  | fuel+1, out => do
    let s ← symbol lit
    if s < 256 then compressed lit dist base fuel (out.push s.toUInt8)
    else if s == 256 then pure out
    else
      let len ← matchLength s
      let d ← matchDistance (← symbol dist)
      if h : 0 < d ∧ d ≤ out.size - base then
        compressed lit dist base fuel (copyMatch d h.1 len out (by omega))
      else throw "corrupt deflate stream: distance too far back"

private def stored (out : ByteArray) : Parse ByteArray := do
  alignByte
  let n ← bits 16
  let inv ← bits 16
  if n + inv != 65535 then throw "corrupt deflate stream: invalid stored block lengths"
  let s ← get
  let i := s.bit / 8
  if i + n > s.data.size then throw eof
  set { s with bit := (i+n)*8 }
  return s.data.copySlice i out out.size n false

private def blocks (base : Nat) : Nat → ByteArray → Parse ByteArray
  | 0, _ => throw eof
  | fuel+1, out => do
    let last ← bits 1
    let typ ← bits 2
    let out ← match typ with
      | 0 => stored out
      | 1 | 2 => do
        let (lit, dist) ← if typ == 1 then liftM fixed else dynamicTrees
        compressed lit dist base (← leftBits) out
      | _ => throw "corrupt deflate stream: reserved block type"
    if last == 1 then return out
    blocks base fuel out

private def crcEntry : Nat → UInt32 → UInt32
  | 0, v => v
  | n+1, v =>
    let hi := v >>> 1
    crcEntry n (if v &&& 1 == 0 then hi else hi ^^^ 0xedb88320)

private def crcTable : Array UInt32 := (Array.range 256).map (fun i => crcEntry 8 i.toUInt32)

private def crc32 (buf : ByteArray) (start stop : Nat) : UInt32 :=
  let c := buf.foldl (fun (v : UInt32) b =>
    let i := (v.toUInt8 ^^^ b).toNat
    (v >>> 8) ^^^ (crcTable[i]?.getD 0)) 0xffffffff start stop
  c ^^^ 0xffffffff

private def skipBytes (n : Nat) : Parse Unit := fun s =>
  let next := s.bit + n*8
  if next > s.data.size*8 then .error eof else .ok ((), { s with bit := next })

private def pastNul (buf : ByteArray) (i : Nat) : Except String Nat :=
  if h : i < buf.size then
    if buf[i] == 0 then .ok (i+1) else pastNul buf (i+1)
  else .error eof
termination_by buf.size - i

private def skipString : Parse Unit := fun s => do
  let next ← pastNul s.data (s.bit / 8)
  return ((), { s with bit := next*8 })

private def header : Parse Unit := do
  let start ← get
  if start.bit + 80 > start.data.size * 8 then throw eof
  let magic ← bits 16
  let cm ← bits 8
  let flags ← bits 8
  if magic != 0x8b1f || cm != 8 || flags >= 32 then throw badHeader
  skipBytes 6 -- MTIME, XFL, OS
  if flags &&& 4 != 0 then skipBytes (← bits 16)
  if flags &&& 8 != 0 then skipString
  if flags &&& 16 != 0 then skipString
  if flags &&& 2 != 0 then
    let stop ← get
    let check ← bits 16
    if (crc32 start.data (start.bit / 8) (stop.bit / 8)).toNat % 65536 != check then throw badCheck

private def le32 : Parse UInt32 := do
  let lo ← bits 16
  let hi ← bits 16
  return (lo + (hi <<< 16)).toUInt32

private def members : Nat → ByteArray → Parse ByteArray
  | 0, _ => throw eof
  | fuel+1, out => do
    header
    let base := out.size
    let out ← blocks base (← leftBits) out
    alignByte
    let check ← le32
    let size ← le32
    if (out.size - base).toUInt32 != size || crc32 out base out.size != check then throw badCheck
    if (← leftBits) == 0 then return out
    members fuel out

/-- Decode a complete gzip file. Concatenated members have separate CRCs and
    LZ77 histories; trailing data must itself be a valid member. -/
def decompress (input : List UInt8) : Except String (List UInt8) := do
  let buf := input.toByteArray
  let (out, _) ← members (buf.size + 1) ByteArray.empty ⟨buf, 0⟩
  return out.data.toList

-- The log reader consumes one gzip member; any later members belong to a
-- separate stream. Data already produced precedes a trailer error.
def readFirst (input : List UInt8) : Except String (List UInt8 × Option String) := do
  let buf := input.toByteArray
  let (_, s) ← header ⟨buf,0⟩
  let (out, s) ← blocks 0 (buf.size*8 - s.bit) ByteArray.empty s
  let (_, s) ← alignByte s
  let bs := out.data.toList
  let .ok (expected,s) := le32 s | return (bs,some eof)
  let .ok (size,_) := le32 s | return (bs,some eof)
  if out.size.toUInt32 != size || crc32 out 0 out.size != expected then return (bs,some badCheck)
  return (bs,none)

end Rhit.Gzip
