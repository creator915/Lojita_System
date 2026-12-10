import LojitaCtx.Posix.Types
namespace Hck.Inflate

open LojitaCtx.Posix (Bytes)

private def eofMsg := "unexpected end of file"
private def headerMsg := "invalid gzip header"
private def deflateMsg := "corrupt deflate stream"
private def crcMsg := "corrupt gzip stream does not have a matching checksum"

-- The zero padding is for lookahead only. Consuming reads check the actual
-- input length, including the length of the chosen Huffman code.
private def octet (src : ByteArray) (i : Nat) : UInt8 :=
  if h : i < src.size then src[i] else 0

private def le16 (src : ByteArray) (i : Nat) : Nat :=
  (octet src i).toNat ||| ((octet src (i+1)).toNat <<< 8)

private def le32 (src : ByteArray) (i : Nat) : UInt32 :=
  UInt32.ofNat (le16 src i ||| (le16 src (i+2) <<< 16))

-- At least 16 lookahead bits at any intra-byte offset.
private def window (src : ByteArray) (p : Nat) : Nat :=
  let i := p / 8
  (le16 src i ||| ((octet src (i+2)).toNat <<< 16)) >>> (p % 8)

private def takeBits (src : ByteArray) (p n : Nat) : Except String (Nat × Nat) :=
  if p+n > src.size*8 then .error eofMsg
  else .ok (window src p &&& ((1 <<< n) - 1), p+n)

private inductive Trie where
  | hole
  | leaf (bits symbol : Nat)
  | fork (zero one : Trie)

private structure Table where
  width : Nat
  mask : Nat
  front : Array Trie

private inductive Alphabet where
  | runs
  | lits
  | dists

-- Insert the canonical code MSB first; in the byte stream that first bit
-- occurs at the *low* end of the lookahead window.
private def insertCode (word : Nat) (value : Trie) : Nat → Trie → Trie
  | 0, _ => value
  | k+1, t =>
    let (a, b) := match t with
      | .fork a b => (a, b)
      | _ => (Trie.hole, Trie.hole)
    if (word >>> k) % 2 == 0 then .fork (insertCode word value k a) b
    else .fork a (insertCode word value k b)

private def skipPrefix : Nat → Nat → Trie → Trie
  | k+1, w, .fork a b =>
    skipPrefix k (w >>> 1) (if w % 2 == 0 then a else b)
  | _, _, t => t

private def buildTable (lens : Array Nat) (kind : Alphabet) : Except String Table := do
  let limit := match kind with | .runs => 7 | _ => 15
  if let .lits := kind then
    if lens[256]?.getD 0 == 0 then throw deflateMsg
  let mut counts := Array.replicate (limit+1) 0
  let mut longest := 0
  for n in lens do
    if n > limit then throw deflateMsg
    if n != 0 then
      counts := counts.setIfInBounds n (counts[n]?.getD 0 + 1)
      longest := max longest n
  if longest == 0 then
    match kind with
    | .dists => return ⟨0, 0, #[.hole]⟩
    | _ => throw deflateMsg
  let mut next := Array.replicate (longest+1) 0
  let mut used := 0
  for n in [1:longest+1] do
    let first := used * 2
    used := first + counts[n]?.getD 0
    if used > (1 <<< n) then throw deflateMsg
    next := next.setIfInBounds n first
  let singleOK := match kind with | .runs => false | _ => longest == 1
  if used != (1 <<< longest) && !singleOK then throw deflateMsg
  let mut t := Trie.hole
  for sym in [:lens.size] do
    let n := lens[sym]?.getD 0
    if n != 0 then
      let c := next[n]?.getD 0
      t := insertCode c (.leaf n sym) n t
      next := next.setIfInBounds n (c+1)
  -- A bounded first-level table avoids allocating 2^15 entries for a
  -- sparse long-code tail. Leaves in the table still carry their true size.
  let width := min longest 9
  let size := 1 <<< width
  let mut front := Array.emptyWithCapacity size
  for i in [:size] do
    front := front.push (skipPrefix width i t)
  return ⟨width, size-1, front⟩

private def finishSymbol (p endBit : Nat) : Trie → Nat → Except String (Nat × Nat)
  | .hole, _ => .error deflateMsg
  | .leaf n s, _ =>
    if p+n > endBit then .error eofMsg else .ok (s, p+n)
  | .fork a b, w =>
    if w % 2 == 0 then finishSymbol p endBit a (w >>> 1)
    else finishSymbol p endBit b (w >>> 1)

private def symbol (src : ByteArray) (p : Nat) (t : Table) : Except String (Nat × Nat) :=
  let endBit := src.size*8
  if p >= endBit then .error eofMsg else
    let w := window src p
    finishSymbol p endBit (t.front[w &&& t.mask]?.getD .hole) (w >>> t.width)

private def fixedTables : Except String (Table × Table) := do
  let mut lens := Array.emptyWithCapacity 288
  for i in [:288] do
    lens := lens.push (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  let l ← buildTable lens .lits
  let d ← buildTable (Array.replicate 32 5) .dists
  return (l, d)


private def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def pushRun (xs : Array Nat) (n value : Nat) : Array Nat := Id.run do
  let mut ys := xs
  for _ in [:n] do ys := ys.push value
  return ys

-- Decode both alphabets as a single sequence: a repeat may straddle the
-- literal/distance boundary. Each step fills at least one requested slot.
private def readLengths (src : ByteArray) (t : Table) (want : Nat) :
    Nat → Nat → Array Nat → Except String (Array Nat × Nat)
  | 0, p, xs =>
    if xs.size == want then .ok (xs, p) else .error deflateMsg
  | fuel+1, p, xs => do
    if xs.size == want then return (xs, p)
    let (r, p) ← symbol src p t
    if r < 16 then
      readLengths src t want fuel p (xs.push r)
    else
      let (base, extra, value) ← match r with
        | 16 => match xs.back? with
          | none => throw deflateMsg
          | some last => pure (3, 2, last)
        | 17 => pure (3, 3, 0)
        | 18 => pure (11, 7, 0)
        | _ => throw deflateMsg
      let (v, p) ← takeBits src p extra
      let n := base+v
      if xs.size+n > want then throw deflateMsg
      readLengths src t want fuel p (pushRun xs n value)

private def dynamicTables (src : ByteArray) (p : Nat) : Except String (Table × Table × Nat) := do
  let (hlit, p) ← takeBits src p 5
  if hlit > 29 then throw deflateMsg
  let (hdist, p) ← takeBits src p 5
  let (hclen, p) ← takeBits src p 4
  let mut q := p
  let mut cs := Array.replicate 19 0
  for i in [:hclen+4] do
    let (n, q') ← takeBits src q 3
    cs := cs.setIfInBounds (order[i]?.getD 0) n
    q := q'
  let runs ← buildTable cs .runs
  let nl := hlit+257
  let want := nl+hdist+1
  let (lens, p) ← readLengths src runs want want q (Array.emptyWithCapacity want)
  let l ← buildTable (lens.extract 0 nl) .lits
  let d ← buildTable (lens.extract nl want) .dists
  return (l, d, p)

private def matchLength (src : ByteArray) (p sym : Nat) : Except String (Nat × Nat) := do
  if sym <= 264 then return (sym-254, p)
  if sym == 285 then return (258, p)
  if sym > 285 then throw deflateMsg
  let k := sym-265
  let e := k/4+1
  let (x, p) ← takeBits src p e
  return (3 + ((4+k%4) <<< e) + x, p)

private def matchDistance (src : ByteArray) (p sym : Nat) : Except String (Nat × Nat) := do
  if sym < 4 then return (sym+1, p)
  if sym >= 30 then throw deflateMsg
  let e := sym/2-1
  let (x, p) ← takeBits src p e
  return (1 + ((2+sym%2) <<< e) + x, p)

-- The source index advances with dst.size, including into this very match.
private def copyMatch (out : ByteArray) (d n : Nat) : ByteArray := Id.run do
  let mut dst := out
  for _ in [:n] do
    let b := octet dst (dst.size-d)
    dst := dst.push b
  return dst

private def codedLoop (src : ByteArray) (l d : Table) (start : Nat) :
    Nat → Nat → ByteArray → Except String (Nat × ByteArray)
  | 0, _, _ => .error eofMsg
  | fuel+1, p, out => do
    let (s, p) ← symbol src p l
    if s < 256 then
      codedLoop src l d start fuel p (out.push (UInt8.ofNat s))
    else if s == 256 then
      return (p, out)
    else
      let (n, p) ← matchLength src p s
      let (dsym, p) ← symbol src p d
      let (dist, p) ← matchDistance src p dsym
      if dist > out.size-start then throw deflateMsg
      codedLoop src l d start fuel p (copyMatch out dist n)

private def coded (src : ByteArray) (l d : Table) (start p : Nat) (out : ByteArray) :=
  -- Even the shortest literal/length or end symbol consumes one bit.
  codedLoop src l d start (src.size*8-p) p out

private def storedBlock (src : ByteArray) (p : Nat) (out : ByteArray) :
    Except String (Nat × ByteArray) := do
  let i := (p+7)/8
  if i+4 > src.size then throw eofMsg
  let n := le16 src i
  if n + le16 src (i+2) != 65535 then throw deflateMsg
  let stop := i+4+n
  if stop > src.size then throw eofMsg
  return (stop*8, src.copySlice (i+4) out out.size n false)

private def blocks (src : ByteArray) (start : Nat) :
    Nat → Nat → ByteArray → Except String (Nat × ByteArray)
  | 0, _, _ => .error eofMsg
  | fuel+1, p, out => do
    let (tag, p) ← takeBits src p 3
    let (q, dst) ← match tag/2 with
      | 0 => storedBlock src p out
      | 1 => do
        let (l, d) ← fixedTables
        coded src l d start p out
      | 2 => do
        let (l, d, q) ← dynamicTables src p
        coded src l d start q out
      | _ => throw deflateMsg
    if tag % 2 == 1 then return (q, dst)
    else blocks src start fuel q dst

private def inflateAt (src : ByteArray) (i : Nat) (out : ByteArray) :=
  -- Three header bits are consumed per block, independent of its output.
  blocks src out.size ((src.size-i)*8/3) (i*8) out


-- Reflected CRC-32, initial and final XOR both all ones.
private def crcTable : Array UInt32 := Id.run do
  let mut tab := Array.emptyWithCapacity 256
  for i in [:256] do
    let mut x := UInt32.ofNat i
    for _ in [:8] do
      x := if x &&& 1 == 0 then x >>> 1 else (x >>> 1) ^^^ 0xedb88320
    tab := tab.push x
  return tab

private def crc32 (src : ByteArray) (lo hi : Nat) : UInt32 := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [lo:hi] do
    let j := (c.toUInt8 ^^^ octet src i).toNat
    c := (c >>> 8) ^^^ crcTable[j]?.getD 0
  return c ^^^ 0xffffffff

private def skipExtra (src : ByteArray) (p : Nat) : Except String Nat := do
  if p+2 > src.size then throw eofMsg
  let q := p+2 + le16 src p
  if q > src.size then throw eofMsg
  return q

private def skipString (src : ByteArray) : Nat → Nat → Except String Nat
  | 0, _ => .error eofMsg
  | fuel+1, i =>
    if octet src i == 0 then .ok (i+1) else skipString src fuel (i+1)

private def payloadOffset (src : ByteArray) (i : Nat) : Except String Nat := do
  if i+10 > src.size then throw eofMsg
  if octet src i != 0x1f || octet src (i+1) != 0x8b || octet src (i+2) != 8 then
    throw headerMsg
  let flags := (octet src (i+3)).toNat
  if flags >= 32 then throw headerMsg
  let p := i+10
  let p ← if flags &&& 4 != 0 then skipExtra src p else pure p
  let p ← if flags &&& 8 != 0 then skipString src (src.size-p) p else pure p
  let p ← if flags &&& 16 != 0 then skipString src (src.size-p) p else pure p
  if flags &&& 2 != 0 then
    if p+2 > src.size then throw eofMsg
    if (crc32 src i p).toUInt16.toNat != le16 src p then throw crcMsg
    return p+2
  return p

private def members (src : ByteArray) : Nat → Nat → ByteArray → Except String ByteArray
  | 0, _, _ => .error eofMsg
  | fuel+1, i, out => do
    let start := out.size
    let p ← payloadOffset src i
    let (endBit, dst) ← inflateAt src p out
    let trailer := (endBit+7)/8
    let next := trailer+8
    if next > src.size then throw eofMsg
    if UInt32.ofNat (dst.size-start) != le32 src (trailer+4) then throw crcMsg
    if crc32 dst start dst.size != le32 src trailer then throw crcMsg
    if next == src.size then return dst
    members src fuel next dst

/-- Decode a gzip file, validating each member before advancing to the next.
    Members share an append-only output buffer, never a DEFLATE history. -/
def gunzip (data : Bytes) : Except String Bytes := do
  let src := data.toByteArray
  -- Each successful member consumes at least its 10-byte header and
  -- 8-byte trailer. Allow a final attempt even on short/empty input.
  let out ← members src (src.size/18+1) 0 ByteArray.empty
  return out.data.toList

end Hck.Inflate
