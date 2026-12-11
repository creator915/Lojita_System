import Pix.Types
namespace Pix.Inflate

open Pix.Types

-- Positions count bits from the first DEFLATE block, not the zlib header.
private structure Stream where
  bs : ByteArray
  start : Nat

private def corrupt (p : Nat) : String :=
  "flate: corrupt input before offset " ++ toString ((p + 7) / 8)

private def eof := "unexpected EOF"
private def tooBig := "zlib: output exceeds limit"

-- Up to 16 bits at any alignment. Out-of-range lookahead is zero;
-- bits actually consumed are bounds checked, including for Huffman codes.
private def peek (s : Stream) (p : Nat) : Nat :=
  let i := s.start + p / 8
  (le16 s.bs i + byte s.bs (i + 2) * 65536) >>> (p % 8)

private def bits (s : Stream) (p n : Nat) : Except String Nat := do
  if s.start * 8 + p + n > s.bs.size * 8 then throw eof
  return peek s p % (1 <<< n)

-- A terminal records total code length and symbol. Length zero means
-- either invalid (value zero) or the base of a 6-bit continuation table.
private structure Entry where
  width : Nat
  value : Nat

private def missing : Entry := ⟨0, 0⟩
private abbrev Table := Array Entry

private def reverseCode (code width : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [:width] do
    r := r * 2 + (code >>> j) % 2
  return r

-- Construct a canonical code, rejecting overfull and incomplete trees.
-- A lone one-bit code is legal, as is an unused distance alphabet.
private def makeTable (lens : Array Nat) (p : Nat) : Except String Table := do
  let mut count := Array.replicate 16 0
  for n in lens do
    if n > 15 then throw (corrupt p)
    count := count.modify n (· + 1)
  let used := lens.size - (count[0]?.getD 0)
  if used == 0 then return #[]
  let mut next := #[0]
  let mut code := 0
  for n in [1:16] do
    code := code * 2
    next := next.push code
    code := code + count[n]?.getD 0
    if code > (1 <<< n) then throw (corrupt p)
  if code != 32768 && !(used == 1 && count[1]? == some 1) then
    throw (corrupt p)
  let mut tab := Array.replicate 512 missing
  for sym in [:lens.size] do
    let n := lens[sym]?.getD 0
    if n != 0 then
      let c := next[n]?.getD 0
      next := next.setIfInBounds n (c + 1)
      -- Huffman codes go MSB first within the LSB-first bit stream.
      let rev := reverseCode c n
      let e : Entry := ⟨n, sym⟩
      if n ≤ 9 then
        for k in [:(1 <<< (9 - n))] do
          tab := tab.setIfInBounds (rev + (k <<< n)) e
      else
        let i := rev % 512
        let mut base := (tab[i]?.getD missing).value
        if base == 0 then
          base := tab.size
          tab := tab.setIfInBounds i ⟨0, base⟩
          for _ in [:64] do tab := tab.push missing
        for k in [:(1 <<< (15 - n))] do
          tab := tab.setIfInBounds (base + rev / 512 + (k <<< (n - 9))) e
  return tab

private def symbol (s : Stream) (tab : Table) (p : Nat) :
    Except String (Nat × Nat) := do
  let word := peek s p
  let root := tab[word % 512]?.getD missing
  let e := if root.width == 0 && root.value != 0 then
      tab[root.value + word / 512 % 64]?.getD missing
    else root
  if s.start * 8 + p + max 1 e.width > s.bs.size * 8 then throw eof
  if e.width == 0 then throw (corrupt (p + 1))
  return (e.value, p + e.width)

private def fixedTables : Except String (Table × Table) := do
  let mut lens := #[]
  for i in [:288] do
    lens := lens.push (if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  let lit ← makeTable lens 0
  let dist ← makeTable (Array.replicate 32 5) 0
  return (lit, dist)

private def order : Array Nat :=
  #[16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

private def dynamicTables (s : Stream) (pos : Nat) :
    Except String (Table × Table × Nat) := do
  let header ← bits s pos 14
  let nl := 257 + header % 32
  let nd := 1 + (header >>> 5) % 32
  let nc := 4 + (header >>> 10)
  let mut p := pos + 14
  if nl > 286 || nd > 30 then throw (corrupt p)
  let mut cl := Array.replicate 19 0
  for i in [:nc] do
    let n ← bits s p 3
    p := p + 3
    cl := cl.setIfInBounds (order[i]?.getD 0) n
  let codes ← makeTable cl p
  if codes.isEmpty then throw (corrupt p)

  -- Runs may cross the literal/distance alphabet boundary.
  let mut lens := #[]
  for _ in [:(nl + nd)] do
    if lens.size == nl + nd then break
    let (v, after) ← symbol s codes p
    p := after
    if v < 16 then
      lens := lens.push v
    else
      if v == 16 && lens.isEmpty then throw (corrupt p)
      let width := if v == 16 then 2 else if v == 17 then 3 else 7
      let extra ← bits s p width
      p := p + width
      let times := extra + if v == 18 then 11 else 3
      if lens.size + times > nl + nd then throw (corrupt p)
      let n := if v == 16 then lens[lens.size - 1]?.getD 0 else 0
      for _ in [:times] do lens := lens.push n
  if lens[256]?.getD 0 == 0 then throw (corrupt p)
  let lit ← makeTable (lens.extract 0 nl) p
  let dist ← makeTable (lens.extract nl (nl + nd)) p
  return (lit, dist, p)

-- After two groups with no extra bits, each group doubles the span.
-- Lengths have four symbols per group, distances two.
private def expand (s : Stream) (p index group first : Nat) :
    Except String (Nat × Nat) := do
  if index < 2 * group then return (first + index, p)
  let n := index / group - 1
  let extra ← bits s p n
  return (first + ((group + index % group) <<< n) + extra, p + n)

private def compressed (s : Stream) (pos : Nat) (lit dist : Table)
    (initial : ByteArray) (limit : Nat) : Except String (ByteArray × Nat) := do
  let mut p := pos
  let mut out := initial
  -- Every successful iteration consumes at least one bit.
  for _ in [:(s.bs.size * 8 - pos)] do
    let (v, after) ← symbol s lit p
    p := after
    if v < 256 then
      if out.size ≥ limit then throw tooBig
      out := out.push v.toUInt8
    else if v == 256 then
      return (out, p)
    else
      if v > 285 then throw (corrupt p)
      let (len, q) ← if v == 285 then pure (258, p) else expand s p (v - 257) 4 3
      let (d, r) ← symbol s dist q
      if d ≥ 30 then throw (corrupt r)
      let (back, t) ← expand s r d 2 1
      p := t
      if back > out.size then throw (corrupt p)
      if out.size + len > limit then throw tooBig
      -- Read relative to the growing end, including overlapping matches.
      for _ in [:len] do
        let b := out[out.size - back]?.getD 0
        out := out.push b
  throw eof

private def stored (s : Stream) (p : Nat) (initial : ByteArray) (limit : Nat) :
    Except String (ByteArray × Nat) := do
  let atByte := (p + 7) / 8
  let i := s.start + atByte
  if i + 4 > s.bs.size then throw eof
  let n := le16 s.bs i
  if n + le16 s.bs (i + 2) != 65535 then throw (corrupt ((atByte + 4) * 8))
  if i + 4 + n > s.bs.size then throw eof
  if initial.size + n > limit then throw tooBig
  let mut out := initial
  for j in [:(n)] do out := out.push (s.bs[i + 4 + j]?.getD 0)
  return (out, (atByte + 4 + n) * 8)

private def adler32 (out : ByteArray) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for i in [:out.size] do
    a := (a + byte out i) % 65521
    b := (b + a) % 65521
  return b * 65536 + a

private def table : Array UInt32 := (Array.range 256).map fun i => Id.run do
  let mut v : UInt32 := i.toUInt32
  for _ in [:8] do
    v := (v >>> (1 : UInt32)) ^^^ (if v &&& 1 == 1 then 0xedb88320 else 0)
  return v

def crc (bs : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut c : UInt32 := 0xffffffff
  for pos in [start:stop] do
    let i := ((c ^^^ (byte bs pos).toUInt32) &&& 255).toNat
    c := (c >>> 8) ^^^ (table[i]?.getD 0)
  return (c ^^^ 0xffffffff).toNat

private def blocks (s : Stream) (limit : Nat) : Except String (ByteArray × Nat) := do
  let mut p := 0
  let mut out := ByteArray.empty
  -- Each block consumes at least its three header bits.
  for _ in [:((s.bs.size - s.start) * 8 / 3)] do
    let h ← bits s p 3
    p := p + 3
    let kind := h / 2
    if kind == 3 then throw (corrupt p)
    let (data, next) ← if kind == 0 then stored s p out limit else do
      let (lit, dist, q) ← if kind == 1 then do
          let (l, d) ← fixedTables
          pure (l, d, p)
        else dynamicTables s p
      compressed s q lit dist out limit
    out := data
    p := next
    if h % 2 == 1 then
      let i := s.start + (p + 7) / 8
      return (out,i)
  throw eof

-- Read one zlib member. The history survives block boundaries; the
-- checksum starts at the next byte after the final block's last bit.
def decode (bs : ByteArray) (limit : Nat) : Except String ByteArray := do
  if bs.size == 0 then throw "EOF"
  if bs.size < 2 then throw eof
  let cmf := byte bs 0
  if cmf % 16 != 8 || cmf / 16 > 7 || be16 bs 0 % 31 != 0 then
    throw "zlib: invalid header"
  let dict := byte bs 1 &&& 32 != 0
  if dict then
    if bs.size < 6 then throw eof
    -- No preset dictionary supplied: only the empty dictionary matches.
    if be32 bs 2 != 1 then throw "zlib: invalid dictionary"
  let s : Stream := ⟨bs, if dict then 6 else 2⟩
  let (out,i) ← blocks s limit
  if i + 4 > bs.size then throw eof
  if be32 bs i != adler32 out then throw "zlib: invalid checksum"
  return out

def gunzip (bs : ByteArray) (limit : Nat) : Except String ByteArray := do
  if bs.size < 10 || be16 bs 0 != 0x1f8b || byte bs 2 != 8 then throw "gzip: invalid header"
  let f := byte bs 3
  let mut i := 10
  if f &&& 4 != 0 then i := i + 2 + le16 bs i
  for flag in [8,16] do
    if f &&& flag != 0 then
      for _ in [i:bs.size] do
        i := i + 1
        if byte bs (i-1) == 0 then break
  if f &&& 2 != 0 then i := i + 2
  let (out,stop) ← blocks ⟨bs,i⟩ limit
  if stop + 8 > bs.size then throw eof
  if crc out 0 out.size != le32 bs stop || out.size != le32 bs (stop+4) then
    throw "gzip: invalid checksum"
  return out

end Pix.Inflate
