import Std.Tactic
namespace Stk.Gzip

-- Positions in a block are absolute bit offsets. Lookahead is zero-extended;
-- the readers check how many real bits are consumed, not the lookahead width.
@[inline] private def octet (src : ByteArray) (i : Nat) : UInt8 :=
  if h : i < src.size then src.get i h else 0

@[inline] private def le16 (src : ByteArray) (i : Nat) : Nat :=
  (octet src i).toNat ||| ((octet src (i+1)).toNat <<< 8)

@[inline] private def window (src : ByteArray) (p : Nat) : Nat :=
  let i := p >>> 3
  (le16 src i ||| ((octet src (i+2)).toNat <<< 16)) >>> (p &&& 7)

-- All fields read here are at most 16 bits.
@[inline] private def bits (src : ByteArray) (p n : Nat) : Option (Nat × Nat) :=
  if p + n ≤ 8 * src.size then
    some (window src p &&& ((1 <<< n) - 1), p + n)
  else none

private def reverseLow : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, x, acc => reverseLow n (x >>> 1) (2 * acc + (x &&& 1))

private structure Huff where
  mask : Nat
  slots : Array Nat

-- A slot packs (symbol * 16 + bit length); zero means "no code".
-- Canonical codes arrive MSB first within an LSB-first bit stream, so reverse
-- the actual code, then replicate it for every suffix in the lookahead.
private def huffman (lens : Array Nat) (singleOK emptyOK : Bool) : Option Huff := do
  let mut counts := Array.replicate 16 0
  let mut width := 0
  for n in lens do
    guard (n ≤ 15)
    if n != 0 then
      counts := counts.set! n (counts[n]! + 1)
      width := max width n
  if width == 0 then
    guard emptyOK
    return ⟨0, #[0]⟩
  let size := 1 <<< width
  let mut first := 0
  let mut next := Array.replicate (width + 1) 0
  for n in [1:width+1] do
    first := 2 * (first + counts[n-1]!)
    next := next.set! n first
  let used := first + counts[width]!
  guard (used == size || (singleOK && width == 1 && used == 1))
  let mut slots := Array.replicate size 0
  for sym in [:lens.size] do
    let n := lens[sym]!
    if n != 0 then
      let c := next[n]!
      next := next.set! n (c+1)
      let lo := reverseLow n c 0
      let entry := 16 * sym + n
      for suffix in [:(1 <<< (width-n))] do
        slots := slots.set! (lo + (suffix <<< n)) entry
  return ⟨size-1, slots⟩

@[inline] private def symbol (src : ByteArray) (h : Huff) (p : Nat) : Option (Nat × Nat) := do
  let entry := h.slots[window src p &&& h.mask]!
  let n := entry &&& 15
  guard (n != 0 && p + n ≤ 8 * src.size)
  return (entry >>> 4, p+n)

private def fixed : Option (Huff × Huff) := do
  let lens := Array.ofFn fun (i : Fin 288) =>
    if i.val < 144 then 8 else if i.val < 256 then 9 else if i.val < 280 then 7 else 8
  return (← huffman lens false false, ← huffman (Array.replicate 32 5) false false)

private def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def pushN (v : Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n+1, a => pushN v n (a.push v)

-- Every successful code-length token emits at least one length. Repeats may
-- span the literal/distance boundary, so read both alphabets into one array.
private def lengths (src : ByteArray) (h : Huff) (total : Nat) :
    Nat → Nat → Array Nat → Option (Array Nat × Nat)
  | 0, _, _ => none
  | fuel+1, p, a => do
    if a.size == total then return (a, p)
    let (s, q) ← symbol src h p
    if s < 16 then lengths src h total fuel q (a.push s)
    else
      let (v, base, extra) ← match s with
        | 16 => do let v ← a.back?; pure (v, 3, 2)
        | 17 => pure (0, 3, 3)
        | 18 => pure (0, 11, 7)
        | _ => none
      let (x, r) ← bits src q extra
      guard (a.size + base + x ≤ total)
      lengths src h total fuel r (pushN v (base+x) a)

private def dynamic (src : ByteArray) (p : Nat) : Option ((Huff × Huff) × Nat) := do
  let (l, q) ← bits src p 5
  let (d, r) ← bits src q 5
  let (k, t) ← bits src r 4
  guard (l ≤ 29)
  let mut pos := t
  let mut alphabet := Array.replicate 19 0
  for i in [:k+4] do
    let (n, t') ← bits src pos 3
    alphabet := alphabet.set! order[i]! n
    pos := t'
  let cl ← huffman alphabet false false
  let nl := 257 + l
  let total := nl + d + 1
  let (a, u) ← lengths src cl total (total+1) pos #[]
  guard (a[256]! != 0)
  let lit ← huffman (a.extract 0 nl) true false
  let dist ← huffman (a.extract nl total) true true
  return ((lit, dist), u)

private def readLength (src : ByteArray) (p sym : Nat) : Option (Nat × Nat) := do
  if sym < 265 then return (sym - 254, p) -- caller excluded 0..256
  if sym == 285 then return (258, p)
  guard (sym < 285)
  let i := sym - 265
  let extra := i / 4 + 1
  let (x, q) ← bits src p extra
  return (((4 + i % 4) <<< extra) + 3 + x, q)

private def readDistance (src : ByteArray) (p sym : Nat) : Option (Nat × Nat) := do
  if sym < 4 then return (sym+1, p)
  guard (sym < 30)
  let extra := sym / 2 - 1
  let (x, q) ← bits src p extra
  return (((2 + sym % 2) <<< extra) + 1 + x, q)

-- Read from the growing output, not a snapshot: matches can overlap.
private def matchCopy (dist : Nat) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n+1, out =>
    let b := octet out (out.size - dist)
    matchCopy dist n (out.push b)

private def codes (loose : Bool) (src : ByteArray) (lit dist : Huff) (memberStart : Nat) :
    Nat → Nat → ByteArray → Option (Nat × ByteArray)
  | 0, _, _ => none
  | fuel+1, p, out => do
    let some (s, q) := symbol src lit p | if loose && p+15 > 8*src.size then some (8*src.size,out) else none
    if s < 256 then
      codes loose src lit dist memberStart fuel q (out.push (UInt8.ofNat s))
    else if s == 256 then return (q, out)
    else
      let some (n, r) := readLength src q s | if loose && s <= 285 then some (8*src.size,out) else none
      let some (ds, t) := symbol src dist r | if loose && r+15 > 8*src.size then some (8*src.size,out) else none
      let some (back, u) := readDistance src t ds | if loose && ds < 30 then some (8*src.size,out) else none
      guard (back ≤ out.size - memberStart)
      codes loose src lit dist memberStart fuel u (matchCopy back n out)

private def storedCopy (src : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | n+1, i, out => storedCopy src n (i+1) (out.push (octet src i))

private def stored (loose : Bool) (src : ByteArray) (p : Nat) (out : ByteArray) : Option (Nat × ByteArray) := do
  let i := (p+7) / 8
  if loose && i+4 > src.size then return (8*src.size,out)
  guard (i + 4 ≤ src.size)
  let n := le16 src i
  guard (n + le16 src (i+2) == 65535 && (loose || i + 4 + n ≤ src.size))
  let n := min n (src.size - (i+4))
  return (8 * (i+4+n), storedCopy src n (i+4) out)

-- Each block consumes a header, and each Huffman token at least one bit:
-- remaining input bits bound the loops without imposing an output-size cap.
private def blocks (loose : Bool) (src : ByteArray) (memberStart : Nat) :
    Nat → Nat → ByteArray → Option (Nat × ByteArray)
  | 0, _, _ => none
  | fuel+1, p, out => do
    if loose && p + 3 > 8*src.size then return ((p+7)/8,out)
    let (tag, q) ← bits src p 3
    let (r, out') ← match tag >>> 1 with
      | 0 => stored loose src q out
      | 1 => do
        let (lit, dist) ← fixed
        codes loose src lit dist memberStart (8 * src.size - q + 1) q out
      | 2 => do
        let ((lit, dist), t) ← dynamic src q
        codes loose src lit dist memberStart (8 * src.size - t + 1) t out
      | _ => none
    if tag &&& 1 == 1 then return ((r+7) / 8, out')
    blocks loose src memberStart fuel r out'

private def crcEntry : Nat → UInt32 → UInt32
  | 0, x => x
  | n+1, x =>
    crcEntry n ((x >>> 1) ^^^ (if x &&& 1 == 1 then 0xedb88320 else 0))

private def crcTable : Array UInt32 :=
  Array.ofFn fun (i : Fin 256) => crcEntry 8 (UInt32.ofNat i.val)

private def crcLoop (src : ByteArray) : Nat → Nat → UInt32 → UInt32
  | 0, _, crc => crc ^^^ 0xffffffff
  | n+1, i, crc =>
    let k := ((crc ^^^ (octet src i).toUInt32) &&& 255).toNat
    crcLoop src n (i+1) ((crc >>> 8) ^^^ crcTable[k]!)

private def crc32 (src : ByteArray) (off len : Nat) : UInt32 :=
  crcLoop src len off 0xffffffff

private def le32 (src : ByteArray) (off : Nat) : UInt32 :=
  UInt32.ofNat (le16 src off ||| (le16 src (off+2) <<< 16))

private def afterNul (src : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i => if octet src i == 0 then some (i+1) else afterNul src n (i+1)

private def header (src : ByteArray) (p : Nat) : Option Nat := do
  guard (p + 10 ≤ src.size)
  guard (octet src p == 0x1f && octet src (p+1) == 0x8b && octet src (p+2) == 8)
  let flags := (octet src (p+3)).toNat
  guard (flags < 32)
  let mut q := p + 10
  if flags &&& 4 != 0 then
    guard (q + 2 ≤ src.size)
    q := q + 2 + le16 src q
    guard (q ≤ src.size)
  if flags &&& 8 != 0 then q ← afterNul src (src.size-q) q
  if flags &&& 16 != 0 then q ← afterNul src (src.size-q) q
  if flags &&& 2 != 0 then
    guard (q + 2 ≤ src.size)
    guard (crc32 src p (q-p) &&& 65535 == UInt32.ofNat (le16 src q))
    q := q + 2
  return q

private def skipPadding (src : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if octet src i == 0 then skipPadding src n (i+1) else i

-- Keep one packed output across members, but start a new history window and
-- checksum domain at each header. Zero padding between/after members is OK.
private def members (loose : Bool) (src : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, _ => none
  | fuel+1, p, out => do
    if loose && p+10 > src.size then return out
    let q ← header src p
    let start := out.size
    let (t, out') ← blocks loose src start (8 * (src.size-q) + 1) (8*q) out
    if loose && t+4 > src.size then return out'
    if loose && t+8 > src.size then
      guard (le32 src t == crc32 out' start (out'.size-start))
      return out'
    guard (t + 8 ≤ src.size)
    let size := out'.size - start
    guard (le32 src (t+4) == UInt32.ofNat size)
    guard (le32 src t == crc32 out' start size)
    if loose && !(octet src (t+8) == 31 && octet src (t+9) == 139) then return out'
    let next := skipPadding src (src.size-(t+8)) (t+8)
    if next == src.size then return out'
    members loose src fuel next out'

/-- Pass non-gzip bytes through; for gzip, return the concatenated payloads of
all members, or `none` on malformed/truncated input (including bad checksums). -/
def decode? (bs : List UInt8) : Option (List UInt8) :=
  match bs with
  | a :: b :: _ =>
    if a == 0x1f && b == 0x8b then do
      let src := bs.toByteArray
      let out ← members false src src.size 0 ByteArray.empty
      return out.data.toList
    else some bs
  | _ => some bs

/-- Decode gzip detected by its two magic bytes. A malformed gzip yields no
bytes; use `decode?` to distinguish that case from a valid empty payload. -/
def decode (bs : List UInt8) : List UInt8 := (decode? bs).getD []

-- A transparent reader stops after the last adjacent gzip member; trailing
-- non-gzip bytes are not part of the file. At physical EOF, return the bytes
-- already decoded. A complete trailer, when present, still has to match.
def readStream (bs : List UInt8) : List UInt8 :=
  match bs with
  | 31 :: 139 :: _ =>
    let src := bs.toByteArray
    match members true src src.size 0 ByteArray.empty with
    | some raw => raw.data.toList
    | none => []
  | _ => bs

theorem decode_plain (a b : UInt8) (rest : List UInt8)
    (h : (a == 0x1f && b == 0x8b) = false) :
    decode (a :: b :: rest) = a :: b :: rest := by
  simp [decode, decode?, h]

end Stk.Gzip
