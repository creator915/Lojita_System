import Age.Types
namespace Age.Scrypt

open Age.Types

-- Words and additions in the Salsa core are native modulo-2^32 values.
private structure Block where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32
  deriving Inhabited

private structure Quarter where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

@[inline] private def rotl (x k : UInt32) : UInt32 :=
  (x <<< k) ||| (x >>> (32 - k))

@[inline] private def quarter (a b c d : UInt32) : Quarter :=
  let b := b ^^^ rotl (a + d) 7
  let c := c ^^^ rotl (b + a) 9
  let d := d ^^^ rotl (c + b) 13
  let a := a ^^^ rotl (d + c) 18
  ⟨a, b, c, d⟩

-- One column round, then one row round. Both permutations are static:
-- the quarter rounds need no array accesses or symbolic word indices.
@[inline] private def doubleRound (s : Block) : Block :=
  let c0 := quarter s.w0 s.w4 s.w8 s.w12
  let c1 := quarter s.w5 s.w9 s.w13 s.w1
  let c2 := quarter s.w10 s.w14 s.w2 s.w6
  let c3 := quarter s.w15 s.w3 s.w7 s.w11
  let r0 := quarter c0.a c1.d c2.c c3.b
  let r1 := quarter c1.a c2.d c3.c c0.b
  let r2 := quarter c2.a c3.d c0.c c1.b
  let r3 := quarter c3.a c0.d c1.c c2.b
  ⟨r0.a, r0.b, r0.c, r0.d, r1.d, r1.a, r1.b, r1.c,
   r2.c, r2.d, r2.a, r2.b, r3.b, r3.c, r3.d, r3.a⟩

@[inline] private def xorBlock (s t : Block) : Block :=
  ⟨s.w0 ^^^ t.w0, s.w1 ^^^ t.w1, s.w2 ^^^ t.w2, s.w3 ^^^ t.w3,
   s.w4 ^^^ t.w4, s.w5 ^^^ t.w5, s.w6 ^^^ t.w6, s.w7 ^^^ t.w7,
   s.w8 ^^^ t.w8, s.w9 ^^^ t.w9, s.w10 ^^^ t.w10, s.w11 ^^^ t.w11,
   s.w12 ^^^ t.w12, s.w13 ^^^ t.w13, s.w14 ^^^ t.w14, s.w15 ^^^ t.w15⟩

private def salsa8 (s : Block) : Block :=
  let t := doubleRound (doubleRound (doubleRound (doubleRound s)))
  ⟨s.w0 + t.w0, s.w1 + t.w1, s.w2 + t.w2, s.w3 + t.w3,
   s.w4 + t.w4, s.w5 + t.w5, s.w6 + t.w6, s.w7 + t.w7,
   s.w8 + t.w8, s.w9 + t.w9, s.w10 + t.w10, s.w11 + t.w11,
   s.w12 + t.w12, s.w13 + t.w13, s.w14 + t.w14, s.w15 + t.w15⟩

@[inline] private def readLE (buf : @& ByteArray) (i : Nat) (h : i+4 ≤ buf.size) : UInt32 :=
  (buf.get i (by omega)).toUInt32 |||
    ((buf.get (i+1) (by omega)).toUInt32 <<< 8) |||
    ((buf.get (i+2) (by omega)).toUInt32 <<< 16) |||
    ((buf.get (i+3) (by omega)).toUInt32 <<< 24)

private def readBlock (buf : @& ByteArray) (i : Nat) : Block :=
  if h : i+64 ≤ buf.size then
    ⟨readLE buf i (by omega), readLE buf (i+4) (by omega),
     readLE buf (i+8) (by omega), readLE buf (i+12) (by omega),
     readLE buf (i+16) (by omega), readLE buf (i+20) (by omega),
     readLE buf (i+24) (by omega), readLE buf (i+28) (by omega),
     readLE buf (i+32) (by omega), readLE buf (i+36) (by omega),
     readLE buf (i+40) (by omega), readLE buf (i+44) (by omega),
     readLE buf (i+48) (by omega), readLE buf (i+52) (by omega),
     readLE buf (i+56) (by omega), readLE buf (i+60) (by omega)⟩
  else default

@[inline] private def pushLE (acc : ByteArray) (w : UInt32) : ByteArray :=
  let acc := acc.push w.toUInt8
  let acc := acc.push (w >>> 8).toUInt8
  let acc := acc.push (w >>> 16).toUInt8
  acc.push (w >>> 24).toUInt8

private def pushBlock (acc : ByteArray) (s : @& Block) : ByteArray :=
  let acc := pushLE (pushLE (pushLE (pushLE acc s.w0) s.w1) s.w2) s.w3
  let acc := pushLE (pushLE (pushLE (pushLE acc s.w4) s.w5) s.w6) s.w7
  let acc := pushLE (pushLE (pushLE (pushLE acc s.w8) s.w9) s.w10) s.w11
  pushLE (pushLE (pushLE (pushLE acc s.w12) s.w13) s.w14) s.w15

private abbrev Row := Array Block

private def readRow (r : Nat) (buf : @& ByteArray) : Row := Id.run do
  let mut x : Row := Array.emptyWithCapacity (2*r)
  for k in [:2*r] do
    x := x.push (readBlock buf (64*k))
  return x

private def pushRow (v : ByteArray) (x : @& Row) : ByteArray :=
  x.foldl pushBlock v

-- Write even and odd Salsa results directly into the two halves of Y.
-- Taking the input by block lets the second ROMix pass fuse in XOR with V[j].
@[inline] private def blockMix (r : Nat) (input : Nat → Block) : Row := Id.run do
  let mut y : Row := Array.replicate (2*r) default
  let mut last := input (2*r-1)
  for k in [:r] do
    let even := salsa8 (xorBlock last (input (2*k)))
    let odd := salsa8 (xorBlock even (input (2*k+1)))
    y := (y.setIfInBounds k even).setIfInBounds (r+k) odd
    last := odd
  return y

-- V is a single pre-sized allocation of N * 128r bytes, written linearly.
-- Only the current and next working rows use arrays of word blocks.
private def fill (r : Nat) : Nat → ByteArray → Row → ByteArray × Row
  | 0, v, x => (v, x)
  | n+1, v, x =>
    let v := pushRow v x
    let y := blockMix r (fun i => x.getD i default)
    fill r n v y

private def rowIndex (mask : Nat) (last : Block) : Nat :=
  if mask ≤ 0xffffffff then last.w0.toNat &&& mask
  else natLE (pushBlock (ByteArray.emptyWithCapacity 64) last).data.toList &&& mask

private def revisit (r mask : Nat) (v : @& ByteArray) : Nat → Row → Row
  | 0, x => x
  | n+1, x =>
    let j := rowIndex mask (x.getD (2*r-1) default)
    let off := j * (128*r)
    let y := blockMix r fun i => xorBlock (x.getD i default) (readBlock v (off + 64*i))
    revisit r mask v n y

/-- ROMix on one 128*r-byte lane, with N = 2^logN. -/
def romix (r logN : Nat) (b : ByteArray) : ByteArray :=
  let n := (1 : Nat) <<< logN
  let len := 128*r
  let (v, x) := fill r n (ByteArray.emptyWithCapacity (n*len)) (readRow r b)
  pushRow (ByteArray.emptyWithCapacity len) (revisit r (n-1) v n x)

/-- RFC 7914, one lane, 32-byte key. The PRF is HMAC-SHA-256 (key first).
Both PBKDF2 invocations have iteration count one. Exposing r here also
allows testing the same mixing code with the small RFC known-answer vector. -/
def deriveWith (hmac : Data → Data → Data) (r : Nat) (pass salt : Data) (logN : Nat) : Data :=
  let b := (List.range (4*r)).flatMap (fun i => hmac pass (salt ++ toBE 4 (i+1)))
  let mixed := romix r logN b.toByteArray
  hmac pass (mixed.data.toList ++ [0, 0, 0, 1])

/-- age's scrypt KDF: N = 2^logN, r = 8, p = 1, dkLen = 32.
The caller validates the work factor and passes the complete, labelled salt. -/
def derive (c : CryptoOps) (pass salt : Data) (logN : Nat) : Data :=
  deriveWith c.hmac 8 pass salt logN

end Age.Scrypt
