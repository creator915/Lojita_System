import Age.Types
namespace Age.CryptoAEAD

open Age.Types

-- RFC 8439 IETF variant: 32-bit block counter, 96-bit nonce.
private structure Row where
  x : UInt32
  y : UInt32
  z : UInt32
  w : UInt32

private structure State where
  a : Row
  b : Row
  c : Row
  d : Row

@[inline] private def add (u v : Row) : Row :=
  ⟨u.x+v.x, u.y+v.y, u.z+v.z, u.w+v.w⟩

@[inline] private def rotXor (x y n : UInt32) : UInt32 :=
  let v := x ^^^ y
  (v <<< n) ||| (v >>> (32-n))

@[inline] private def xr (u v : Row) (n : UInt32) : Row :=
  ⟨rotXor u.x v.x n, rotXor u.y v.y n, rotXor u.z v.z n, rotXor u.w v.w n⟩

-- Four independent quarter rounds, one per column.
private def quarter (v : State) : State :=
  let a := add v.a v.b
  let d := xr v.d a 16
  let c := add v.c d
  let b := xr v.b c 12
  let a := add a b
  let d := xr d a 8
  let c := add c d
  let b := xr b c 7
  ⟨a,b,c,d⟩

@[inline] private def perm1 (v : Row) : Row := ⟨v.y,v.z,v.w,v.x⟩
@[inline] private def perm2 (v : Row) : Row := ⟨v.z,v.w,v.x,v.y⟩
@[inline] private def perm3 (v : Row) : Row := ⟨v.w,v.x,v.y,v.z⟩

private def doubleRound (s : State) : State :=
  let t := quarter s
  let u := quarter ⟨t.a, perm1 t.b, perm2 t.c, perm3 t.d⟩
  ⟨u.a, perm3 u.b, perm2 u.c, perm1 u.d⟩

private def rounds : Nat → State → State
  | 0, s => s
  | n+1, s => rounds n (doubleRound s)

@[inline] private def wordLE (buf : ByteArray) (i : Nat) : UInt32 :=
  buf[i]!.toUInt32 ||| (buf[i+1]!.toUInt32 <<< 8) |||
    (buf[i+2]!.toUInt32 <<< 16) ||| (buf[i+3]!.toUInt32 <<< 24)

@[inline] private def rowLE (buf : ByteArray) (i : Nat) : Row :=
  ⟨wordLE buf i, wordLE buf (i+4), wordLE buf (i+8), wordLE buf (i+12)⟩

private def initial (key nonce : ByteArray) : State :=
  ⟨⟨0x61707865,0x3320646e,0x79622d32,0x6b206574⟩, rowLE key 0, rowLE key 16,
   ⟨0,wordLE nonce 0,wordLE nonce 4,wordLE nonce 8⟩⟩

private def block (base : State) (counter : UInt32) : State :=
  let s := {base with d := {base.d with x := counter}}
  let p := rounds 10 s
  ⟨add s.a p.a, add s.b p.b, add s.c p.c, add s.d p.d⟩

@[inline] private def emitWord (buf : ByteArray) (x : UInt32) : ByteArray :=
  (((buf.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

@[inline] private def emitRow (buf : ByteArray) (r : Row) : ByteArray :=
  emitWord (emitWord (emitWord (emitWord buf r.x) r.y) r.z) r.w

private def blockBytes (s : State) : ByteArray :=
  let b := emitRow (ByteArray.emptyWithCapacity 64) s.a
  emitRow (emitRow (emitRow b s.b) s.c) s.d

def chacha20Block (key nonce : Data) (counter : UInt32) : Data :=
  if key.length == 32 && nonce.length == 12 then
    (blockBytes (block (initial key.toByteArray nonce.toByteArray) counter)).data.toList
  else []

-- Only the first n bytes are part of the ciphertext (the rest may be a tag).
private def crypt (base : State) (input : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut output := ByteArray.emptyWithCapacity n
  for i in [0:(n+63)/64] do
    let off := 64*i
    let stream := blockBytes (block base (i+1).toUInt32)
    for j in [0:min 64 (n-off)] do
      output := output.push (input[off+j]! ^^^ stream[j]!)
  return output

-- A Poly1305 accumulator always holds a residue modulo 2^130-5.
private def p130 : Nat := (1 <<< 130) - 5
private def bit128 : Nat := 1 <<< 128

private structure PolyKey where
  r : Nat
  s : Nat

@[inline] private def natRow (v : Row) : Nat :=
  v.x.toNat ||| (v.y.toNat <<< 32) ||| (v.z.toNat <<< 64) ||| (v.w.toNat <<< 96)

private def polyKey (lo hi : Row) : PolyKey :=
  ⟨natRow lo &&& 0x0ffffffc0ffffffc0ffffffc0fffffff, natRow hi⟩

@[inline] private def polyStep (r h v : Nat) : Nat := ((h+v)*r) % p130

-- A short block uses a delimiter bit at 8*len in raw Poly1305. In AEAD,
-- the ciphertext is first zero-padded to a whole block, so the bit is at 128.
private def polyData (r : Nat) (buf : ByteArray) (n : Nat) (pad : Bool) : Nat := Id.run do
  let blocks := n/16
  let mut h := 0
  for i in [0:blocks] do
    h := polyStep r h (natRow (rowLE buf (16*i)) + bit128)
  let rem := n%16
  if rem != 0 then
    let off := blocks*16
    let mut last := 0
    for j in [0:rem] do
      last := (last <<< 8) + buf[off + (rem-1-j)]!.toNat
    h := polyStep r h (last + (if pad then bit128 else 1 <<< (8*rem)))
  return h

def poly1305 (oneTimeKey msg : Data) : Data :=
  if oneTimeKey.length != 32 then [] else
    let kb := oneTimeKey.toByteArray
    let key := polyKey (rowLE kb 0) (rowLE kb 16)
    let m := msg.toByteArray
    toLE 16 (polyData key.r m m.size false + key.s)

private def auth (base : State) (buf : ByteArray) (n : Nat) : Data :=
  let b := block base 0
  let pk := polyKey b.a b.b
  let h := polyData pk.r buf n true
  -- Empty AAD: final block is LE64(0) || LE64(n), plus Poly1305's top bit.
  toLE 16 (polyStep pk.r h (bit128 + (n <<< 64)) + pk.s)

-- Counter zero is reserved for the authenticator; never wrap the counter.
private def maxPayload : Nat := 64 * ((1 <<< 32) - 1)

def aeadEnc (key nonce plaintext : Data) : Data :=
  if key.length != 32 || nonce.length != 12 then [] else
    let pt := plaintext.toByteArray
    if pt.size > maxPayload then [] else
      let base := initial key.toByteArray nonce.toByteArray
      let ct := crypt base pt pt.size
      (ct ++ (auth base ct ct.size).toByteArray).data.toList

private def tagMatches (buf expected : ByteArray) (off : Nat) : Bool := Id.run do
  let mut diff : UInt8 := 0
  for i in [0:16] do
    diff := diff ||| (buf[off+i]! ^^^ expected[i]!)
  return diff == 0

def aeadDec (key nonce ciphertext : Data) : Option Data :=
  if key.length != 32 || nonce.length != 12 then none else
    let buf := ciphertext.toByteArray
    let n := buf.size - 16
    if buf.size < 16 || n > maxPayload then none else
      let base := initial key.toByteArray nonce.toByteArray
      if tagMatches buf (auth base buf n).toByteArray n then
        some (crypt base buf n).data.toList
      else none

end Age.CryptoAEAD
