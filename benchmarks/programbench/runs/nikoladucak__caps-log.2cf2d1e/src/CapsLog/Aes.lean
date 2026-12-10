import Std.Tactic
namespace CapsLog.Aes

/- Forward AES-256 only. Words store columns, most significant byte in row 0.
   The S-box is FIPS 197 Table 4. Table indexing is not timing-hardened. -/
private def sbox : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

private abbrev B := List UInt8

private def pack (a b c d : UInt8) : UInt32 :=
  (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32

private def unpack (w : UInt32) : B :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def words : B → Array UInt32 → Array UInt32
  | a :: b :: c :: d :: rest, out => words rest (out.push (pack a b c d))
  | _, out => out

private def rot (x : UInt32) : UInt32 := (x <<< 8) ||| (x >>> 24)

private def sub (b : UInt8) : UInt8 := sbox.getD b.toNat 0

private def shiftSub (a b c d : UInt32) : UInt32 :=
  pack (sub ((a >>> 24).toUInt8)) (sub ((b >>> 16).toUInt8))
       (sub ((c >>> 8).toUInt8)) (sub d.toUInt8)

private def subWord (w : UInt32) : UInt32 := shiftSub w w w w

private def expand (key : B) : Array UInt32 := Id.run do
  let mut ks := words key (Array.mkEmpty 60)
  for i in [8:60] do
    let t := ks.getD (i-1) 0
    let t' := if i % 8 == 0 then
                subWord (rot t) ^^^ ((1 : UInt32) <<< (24 + i / 8 - 1).toUInt32)
              else if i % 8 == 4 then subWord t else t
    ks := ks.push (ks.getD (i-8) 0 ^^^ t')
  return ks

private structure Block where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

private def readBlock (x : B) : Block :=
  let w := words x #[]
  ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0, w.getD 3 0⟩

private def Block.bytes (x : Block) : B := unpack x.a ++ unpack x.b ++ unpack x.c ++ unpack x.d

private def addKey (ks : Array UInt32) (i : Nat) (x : Block) : Block :=
  ⟨x.a ^^^ ks.getD i 0, x.b ^^^ ks.getD (i+1) 0,
   x.c ^^^ ks.getD (i+2) 0, x.d ^^^ ks.getD (i+3) 0⟩

private def shifted (x : Block) : Block :=
  ⟨shiftSub x.a x.b x.c x.d, shiftSub x.b x.c x.d x.a,
   shiftSub x.c x.d x.a x.b, shiftSub x.d x.a x.b x.c⟩

/- MixColumns: in each lane, w_i xor (sum of four lanes) xor
   xtime(w_i xor w_{i+1}). Multiply the four carry bits by 1b independently. -/
private def mix (w : UInt32) : UInt32 :=
  let p := w ^^^ rot w
  let all := p ^^^ rot (rot p)
  let twice := ((p &&& 0x7f7f7f7f) <<< 1) ^^^ (((p &&& 0x80808080) >>> 7) * 0x1b)
  w ^^^ all ^^^ twice

private def cipher (ks : Array UInt32) (x : Block) : Block := Id.run do
  let mut st := addKey ks 0 x
  for r in [1:14] do
    let y := shifted st
    st := addKey ks (r*4) ⟨mix y.a, mix y.b, mix y.c, mix y.d⟩
  return addKey ks 56 (shifted st)

/-- One FIPS 197 block. Refuses non-AES-256 keys and non-block inputs. -/
def block256 (key input : List UInt8) : Option (List UInt8) :=
  if key.length == 32 && input.length == 16 then
    some (cipher (expand key) (readBlock input)).bytes
  else none

/- Increment the full unsigned 128-bit initial counter, big endian, modulo 2^128. -/
private def next (x : Block) : Block :=
  let d := x.d + 1
  if d != 0 then { x with d } else
  let c := x.c + 1
  if c != 0 then { x with c, d } else
  let b := x.b + 1
  if b != 0 then { x with b, c, d } else ⟨x.a + 1, b, c, d⟩

private def xorPrefix : B → B → B → B × B
  | k :: ks, x :: xs, out => xorPrefix ks xs ((x ^^^ k) :: out)
  | _, xs, out => (xs, out)

private def cryptBlocks (ks : Array UInt32) : Nat → Block → B → B → B
  | 0, _, _, out => out.reverse
  | n+1, ctr, input, out =>
    let (rest, out') := xorPrefix (cipher ks ctr).bytes input out
    cryptBlocks ks n (next ctr) rest out'

/-- SP 800-38A CTR (same transform in either direction). This is a primitive,
    not the authenticated storage API. No key/counter reuse. -/
def ctr256 (key iv input : List UInt8) : Option (List UInt8) :=
  if key.length == 32 && iv.length == 16 then
    some (cryptBlocks (expand key) ((input.length + 15) / 16) (readBlock iv) input [])
  else none

end CapsLog.Aes
