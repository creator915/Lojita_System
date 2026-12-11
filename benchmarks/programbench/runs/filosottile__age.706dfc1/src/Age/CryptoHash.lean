import Age.Types
namespace Age.CryptoHash

open Age.Types

-- FIPS 180-4, SHA-256. Each word operation wraps modulo 2^32.
private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def roundK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32-n))

@[inline] private def loadBE (buf : ByteArray) (i : Nat) : UInt32 :=
  (buf[i]!.toUInt32 <<< 24) ||| (buf[i+1]!.toUInt32 <<< 16) |||
  (buf[i+2]!.toUInt32 <<< 8) ||| buf[i+3]!.toUInt32

private def compress (s : State) (buf : ByteArray) (off : Nat) : State := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [0:16] do
    w := w.push (loadBE buf (off + 4*i))
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let σ0 := rr x 7 ^^^ rr x 18 ^^^ (x >>> 3)
    let σ1 := rr y 17 ^^^ rr y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + σ0 + w[i-7]! + σ1)
  let mut v := s
  for i in [0:64] do
    let sum1 := rr v.e 6 ^^^ rr v.e 11 ^^^ rr v.e 25
    let ch := v.g ^^^ (v.e &&& (v.f ^^^ v.g))
    let t1 := v.h + sum1 + ch + roundK[i]! + w[i]!
    let sum0 := rr v.a 2 ^^^ rr v.a 13 ^^^ rr v.a 22
    let maj := (v.a &&& v.b) ^^^ (v.c &&& (v.a ^^^ v.b))
    v := ⟨t1 + (sum0 + maj), v.a, v.b, v.c, v.d + t1, v.e, v.f, v.g⟩
  return ⟨s.a+v.a, s.b+v.b, s.c+v.c, s.d+v.d, s.e+v.e, s.f+v.f, s.g+v.g, s.h+v.h⟩

def sha256 (msg : Data) : Data := Id.run do
  let buf := msg.toByteArray
  let n := buf.size
  -- Make the trailer start at residue 56 mod 64, even when it needs another block.
  let zeros := (119 - n % 64) % 64
  let padded := buf.push 0x80 ++ ((List.replicate zeros 0 ++ toBE 8 (n*8)) : Data).toByteArray
  let mut s := initial
  for i in [0:padded.size/64] do
    s := compress s padded (64*i)
  return [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].flatMap (fun w => toBE 4 w.toNat)

def hmac (key msg : Data) : Data :=
  let k := if key.length > 64 then sha256 key else key
  let block := k ++ List.replicate (64 - k.length) 0
  let inner := sha256 (block.map (· ^^^ 0x36) ++ msg)
  sha256 (block.map (· ^^^ 0x5c) ++ inner)

-- RFC 5869 Extract(salt, IKM), then just T(1) (the requested L is HashLen).
def hkdf (keyMaterial salt info : Data) : Data :=
  hmac (hmac salt keyMaterial) (info ++ [1])

end Age.CryptoHash
