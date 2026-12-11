import Seven.Types
import LojitaCtx.Posix.Types
namespace Seven.HashCore
open Seven.Types LojitaCtx.Posix

def read32LE (x : Array UInt8) (p : Nat) : UInt32 :=
  x[p]!.toUInt32 ||| (x[p+1]!.toUInt32 <<< 8) |||
  (x[p+2]!.toUInt32 <<< 16) ||| (x[p+3]!.toUInt32 <<< 24)

def read32BE (x : Array UInt8) (p : Nat) : UInt32 :=
  (x[p]!.toUInt32 <<< 24) ||| (x[p+1]!.toUInt32 <<< 16) |||
  (x[p+2]!.toUInt32 <<< 8) ||| x[p+3]!.toUInt32

def read64LE (x : Array UInt8) (p : Nat) : UInt64 :=
  (read32LE x p).toUInt64 ||| ((read32LE x (p+4)).toUInt64 <<< 32)

def read64BE (x : Array UInt8) (p : Nat) : UInt64 :=
  ((read32BE x p).toUInt64 <<< 32) ||| (read32BE x (p+4)).toUInt64

def bytes32LE (n : UInt32) : Bytes :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

def bytes32BE (n : UInt32) : Bytes :=
  [(n >>> 24).toUInt8, (n >>> 16).toUInt8, (n >>> 8).toUInt8, n.toUInt8]

def bytes64LE (n : UInt64) : Bytes :=
  bytes32LE n.toUInt32 ++ bytes32LE (n >>> 32).toUInt32

def bytes64BE (n : UInt64) : Bytes :=
  bytes32BE (n >>> 32).toUInt32 ++ bytes32BE n.toUInt32

def rol32 (x n : UInt32) := (x <<< n) ||| (x >>> (32-n))
def ror32 (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))
def rol64 (x n : UInt64) := (x <<< n) ||| (x >>> (64-n))
def ror64 (x n : UInt64) := (x >>> n) ||| (x <<< (64-n))

-- Append the terminator and the bit length, giving a whole number of blocks.
def padMD (x : Array UInt8) (block lenWidth : Nat) (little : Bool) : Array UInt8 := Id.run do
  let n := (block - ((x.size+1+lenWidth) % block)) % block
  let mut out := (x.push 0x80) ++ Array.replicate n 0
  let bits := x.size * 8
  for i in [:lenWidth] do
    let j := if little then i else lenWidth-1-i
    out := out.push ((bits >>> (8*j)).toUInt8)
  return out

def crc32Table : Array UInt32 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun a _ => (a >>> 1) ^^^ (if a &&& 1 == 0 then 0 else 0xedb88320)) n.toUInt32

def crc64Table : Array UInt64 := (Array.range 256).map fun n =>
  (List.range 8).foldl (fun a _ => (a >>> 1) ^^^ (if a &&& 1 == 0 then 0 else 0xc96c5795d7870f42)) n.toUInt64

def crc32Word (x : Array UInt8) : UInt32 :=
  ~~~(x.foldl (fun (c : UInt32) y => (c >>> 8) ^^^ crc32Table[(c.toUInt8 ^^^ y).toNat]!) 0xffffffff)

def crc64Word (x : Array UInt8) : UInt64 :=
  ~~~(x.foldl (fun (c : UInt64) y => (c >>> 8) ^^^ crc64Table[(c.toUInt8 ^^^ y).toNat]!) 0xffffffffffffffff)

def xxP1 : UInt64 := 0x9e3779b185ebca87
def xxP2 : UInt64 := 0xc2b2ae3d27d4eb4f
def xxP3 : UInt64 := 0x165667b19e3779f9
def xxP4 : UInt64 := 0x85ebca77c2b2ae63
def xxP5 : UInt64 := 0x27d4eb2f165667c5

def xxStep (acc x : UInt64) := rol64 (acc + x * xxP2) 31 * xxP1
def xxMerge (acc x : UInt64) := (acc ^^^ xxStep 0 x) * xxP1 + xxP4

def xxh64Word (x : Array UInt8) (seed : UInt64 := 0) : UInt64 := Id.run do
  let stripes := x.size / 32
  let mut h := seed + xxP5
  if stripes > 0 then
    let mut v1 := seed + xxP1 + xxP2
    let mut v2 := seed + xxP2
    let mut v3 := seed
    let mut v4 := seed - xxP1
    for i in [:stripes] do
      let p := 32*i
      v1 := xxStep v1 (read64LE x p)
      v2 := xxStep v2 (read64LE x (p+8))
      v3 := xxStep v3 (read64LE x (p+16))
      v4 := xxStep v4 (read64LE x (p+24))
    h := rol64 v1 1 + rol64 v2 7 + rol64 v3 12 + rol64 v4 18
    h := xxMerge (xxMerge (xxMerge (xxMerge h v1) v2) v3) v4
  h := h + x.size.toUInt64
  let mut p := stripes * 32
  for _ in [:(x.size-p)/8] do
    h := rol64 (h ^^^ xxStep 0 (read64LE x p)) 27 * xxP1 + xxP4
    p := p+8
  if p+4 <= x.size then
    h := rol64 (h ^^^ (read32LE x p).toUInt64 * xxP1) 23 * xxP2 + xxP3
    p := p+4
  for i in [p:x.size] do
    h := rol64 (h ^^^ x[i]!.toUInt64 * xxP5) 11 * xxP1
  h := (h ^^^ (h >>> 33)) * xxP2
  h := (h ^^^ (h >>> 29)) * xxP3
  return h ^^^ (h >>> 32)

def md5K : Array UInt32 :=
  #[0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

def md5S : Array UInt32 := #[7,12,17,22,5,9,14,20,4,11,16,23,6,10,15,21]

def md5 (src : Array UInt8) : Bytes := Id.run do
  let x := padMD src 64 8 true
  let mut a0 : UInt32 := 0x67452301
  let mut b0 : UInt32 := 0xefcdab89
  let mut c0 : UInt32 := 0x98badcfe
  let mut d0 : UInt32 := 0x10325476
  for block in [:x.size/64] do
    let off := 64*block
    let w := (Array.range 16).map fun j => read32LE x (off + 4*j)
    let mut a := a0
    let mut b := b0
    let mut c := c0
    let mut d := d0
    for i in [:64] do
      let q := i/16
      let (f,g) := match q with
        | 0 => ((b &&& c) ||| ((~~~b) &&& d), i)
        | 1 => ((d &&& b) ||| ((~~~d) &&& c), (i*5+1)%16)
        | 2 => (b ^^^ c ^^^ d, (i*3+5)%16)
        | _ => (c ^^^ (b ||| (~~~d)), (i*7)%16)
      let v := b + rol32 (a + f + md5K[i]! + w[g]!) md5S[q*4+i%4]!
      a := d
      d := c
      c := b
      b := v
    a0 := a0+a
    b0 := b0+b
    c0 := c0+c
    d0 := d0+d
  return [a0,b0,c0,d0].flatMap bytes32LE

def sha1 (src : Array UInt8) : Bytes := Id.run do
  let x := padMD src 64 8 false
  let mut st : Array UInt32 := #[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]
  for block in [:x.size/64] do
    let off := 64*block
    let mut w := (Array.range 16).map fun j => read32BE x (off + 4*j)
    for i in [16:80] do
      w := w.push (rol32 (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
    let mut a := st[0]!
    let mut b := st[1]!
    let mut c := st[2]!
    let mut d := st[3]!
    let mut e := st[4]!
    for i in [:80] do
      let (f,k) : UInt32 × UInt32 := match i/20 with
        | 0 => ((b &&& c) ||| ((~~~b) &&& d), 0x5a827999)
        | 1 => (b ^^^ c ^^^ d, 0x6ed9eba1)
        | 2 => ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
        | _ => (b ^^^ c ^^^ d, 0xca62c1d6)
      let v := rol32 a 5 + f + e + k + w[i]!
      e := d
      d := c
      c := rol32 b 30
      b := a
      a := v
    st := #[st[0]! + a, st[1]! + b, st[2]! + c, st[3]! + d, st[4]! + e]
  return st.toList.flatMap bytes32BE

def k256 : Array UInt32 :=
  #[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def iv256 : Array UInt32 :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
def iv224 : Array UInt32 :=
  #[0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4]

def sha256 (src : Array UInt8) (is224 : Bool := false) : Bytes := Id.run do
  let x := padMD src 64 8 false
  let mut st := if is224 then iv224 else iv256
  for block in [:x.size/64] do
    let off := 64*block
    let mut w := (Array.range 16).map fun j => read32BE x (off + 4*j)
    for i in [16:64] do
      let u := w[i-15]!
      let v := w[i-2]!
      let s0 := ror32 u 7 ^^^ ror32 u 18 ^^^ (u >>> 3)
      let s1 := ror32 v 17 ^^^ ror32 v 19 ^^^ (v >>> 10)
      w := w.push (w[i-16]! + s0 + w[i-7]! + s1)
    let mut a := st[0]!
    let mut b := st[1]!
    let mut c := st[2]!
    let mut d := st[3]!
    let mut e := st[4]!
    let mut f := st[5]!
    let mut g := st[6]!
    let mut h := st[7]!
    for i in [:64] do
      let s1 := ror32 e 6 ^^^ ror32 e 11 ^^^ ror32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + k256[i]! + w[i]!
      let s0 := ror32 a 2 ^^^ ror32 a 13 ^^^ ror32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + s0 + maj
    st := #[st[0]!+a,st[1]!+b,st[2]!+c,st[3]!+d,st[4]!+e,st[5]!+f,st[6]!+g,st[7]!+h]
  return (st.toList.take (if is224 then 7 else 8)).flatMap bytes32BE

end Seven.HashCore
