import Age.Types
namespace Age.KeyEd
open Age.Types

private def iv : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

private def rounds : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

private def rotr (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64-n))

private def block (h : Array UInt64) (bs : Data) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := #[]
  let mut src := bs
  for _ in [:16] do
    w := w.push (natBE (src.take 8)).toUInt64
    src := src.drop 8
  for i in [16:80] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
    let s1 := rotr y 19 ^^^ rotr y 61 ^^^ (y >>> 6)
    w := w.push (w[i-16]! + s0 + w[i-7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut z := h[7]!
  for i in [:80] do
    let s1 := rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t := z + s1 + ch + rounds[i]! + w[i]!
    let s0 := rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    z := g
    g := f
    f := e
    e := d+t
    d := c
    c := b
    b := a
    a := t+s0+maj
  return #[h[0]!+a, h[1]!+b, h[2]!+c, h[3]!+d, h[4]!+e, h[5]!+f, h[6]!+g, h[7]!+z]

def sha512 (input : Data) : Data := Id.run do
  let n := input.length
  let mut bs := input ++ [128] ++ List.replicate ((239 - n % 128) % 128) 0 ++ toBE 16 (8*n)
  let mut h := iv
  for _ in [:bs.length / 128] do
    h := block h (bs.take 128)
    bs := bs.drop 128
  return h.toList.flatMap (fun u => toBE 8 u.toNat)

private def prime := 2^255 - 19
private def curveD := 37095705934669439343138083508754565189542113879843219016388785533085940283555
private def mul (a b : Nat) := a*b % prime

private structure Ext where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

private def add (u v : Ext) : Ext :=
  let a := mul (prime+u.y-u.x) (prime+v.y-v.x)
  let b := mul (u.y+u.x) (v.y+v.x)
  let c := mul (2*curveD) (mul u.t v.t)
  let d := mul (2*u.z) v.z
  let e := prime+b-a
  let f := prime+d-c
  let g := d+c
  let h := b+a
  ⟨mul e f, mul g h, mul f g, mul e h⟩

private def base : Ext :=
  let x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  let y := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  ⟨x,y,1,mul x y⟩

private def scalarBase (n : Nat) : Ext := Id.run do
  let mut r : Ext := ⟨0,1,1,0⟩
  let mut b := base
  for i in [:255] do
    if n.testBit i then r := add r b
    b := add b b
  return r

private def powField (z exp : Nat) : Nat := Id.run do
  let mut r := 1
  let mut b := z
  for i in [:255] do
    if exp.testBit i then r := mul r b
    b := mul b b
  return r

private def inv (z : Nat) : Nat := powField z (prime-2)

-- Edwards decompression requires (y² - 1) / (d y² + 1) to be a square.
-- Multiplying by the square of the denominator avoids an extra inversion.
def validPoint (enc : Data) : Bool :=
  if enc.length != 32 then false else
    let y := (natLE enc % 2^255) % prime
    let yy := mul y y
    let v := (mul curveD yy + 1) % prime
    let w := mul (prime+yy-1) v
    v != 0 && (w == 0 || powField w ((prime-1)/2) == 1)

def edPublic (seed : Data) : Data :=
  let n := natLE ((sha512 seed).take 32)
  let r := scalarBase (2^254 + ((n % (2^254)) / 8)*8)
  let iz := inv r.z
  toLE 32 (mul r.y iz ||| (((mul r.x iz) % 2) <<< 255))

end Age.KeyEd
