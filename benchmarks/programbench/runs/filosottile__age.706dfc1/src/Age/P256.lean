import Age.Types
namespace Age.P256
open Age.Types

def p : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
def b : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
def neg (a b' : Nat) := (a + p - (b'%p))%p
def pow (a e : Nat) : Nat := Id.run do
  let mut x := 1
  let mut q := a%p
  for i in [:256] do
    if e.testBit i then x := x*q%p
    q := q*q%p
  return x

structure J where
  x : Nat
  y : Nat
  z : Nat
  deriving Inhabited

def infinity : J := ⟨0,1,0⟩
def dbl (a : J) : J :=
  let zz := a.z*a.z%p
  let yy := a.y*a.y%p
  let m := (3 * neg a.x zz * (a.x+zz))%p
  let s := 4*a.x*yy%p
  let x := neg (m*m) (2*s)
  ⟨x, neg (m*neg s x) (8*yy*yy), 2*a.y*a.z%p⟩
def add (a b' : J) : J := Id.run do
  if a.z == 0 then return b'
  if b'.z == 0 then return a
  let u := a.x*b'.z*b'.z % p
  let v := b'.x*a.z*a.z % p
  let s := a.y*b'.z*b'.z*b'.z % p
  let t := b'.y*a.z*a.z*a.z % p
  let h := neg v u
  let r := neg t s
  if h == 0 then return if r == 0 then dbl a else infinity
  let h2 := h*h%p
  let h3 := h2*h%p
  let uh := u*h2%p
  let x := neg (r*r) (h3+2*uh)
  return ⟨x,neg (r*neg uh x) (s*h3),a.z*b'.z*h%p⟩
def mul (q : J) (k : Nat) : J := Id.run do
  let mut r := infinity
  for i in [:256] do
    r := dbl r
    if k.testBit (255-i) then r := add r q
  return r
def affine (a : J) : Nat × Nat :=
  let iz := pow a.z (p-2)
  let zz := iz*iz%p
  (a.x*zz%p,a.y*zz*iz%p)

def parse (key : Data) : Option J := do
  let h ← key.head?
  let x := natBE ((key.drop 1).take 32)
  if x >= p then none else
  let rhs := (neg (x*x*x) (3*x) + b)%p
  if key.length == 33 && (h == 2 || h == 3) then
    let y := pow rhs ((p+1)/4)
    if y*y%p != rhs then none else
    some ⟨x,(if y%2 == h.toNat%2 then y else neg 0 y),1⟩
  else if key.length == 65 && h == 4 then
    let y := natBE (key.drop 33)
    if y >= p || y*y%p != rhs then none else some ⟨x,y,1⟩
  else none

def encode (a : J) : Data :=
  let (x,y) := affine a
  4 :: (toBE 32 x ++ toBE 32 y)

def agreement (key entropy : Data) : Option (Data × Data × Data) := do
  let point ← parse key
  let k := (natBE entropy % (n-1)) + 1
  let enc := encode (mul ⟨gx,gy,1⟩ k)
  let sec := (affine (mul point k)).1
  return (enc, toBE 32 sec, encode point)

def check : Bool := (affine (mul ⟨gx,gy,1⟩ 2)).1 == 0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978

end Age.P256
