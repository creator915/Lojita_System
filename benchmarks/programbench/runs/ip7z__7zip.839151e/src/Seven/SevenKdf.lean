import Seven.HashCore
import Seven.Types
import LojitaCtx.Posix.Types
namespace Seven.SevenKdf
open LojitaCtx.Posix Seven.Types Seven.HashCore

def passwordLE (s : String) : Bytes := s.toList.flatMap fun c =>
  let n := c.toNat
  if n < 0x10000 then le 2 n else
    let v := n - 0x10000
    le 2 (0xd800 + (v >>> 10)) ++ le 2 (0xdc00 + (v &&& 0x3ff))

structure Chain where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def initial : Chain :=
  ⟨iv256[0]!, iv256[1]!, iv256[2]!, iv256[3]!, iv256[4]!, iv256[5]!, iv256[6]!, iv256[7]!⟩

def Chain.digest (s : Chain) : Bytes :=
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap bytes32BE

-- Consume exactly one 64-byte block. Only the SHA chaining words escape.
def compress (s : Chain) (buf : Array UInt8) (off : Nat) : Chain := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 64
  for i in [:16] do w := w.push (read32BE buf (off+4*i))
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := ror32 x 7 ^^^ ror32 x 18 ^^^ (x >>> 3)
    let s1 := ror32 y 17 ^^^ ror32 y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + s0 + w[i-7]! + s1)
  let mut a := s.a
  let mut b := s.b
  let mut c := s.c
  let mut d := s.d
  let mut e := s.e
  let mut f := s.f
  let mut g := s.g
  let mut h := s.h
  for i in [:64] do
    let u := ror32 e 6 ^^^ ror32 e 11 ^^^ ror32 e 25
    let v := ror32 a 2 ^^^ ror32 a 13 ^^^ ror32 a 22
    let t := h + u + (g ^^^ (e &&& (f ^^^ g))) + k256[i]! + w[i]!
    let z := (a &&& b) ||| (c &&& (a ||| b))
    h := g
    g := f
    f := e
    e := d+t
    d := c
    c := b
    b := a
    a := t+v+z
  return ⟨s.a+a,s.b+b,s.c+c,s.d+d,s.e+e,s.f+f,s.g+g,s.h+h⟩

-- 64 records are always a whole number of SHA-256 blocks, regardless of
-- password and salt lengths. Reuse a bounded batch, updating its counters.
-- Archive-controlled work factors are checked before entering either loop.
def derive (power : Nat) (salt : Bytes) (password : String) : Except String Bytes := do
  let fixed := salt ++ passwordLE password
  if power == 63 then return ((fixed.take 32) ++ List.replicate 32 0).take 32
  if power > 24 then throw "Unsupported 7zAES cycle count"
  let count := 1 <<< power
  if count < 64 then
    let stream := (List.range count).flatMap fun i => fixed ++ le 8 i
    return sha256 stream.toArray
  let rlen := fixed.length+8
  let mut batch := ((List.range 64).flatMap fun i => fixed ++ le 8 i).toArray
  let mut s := initial
  for group in [:count/64] do
    if group != 0 then
      let hi := (group*64).toUInt32
      for j in [:64] do
        let p := rlen*(j+1)-8
        batch := batch.set! p ((hi ||| j.toUInt32).toUInt8)
        batch := batch.set! (p+1) ((hi >>> 8).toUInt8)
        batch := batch.set! (p+2) ((hi >>> 16).toUInt8)
    for block in [:rlen] do
      s := compress s batch (64*block)
  let last := [0x80] ++ List.replicate 55 0 ++ bytes64BE ((count*rlen*8).toUInt64)
  return (compress s last.toArray 0).digest

end Seven.SevenKdf
