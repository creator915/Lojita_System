import Std.Data.HashMap.Basic
namespace Ztool.LzCheck

private def table (poly : UInt64) : Array UInt64 := Id.run do
  let mut t := Array.mkEmpty 256
  for i in [:256] do
    let mut v := UInt64.ofNat i
    for _ in [:8] do v := (v >>> 1) ^^^ (if v &&& 1 == 1 then poly else 0)
    t := t.push v
  return t

private def table32 := table 0xedb88320
private def table64 := table 0xc96c5795d7870f42
private def checksum (t : Array UInt64) (mask : UInt64) (a : Array UInt8) : Nat :=
  let endVal : UInt64 := a.foldl (fun (v : UInt64) (b : UInt8) => (v >>> 8) ^^^ t[((v ^^^ b.toUInt64) &&& 255).toNat]!) mask
  (endVal ^^^ mask).toNat

def crc32 := checksum table32 0xffffffff
def crc64 := checksum table64 0xffffffffffffffff

-- SHA-256 words and round constants, RFC 6234 sections 5.1 and 6.
private def seed : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
  0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
private def kWords : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rotr (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))

private def shaBlock (state : Array UInt32) (data : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [:16] do
    let mut x : UInt32 := 0
    for j in [:4] do x := (x <<< 8) ||| data[off+4*i+j]!.toUInt32
    w := w.push x
  for i in [16:64] do
    let u := w[i-15]!
    let v := w[i-2]!
    w := w.push (w[i-16]! + (rotr u 7 ^^^ rotr u 18 ^^^ (u >>> 3)) +
                 w[i-7]! + (rotr v 17 ^^^ rotr v 19 ^^^ (v >>> 10)))
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [:64] do
    let t := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) +
             ((e &&& f) ^^^ ((~~~e) &&& g)) + kWords[i]! + w[i]!
    let y := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (b &&& c) ^^^ (a &&& c))
    h := g
    g := f
    f := e
    e := d + t
    d := c
    c := b
    b := a
    a := t + y
  return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
           state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

def sha256 (a : Array UInt8) : Array UInt8 := Id.run do
  let n := a.size
  let mut pad := (a.extract (n - n%64) n).push 128
  pad := pad ++ Array.replicate ((119 - n%64)%64) 0
  for i in [:8] do pad := pad.push (UInt8.ofNat ((8*n) >>> (8*(7-i))))
  let mut state := seed
  for i in [:n/64] do state := shaBlock state a (64*i)
  for i in [:pad.size/64] do state := shaBlock state pad (64*i)
  let mut digest := #[]
  for x in state do
    for i in [:4] do digest := digest.push (UInt8.ofNat (x.toNat >>> (8*(3-i))))
  return digest

end Ztool.LzCheck
