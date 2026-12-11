import Age.Types
namespace Age.Keccak
open Age.Types

def rc : Array UInt64 := #[
  0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,
  0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,
  0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
  0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
  0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,
  0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]

def shifts : Array Nat := #[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
def rol (a : UInt64) (k : Nat) : UInt64 := (a <<< k.toUInt64) ||| (a >>> (64-k).toUInt64)
def step (a : Array UInt64) (constant : UInt64) : Array UInt64 := Id.run do
  let mut par := Array.replicate 5 (0 : UInt64)
  for x in [:5] do par := par.set! x (a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!)
  let mut b := Array.replicate 25 (0 : UInt64)
  for x in [:5] do
    let d := par[(x+4)%5]! ^^^ rol par[(x+1)%5]! 1
    for y in [:5] do
      let i := x+5*y
      b := b.set! (y+5*((2*x+3*y)%5)) (rol (a[i]! ^^^ d) shifts[i]!)
  let mut z := Array.replicate 25 (0 : UInt64)
  for y in [:5] do
    for x in [:5] do
      z := z.set! (x+5*y) (b[5*y+x]! ^^^ ((~~~ b[5*y+(x+1)%5]!) &&& b[5*y+(x+2)%5]!))
  return z.set! 0 (z[0]! ^^^ constant)

def permute (a : Array UInt64) : Array UInt64 := rc.foldl step a

def sponge (rate domain : Nat) (xs : Data) (n : Nat) : Data := Id.run do
  if rate == 0 || rate > 200 || rate % 8 != 0 then return []
  let a := xs.toArray
  let len := a.size + (rate - a.size % rate)
  let mut state := Array.replicate 25 (0 : UInt64)
  for i in [:len/rate] do
    for j in [:rate/8] do
      let mut w := 0
      for k in [:8] do
        let off := i*rate+j*8+k
        let v := (if off < a.size then a[off]! else if off == a.size then domain.toUInt8 else 0) ||| (if off == len-1 then 128 else 0)
        w := w ||| (v.toUInt64 <<< (8*k).toUInt64)
      state := state.set! j (state[j]! ^^^ w)
    state := permute state
  let mut ans := #[]
  for i in [:(n+rate-1)/rate] do
    if i != 0 then state := permute state
    for j in [:min rate (n-ans.size)] do ans := ans.push ((state[j/8]! >>> (8*(j%8)).toUInt64).toUInt8)
  return ans.toList

def shake128 := sponge 168 31
def shake256 := sponge 136 31
def hash256 (xs : Data) := sponge 136 6 xs 32
def hash512 (xs : Data) := sponge 72 6 xs 64

def check : Bool := natBE (hash256 []) == 0xa7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a &&
  natBE (shake128 [] 16) == 0x7f9c2ba4e88f827d616045507605853e

end Age.Keccak
