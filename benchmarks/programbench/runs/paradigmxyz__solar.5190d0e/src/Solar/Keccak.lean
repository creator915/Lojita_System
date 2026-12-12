import Solar.Types
namespace Solar.Keccak
open Solar.Types

-- Keccak-f[1600] uses 25 little-endian lanes, indexed by x + 5*y.
private def rotations : Array UInt64 := #[
   0,  1, 62, 28, 27,
  36, 44,  6, 55, 20,
   3, 10, 43, 25, 39,
  41, 45, 15, 21,  8,
  18,  2, 61, 56, 14
]

private def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

private def rotl (v n : UInt64) : UInt64 :=
  (v <<< n) ||| (v >>> (64 - n))

private def keccakRound (a : Array UInt64) (rc : UInt64) : Array UInt64 := Id.run do
  -- Theta: compute all column parities before mixing adjacent columns.
  let mut c : Array UInt64 := #[]
  for x in [0:5] do
    c := c.push (a.getD x 0 ^^^ a.getD (x+5) 0 ^^^ a.getD (x+10) 0 ^^^
      a.getD (x+15) 0 ^^^ a.getD (x+20) 0)
  let mut b : Array UInt64 := Array.replicate 25 0
  for x in [0:5] do
    let d := c.getD ((x+4)%5) 0 ^^^ rotl (c.getD ((x+1)%5) 0) 1
    for y in [0:5] do
      -- Rho and Pi: rotate the mixed lane and move it to (y, 2*x + 3*y).
      let i := x + 5*y
      let j := y + 5*((2*x + 3*y)%5)
      b := b.setIfInBounds j (rotl (a.getD i 0 ^^^ d) (rotations.getD i 0))
  -- Chi reads each row of b unchanged, so we can reuse a for the result.
  let mut out := a
  for row in [0:25:5] do
    for x in [0:5] do
      let u := b.getD (row + (x+1)%5) 0
      let v := b.getD (row + (x+2)%5) 0
      out := out.setIfInBounds (row+x) (b.getD (row+x) 0 ^^^ ((~~~u) &&& v))
  -- Iota
  return out.setIfInBounds 0 (out.getD 0 0 ^^^ rc)

private def permute (a : Array UInt64) : Array UInt64 :=
  roundConstants.foldl keccakRound a

private def xorByte (a : Array UInt64) (pos : Nat) (byte : UInt8) : Array UInt64 :=
  let i := pos / 8
  let bits := byte.toUInt64 <<< UInt64.ofNat (8 * (pos % 8))
  a.setIfInBounds i (a.getD i 0 ^^^ bits)

-- The 512-bit capacity leaves a rate of 1088 bits (136 bytes).
private def absorb (input : ByteArray) : Array UInt64 := Id.run do
  let mut a : Array UInt64 := Array.replicate 25 0
  let mut pos := 0
  for byte in input do
    a := xorByte a pos byte
    pos := pos + 1
    if pos == 136 then
      a := permute a
      pos := 0
  -- Ethereum uses Keccak's 0x01, not SHA3's 0x06. If pos = 135 the two
  -- padding bits share one byte; exact blocks get a fresh padding block.
  a := xorByte a pos 0x01
  a := xorByte a 135 0x80
  return permute a

-- The first four digest bytes are the low bytes of lane (0,0), low byte first.
def selector (sig : String) : String := Id.run do
  let mut lane := (absorb sig.toUTF8).getD 0 0
  let mut hex := ""
  for _ in [0:4] do
    let byte := lane.toUInt8.toNat
    hex := (hex.push (hexDigit (byte / 16))).push (hexDigit (byte % 16))
    lane := lane >>> 8
  return hex

end Solar.Keccak
