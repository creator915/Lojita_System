import Age.Types
namespace Age.SshLegacyMD5
open Age.Types

-- RFC 1321, for *reading* the historical PEM encryption format only.
private structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

private def init : State := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476⟩

-- floor(2^32 * abs(sin(i+1))), with angles in radians.
private def constants : Array UInt32 := #[
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

private def shifts : Array UInt32 := #[7,12,17,22, 5,9,14,20, 4,11,16,23, 6,10,15,21]

private def compress (old : State) (block : Data) : State := Id.run do
  let mut w := #[]
  let mut buf := block
  for _ in [0:16] do
    w := w.push (natLE (buf.take 4)).toUInt32
    buf := buf.drop 4
  let mut v := old
  for i in [0:64] do
    let (f, g) := if i < 16 then ((v.b &&& v.c) ||| (~~~v.b &&& v.d), i)
      else if i < 32 then ((v.b &&& v.d) ||| (v.c &&& ~~~v.d), (5*i+1)%16)
      else if i < 48 then (v.b ^^^ v.c ^^^ v.d, (3*i+5)%16)
      else (v.c ^^^ (v.b ||| ~~~v.d), 7*i%16)
    let x := v.a + f + w.getD g 0 + constants.getD i 0
    let s := shifts.getD (4*(i/16)+i%4) 0
    v := ⟨v.d, v.b + ((x <<< s) ||| (x >>> (32-s))), v.b, v.c⟩
  return ⟨old.a+v.a, old.b+v.b, old.c+v.c, old.d+v.d⟩

def md5 (d : Data) : Data := Id.run do
  let len := d.length
  let zeros := (119-len%64)%64
  let mut buf := d ++ [0x80] ++ List.replicate zeros 0 ++ toLE 8 (len*8)
  let mut v := init
  for _ in [0:(len+9+zeros)/64] do
    v := compress v (buf.take 64)
    buf := buf.drop 64
  return toLE 4 v.a.toNat ++ toLE 4 v.b.toNat ++ toLE 4 v.c.toNat ++ toLE 4 v.d.toNat

end Age.SshLegacyMD5
