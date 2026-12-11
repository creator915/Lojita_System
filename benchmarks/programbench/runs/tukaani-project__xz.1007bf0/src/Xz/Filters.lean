import Xz.Types
namespace Xz.Filters

open Xz.Types

-- Whole-byte serialization; the CRCs use little endian, SHA-256 uses big endian.
private def octets (x : UInt64) (n : Nat) (be : Bool) : Data :=
  ByteArray.mk <| Array.ofFn fun (i : Fin n) =>
    let j := if be then n - 1 - i.val else i.val
    (x >>> (j * 8).toUInt64).toUInt8

private def crcTable (poly : UInt64) : Array UInt64 :=
  Array.ofFn fun (i : Fin 256) => Id.run do
    let mut c := i.val.toUInt64
    for _ in [:8] do
      c := (c >>> 1) ^^^ (if (c &&& 1) == 0 then 0 else poly)
    return c

private def table32 := crcTable 0xedb88320
private def table64 := crcTable 0xc96c5795d7870f42

private def crcValue (t : Array UInt64) (mask : UInt64) (input : Data) : UInt64 :=
  mask ^^^ (Id.run do
    let mut c := mask
    for i in [:input.size] do
      c := (c >>> 8) ^^^ t[(c.toUInt8 ^^^ input[i]!).toNat]!
    return c)

def crc32 (input : Data) : Data := octets (crcValue table32 0xffffffff input) 4 false

private def read32 (a : Data) (i : Nat) (be : Bool) : UInt32 :=
  let b0 := (byteOrZero a i).toUInt32
  let b1 := (byteOrZero a (i+1)).toUInt32
  let b2 := (byteOrZero a (i+2)).toUInt32
  let b3 := (byteOrZero a (i+3)).toUInt32
  if be then (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
  else (b3 <<< 24) ||| (b2 <<< 16) ||| (b1 <<< 8) ||| b0

-- Round constants of FIPS 180-4, section 4.2.2.
private def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

private structure Regs where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def shaIV : Regs :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def block256 (input : Data) (pos : Nat) (s : Regs) : Regs := Id.run do
  let mut w : Array UInt32 := Array.replicate 16 0
  let mut r := s
  for j in [:64] do
    let word := if j < 16 then read32 input (pos + 4*j) true else
      -- The sixteen previous schedule words are kept in a ring.
      let x := w.getD ((j-15)%16) 0
      let y := w.getD ((j-2)%16) 0
      w.getD (j%16) 0 + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) +
        w.getD ((j-7)%16) 0 + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10))
    w := w.setIfInBounds (j%16) word
    let choice := r.g ^^^ (r.e &&& (r.f ^^^ r.g))
    let majority := (r.a &&& r.b) ||| (r.c &&& (r.a ||| r.b))
    let t := r.h + (rotr r.e 6 ^^^ rotr r.e 11 ^^^ rotr r.e 25) +
             choice + shaK.getD j 0 + word
    let u := (rotr r.a 2 ^^^ rotr r.a 13 ^^^ rotr r.a 22) + majority
    r := ⟨t+u, r.a, r.b, r.c, r.d+t, r.e, r.f, r.g⟩
  return ⟨s.a+r.a, s.b+r.b, s.c+r.c, s.d+r.d,
          s.e+r.e, s.f+r.f, s.g+r.g, s.h+r.h⟩

private def sha256 (input : Data) : Data := Id.run do
  let blocks := input.size / 64
  let mut s := shaIV
  for j in [:blocks] do
    s := block256 input (64*j) s
  -- Pad only the final one or two blocks, not a copy of the whole message.
  let rem := input.size % 64
  let tail := (input.extract (64*blocks) input.size).push 0x80 ++
    ByteArray.mk (Array.replicate ((119-rem)%64) 0) ++ octets (input.size.toUInt64 * 8) 8 true
  for j in [:tail.size / 64] do
    s := block256 tail (64*j) s
  return #[s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].foldl (init := ByteArray.empty) fun out word =>
    out ++ octets word.toUInt64 4 true

-- The caller checks for unsupported IDs before requesting their bytes.
def checkBytes (id : Nat) (input : Data) : Data :=
  match id with
  | 1 => crc32 input
  | 4 => octets (crcValue table64 0xffffffffffffffff input) 8 false
  | 10 => sha256 input
  | _ => ByteArray.empty

private def delta (encode : Bool) (dist : Nat) (input : Data) : Data := Id.run do
  let mut a := input
  -- In reverse order the reference is still plaintext when encoding.
  -- In forward order the reference is already plaintext when decoding.
  for j in [:input.size - dist] do
    let i := if encode then input.size - 1 - j else dist + j
    let x := byteOrZero a i
    let ref := byteOrZero a (i-dist)
    a := putByte a i (if encode then x - ref else x + ref)
  return a

private def write32 (a : Data) (i : Nat) (be : Bool) (v : UInt32) : Data :=
  let b0 := v.toUInt8
  let b1 := (v >>> 8).toUInt8
  let b2 := (v >>> 16).toUInt8
  let b3 := (v >>> 24).toUInt8
  if be then
    putByte (putByte (putByte (putByte a i b3) (i+1) b2) (i+2) b1) (i+3) b0
  else
    putByte (putByte (putByte (putByte a i b0) (i+1) b1) (i+2) b2) (i+3) b3

private def relocate (encode : Bool) (operand pc : UInt32) : UInt32 :=
  if encode then operand + pc else operand - pc

-- Convert whole aligned instruction words; an incomplete final word is literal.
private def mapWords (be : Bool) (start : UInt32)
    (instruction : UInt32 → UInt32 → UInt32) (input : Data) : Data := Id.run do
  let mut a := input
  for j in [:input.size / 4] do
    let i := j * 4
    let w := read32 a i be
    let v := instruction (start + i.toUInt32) w
    if v != w then a := write32 a i be v
  return a

private def armWord (encode : Bool) (pc w : UInt32) : UInt32 :=
  if w >>> 24 != 0xeb then w else
    (0xeb000000 : UInt32) ||| (relocate encode w ((pc + 8) >>> 2) &&& 0xffffff)

private def powerpcWord (encode : Bool) (pc w : UInt32) : UInt32 :=
  if (w &&& 0xfc000003) != 0x48000001 then w else
    (0x48000001 : UInt32) ||| (relocate encode (w &&& 0x03fffffc) pc &&& 0x03fffffc)

private def sparcWord (encode : Bool) (pc w : UInt32) : UInt32 :=
  if w >>> 22 != 0x100 && w >>> 22 != 0x1ff then w else
    let disp := relocate encode w (pc >>> 2) &&& 0x7fffff
    let upper : UInt32 := if disp &&& 0x400000 == 0 then 0x40000000 else 0x7f800000
    upper ||| disp

private def arm64Word (encode : Bool) (pc w : UInt32) : UInt32 :=
  if w >>> 26 == 0x25 then
    (0x94000000 : UInt32) ||| (relocate encode w (pc >>> 2) &&& 0x03ffffff)
  else if (w &&& 0x9f000000) == 0x90000000 then
    -- ADRP splits the page displacement between immhi and immlo.
    let page := ((w >>> 5 &&& 0x7ffff) <<< 2) ||| (w >>> 29 &&& 3)
    if page >= 0x20000 && page < 0x1e0000 then w else
      let short := relocate encode page (pc >>> 12) &&& 0x3ffff
      let ext := if short &&& 0x20000 == 0 then short else short ||| 0x1c0000
      (w &&& (0x9f00001f : UInt32)) ||| ((ext &&& 3) <<< 29) ||| ((ext >>> 2) <<< 5)
  else w

private def armThumb (encode complete : Bool) (start : UInt32) (input : Data) : Data := Id.run do
  let mut a := input
  let mut i := 0
  for _ in [:input.size / 2] do
    if i + 4 > input.size then break
    let w := read32 a i false
    if (w &&& 0xf800f800) == 0xf800f000 then
      let halfwords := ((w &&& (0x7ff : UInt32)) <<< 11) ||| ((w >>> 16) &&& (0x7ff : UInt32))
      let y := relocate encode halfwords ((start + i.toUInt32 + 4) >>> 1)
      a := write32 a i false ((0xf800f000 : UInt32) ||| ((y >>> 11) &&& (0x7ff : UInt32)) ||| ((y &&& (0x7ff : UInt32)) <<< 16))
      i := i + 4
    else i := i + 2
  return if complete then a else a.extract 0 i

private def branchSlot (template slot : Nat) : Bool :=
  match template / 2 with
  | 8 | 12 | 14 => slot == 2     -- MIB, MMB, MFB
  | 9 => slot != 0                -- MBB
  | 11 => true                    -- BBB
  | _ => false

private def iaSlot (encode : Bool) (pc : UInt32) (a : Data) (base slot : Nat) : Data := Id.run do
  -- Slot s occupies bits 5+41*s through 45+41*s, in little-endian order.
  let i := base + slot*5
  let sh := (5+slot).toUInt64
  let mut window : UInt64 := 0
  for k in [:6] do
    window := window ||| ((byteOrZero a (i+k)).toUInt64 <<< (8*k).toUInt64)
  let op := window >>> sh
  if ((op >>> 37) &&& 15) != 5 || ((op >>> 9) &&& 7) != 0 then return a
  let imm : UInt64 := ((op >>> 13) &&& (0xfffff : UInt64)) ||| ((op >>> 16) &&& 0x100000)
  let dst := (relocate encode imm.toUInt32 (pc >>> 4)).toUInt64
  let fieldMask : UInt64 := (((0xfffff : UInt64) <<< 13) ||| ((1 : UInt64) <<< 36)) <<< sh
  let fields : UInt64 := (((dst &&& (0xfffff : UInt64)) <<< 13) ||| ((dst &&& (0x100000 : UInt64)) <<< 16)) <<< sh
  let bits := (window &&& (~~~fieldMask)) ||| fields
  let mut result := a
  for k in [:6] do
    result := putByte result (i+k) ((bits >>> (8*k).toUInt64).toUInt8)
  return result

private def ia64 (encode : Bool) (start : UInt32) (input : Data) : Data := Id.run do
  let mut a := input
  for j in [:input.size / 16] do
    let i := 16*j
    let template := (byteOrZero a i).toNat % 32
    for s in [:3] do
      if branchSlot template s then a := iaSlot encode (start + i.toUInt32) a i s
  return a

private def extensionByte (v : UInt8) : Bool := v == 0 || v == 255

-- A skipped opcode in the previous three bytes can have its high operand
-- byte inside this operand. Keep that byte outside {00,ff} in both directions.
private def x86Operand (encode : Bool) (pc src : UInt32) (recent : Nat) : Option UInt32 := do
  if !extensionByte (src >>> 24).toUInt8 then none else
    let dst := relocate encode src pc
    let adjusted ← if recent == 0 then some dst else do
      let shift : UInt32 ← match recent with
        | 1 => some 16  -- the protected byte is operand byte 2
        | 2 => some 8
        | 4 => some 0
        | _ => none     -- multiple intersecting operands
      if extensionByte (src >>> shift).toUInt8 then none
      else if extensionByte (dst >>> shift).toUInt8 then
        let lowMask := ((1 : UInt32) <<< (shift + 8)) - 1
        -- After complementing the affected suffix and applying the bias again,
        -- that suffix is precisely the complement of the source suffix.
        some (relocate encode (dst ^^^ lowMask) pc)
      else some dst
    if (adjusted &&& 0x1000000) == 0 then some (adjusted &&& 0xffffff)
    else some (adjusted ||| 0xff000000)

private def x86 (encode complete : Bool) (start : UInt32) (input : Data) : Data := Id.run do
  let mut a := input
  let mut i := 0
  let mut recent := 0
  for _ in [:input.size] do
    if i + 5 > input.size then break
    let opcode := byteOrZero a i
    if opcode == 0xe8 || opcode == 0xe9 then
      match x86Operand encode (start + i.toUInt32 + 5) (read32 a (i+1) false) recent with
      | some y =>
        a := write32 a (i+1) false y
        i := i + 5
        recent := 0
      | none =>
        i := i + 1
        recent := (2*recent + 1) % 8
    else
      i := i + 1
      recent := (2*recent) % 8
  return if complete then a else a.extract 0 i

private def field (w lo width : UInt32) : UInt32 :=
  (w >>> lo) &&& (((1 : UInt32) <<< width) - 1)

private def rvJal (encode : Bool) (pc w : UInt32) : UInt32 :=
  -- Instruction order: imm[20|10:1|11|19:12]. Wire order: a big-endian
  -- twenty-bit count of halfwords, sharing its first byte with rd.
  let keep := field w 0 12
  if encode then
    let d := (field w 31 1 <<< 20) ||| (field w 21 10 <<< 1) |||
             (field w 20 1 <<< 11) ||| (field w 12 8 <<< 12)
    let y := d + pc
    keep ||| (field y 17 4 <<< 12) ||| (field y 9 8 <<< 16) ||| (field y 1 8 <<< 24)
  else
    let t := (field w 12 4 <<< 17) ||| (field w 16 8 <<< 9) ||| (field w 24 8 <<< 1)
    let y := t - pc
    keep ||| (field y 20 1 <<< 31) ||| (field y 1 10 <<< 21) |||
      (field y 11 1 <<< 20) ||| (field y 12 8 <<< 12)

private def pairReg (r : UInt32) : Bool := r != 0 && r != 2

-- Transpose the two AUIPC pair layouts. In a real conversion the low
-- immediate is signed and the absolute address is big endian. The escape
-- conversion handles data that already looks tagged, without PC arithmetic.
private def toTagged (real : Bool) (pc : UInt32) (a : Data) (i : Nat) (u v : UInt32) : Data :=
  let lo := v >>> 20
  let hi := u &&& 0xfffff000
  let carry : UInt32 := if lo >= 0x800 then 0x1000 else 0
  let addr := if real then hi + lo - carry + pc else hi ||| lo
  let packed := (v <<< 12) ||| (0x117 : UInt32)
  write32 (write32 a i false packed) (i+4) real addr

private def fromTagged (real : Bool) (pc : UInt32) (a : Data) (i : Nat) (u : UInt32) : Data :=
  let addr := read32 a (i+4) real
  let rel := if real then addr - pc else addr
  let page := (if real then rel + 0x800 else rel) &&& 0xfffff000
  let reg := field u 27 5
  let upper := page ||| (reg <<< 7) ||| 0x17
  let lower := (u >>> 12) ||| (rel <<< 20)
  write32 (write32 a i false upper) (i+4) false lower

private def riscv (encode complete : Bool) (start : UInt32) (input : Data) : Data := Id.run do
  let mut a := input
  let mut i := 0
  for _ in [:input.size / 2] do
    -- Use the same eight-byte lookahead even for a single JAL.
    if i + 8 > input.size then break
    let w := read32 a i false
    let pc := start + i.toUInt32
    let rd := field w 7 5
    let opcode := field w 0 7
    if opcode == 0x6f && (rd == 1 || rd == 5) then
      a := write32 a i false (rvJal encode pc w)
      i := i + 4
    else if opcode != 0x17 then
      i := i + 2
    else if pairReg rd then
      let next := read32 a (i+4) false
      if field next 0 2 == 3 && field next 15 5 == rd then
        a := toTagged encode pc a i w next
        i := i + 8
      else i := i + 6
    else if field w 0 14 == 0x3117 && pairReg (field w 27 5) then
      a := fromTagged (!encode) pc a i w
      i := i + 8
    else i := i + 4
  return if complete then a else a.extract 0 i

private def optionNat (options key : String) (fallback : Nat) : Nat :=
  (options.splitOn ",").foldl (fun n opt =>
    match opt.splitOn "=" with
    | [k,v] => if k == key then v.toNat?.getD n else n
    | _ => n) fallback

-- On an upstream error only emit instructions whose lookahead is complete.
-- At a normal block end, leftover bytes pass through unchanged.
def applyFilter (encode : Bool) (f : Filter) (input : Data) (complete : Bool := true) : Data :=
  let ⟨name, options⟩ := f
  if name == "delta" then
    let d := optionNat options "dist" 1
    if d == 0 || d > 256 then input else delta encode d input
  else
    let n := optionNat options "start" 0
    let alignment := match name with
      | "ia64" => 16
      | "riscv" | "armthumb" => 2
      | "powerpc" | "arm64" | "arm" | "sparc" => 4
      | _ => 1
    if n >= 0x100000000 || n % alignment != 0 then input else
      let pc := n.toUInt32
      let input := if complete || alignment < 4 then input
        else input.extract 0 (input.size / alignment * alignment)
      match name with
      | "x86" => x86 encode complete pc input
      | "powerpc" => mapWords true pc (powerpcWord encode) input
      | "ia64" => ia64 encode pc input
      | "arm" => mapWords false pc (armWord encode) input
      | "armthumb" => armThumb encode complete pc input
      | "sparc" => mapWords true pc (sparcWord encode) input
      | "arm64" => mapWords false pc (arm64Word encode) input
      | "riscv" => riscv encode complete pc input
      | _ => input

end Xz.Filters
