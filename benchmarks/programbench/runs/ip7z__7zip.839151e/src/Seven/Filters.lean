import LojitaCtx.Posix.Types
namespace Seven.Filters
open LojitaCtx.Posix

-- Read or replace an unsigned field without depending on native byte order.
-- Callers check that an entire instruction (or IA64 bundle) is available.
private def loadN (a : Array UInt8) (pos n : Nat) (big : Bool := false) : Nat := Id.run do
  let mut v := 0
  for j in [:n] do
    let i := if big then j else n-1-j
    v := v*256 + a[pos+i]!.toNat
  return v

private def saveN (a : Array UInt8) (pos n v : Nat) (big : Bool := false) : Array UInt8 := Id.run do
  let mut r := a
  for j in [:n] do
    let i := if big then n-1-j else j
    r := r.set! (pos+j) (UInt8.ofNat (v >>> (8*i)))
  return r

-- Address arithmetic on the displacement field, including negative offsets.
private def translate (enc : Bool) (bits value pc : Nat) : Nat :=
  let m := 1 <<< bits
  let mask := m-1
  if enc then (value+pc) &&& mask else (value+m-(pc &&& mask)) &&& mask

private def signExtend (bits total value : Nat) : Nat :=
  let m := 1 <<< bits
  let v := value &&& (m-1)
  if v < m/2 then v else v + ((1 <<< total)-m)

private def delta (gap : Nat) (data : Array UInt8) (enc : Bool) : Array UInt8 := Id.run do
  let mut r := data
  for i in [:data.size-gap] do
    -- For subtraction the predecessor must still be an original byte. For
    -- addition it must already be reconstructed.
    let p := if enc then data.size-1-i else gap+i
    let byte := r[p]!
    let prev := r[p-gap]!
    r := r.set! p (if enc then byte-prev else byte+prev)
  return r

private def signByte (v : Nat) := v == 0 || v == 255

private def x86 (start : Nat) (data : Array UInt8) (enc : Bool) : Array UInt8 := Id.run do
  let mut r := data
  let mut p := 0
  -- Bit k records a rejected E8/E9 exactly k+1 bytes behind p. This is
  -- essential when the displacement of one candidate contains a second one.
  let mut mask := 0
  for _ in [:data.size] do
    if p+5 > r.size then break
    let advance := (mask*2) % 8
    if (r[p]!.toNat &&& 0xfe) != 0xe8 then
      p := p+1
      mask := advance
    else
      let back := if mask == 1 then 1 else if mask == 2 then 2 else 3
      let single := mask == 1 || mask == 2 || mask == 4
      let usable := mask == 0 || (single && !(signByte r[p+4-back]!.toNat))
      if !usable || !(signByte r[p+4]!.toNat) then
        p := p+1
        mask := advance+1
      else
        let pc := start+p+5
        let mut dest := translate enc 32 (loadN r (p+1) 4) pc
        if mask != 0 then
          let width := 32-8*back
          if signByte ((dest >>> (width-8)) &&& 255) then
            -- Keep the previous rejected opcode rejected in the inverse pass.
            -- After this second translation the low 'width' bits are the
            -- complement of the original low bits, so no retry is needed.
            dest := translate enc 32 (dest ^^^ ((1 <<< width)-1)) pc
        r := saveN r (p+1) 4 (signExtend 25 32 dest)
        p := p+5
        mask := 0
  return r

private def words32 (start : Nat) (big : Bool) (f : Nat → Nat → Nat) (data : Array UInt8) :
    Array UInt8 := Id.run do
  let mut r := data
  for i in [:data.size/4] do
    let p := 4*i
    let w := loadN r p 4 big
    let v := f (start+p) w
    if v != w then r := saveN r p 4 v big
  return r

-- ARM BL uses PC+8 and a signed word displacement. Do not convert B or
-- conditional instructions: the archive transform recognizes just 0xEB.
private def armWord (enc : Bool) (pc w : Nat) : Nat :=
  if w >>> 24 != 0xeb then w
  else 0xeb000000 ||| translate enc 24 w ((pc+8) >>> 2)

private def thumb (start : Nat) (data : Array UInt8) (enc : Bool) : Array UInt8 := Id.run do
  let mut r := data
  let mut p := 0
  for _ in [:data.size/2] do
    if p+4 > r.size then break
    let hi := loadN r p 2
    let lo := loadN r (p+2) 2
    if (hi &&& 0xf800) == 0xf000 && (lo &&& 0xf800) == 0xf800 then
      let disp := ((hi &&& 0x7ff) <<< 11) ||| (lo &&& 0x7ff)
      let v := translate enc 22 disp ((start+p+4) >>> 1)
      r := saveN r p 2 (0xf000 ||| (v >>> 11))
      r := saveN r (p+2) 2 (0xf800 ||| (v &&& 0x7ff))
      p := p+4
    else p := p+2
  return r

private def arm64Word (enc : Bool) (pc w : Nat) : Nat :=
  if w >>> 26 == 0x25 then
    0x94000000 ||| translate enc 26 w (pc >>> 2)
  else if (w &&& 0x9f000000) == 0x90000000 then
    -- ADRP splits a page displacement into immhi:immlo. The BCJ format
    -- only touches canonical signed 18-bit displacements (+/-512 MiB).
    let imm := ((w >>> 29) &&& 3) ||| ((w >>> 3) &&& 0x1ffffc)
    if signExtend 18 21 imm != imm then w else
      let v := signExtend 18 21 (translate enc 18 imm (pc >>> 12))
      (w &&& 0x9f00001f) ||| ((v &&& 3) <<< 29) ||| ((v >>> 2) <<< 5)
  else w

private def ppcWord (enc : Bool) (pc w : Nat) : Nat :=
  if (w &&& 0xfc000003) != 0x48000001 then w
  else 0x48000001 ||| ((translate enc 24 (w >>> 2) (pc >>> 2)) <<< 2)

private def sparcWord (enc : Bool) (pc w : Nat) : Nat :=
  let hi := w >>> 22
  if hi != 0x100 && hi != 0x1ff then w
  else 0x40000000 ||| signExtend 23 30 (translate enc 23 w (pc >>> 2))

-- The template (ignoring the stop bit) determines which 41-bit slots are
-- branch units. All three slots use the PC of the 16-byte bundle.
private def branchSlots (template : Nat) : Nat :=
  match (template &&& 31) >>> 1 with
  | 8 | 12 | 14 => 4
  | 9 => 6
  | 11 => 7
  | _ => 0

private def ia64 (start : Nat) (data : Array UInt8) (enc : Bool) : Array UInt8 := Id.run do
  let mut r := data
  for i in [:data.size/16] do
    let p := 16*i
    let slots := branchSlots r[p]!.toNat
    if slots != 0 then
      let orig := loadN r p 16
      let mut bundle := orig
      for slot in [:3] do
        if ((slots >>> slot) &&& 1) != 0 then
          let off := 5+41*slot
          let ins := bundle >>> off
          if ((ins >>> 37) &&& 15) == 5 && ((ins >>> 9) &&& 7) == 0 then
            let imm := ((ins >>> 13) &&& 0xfffff) ||| (((ins >>> 36) &&& 1) <<< 20)
            let changed := imm ^^^ translate enc 21 imm ((start+p) >>> 4)
            bundle := bundle ^^^ ((changed &&& 0xfffff) <<< (off+13)) ^^^ ((changed >>> 20) <<< (off+36))
      if bundle != orig then r := saveN r p 16 bundle
  return r

private inductive Filter | intel | power | itan | arm | thumbBL | sparc | a64

-- Accept 7z method IDs and the shorter XZ filter IDs at the same boundary.
private def filter? : Nat → Option Filter
  | 0x03030103 | 4 => some .intel
  | 0x03030205 | 5 => some .power
  | 0x03030401 | 6 => some .itan
  | 0x03030501 | 7 => some .arm
  | 0x03030701 | 8 => some .thumbBL
  | 0x03030805 | 9 => some .sparc
  | 10 => some .a64
  | _ => none

private def alignment : Filter → Nat
  | .intel => 1
  | .thumbBL => 2
  | .itan => 16
  | _ => 4

/-- Apply one whole raw archive-filter stream. Delta requires its distance-minus-one
    byte. BCJ properties are empty (PC zero) or a four-byte little-endian start PC.
    Incomplete trailing instructions are copied verbatim. -/
def convert (id : Nat) (props : Bytes) (data : Bytes) (encode : Bool) : Except String Bytes := do
  if id == 3 then
    let [p] := props | throw "Expected one Delta distance property"
    return (delta (p.toNat+1) data.toArray encode).toList
  let some f := filter? id | throw "Unsupported branch filter"
  let start ← match props with
    | [] => pure 0
    | [a,b,c,d] => pure (a.toNat + (b.toNat <<< 8) + (c.toNat <<< 16) + (d.toNat <<< 24))
    | _ => throw "Expected zero or four BCJ start-offset bytes"
  if start % alignment f != 0 then throw "Misaligned BCJ start offset"
  let a := data.toArray
  return (match f with
    | .intel => x86 start a encode
    | .power => words32 start true (ppcWord encode) a
    | .itan => ia64 start a encode
    | .arm => words32 start false (armWord encode) a
    | .thumbBL => thumb start a encode
    | .sparc => words32 start true (sparcWord encode) a
    | .a64 => words32 start false (arm64Word encode) a).toList

end Seven.Filters
