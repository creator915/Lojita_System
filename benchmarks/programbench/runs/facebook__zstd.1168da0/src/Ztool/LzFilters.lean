import Ztool.Types
namespace Ztool.LzFilters

open Ztool.Types

inductive Filter where
  | delta (distance : Nat)
  | x86 (origin : Nat)
  | powerpc (origin : Nat)
  | arm (origin : Nat)
  | thumb (origin : Nat)
  | sparc (origin : Nat)
  | ia64 (origin : Nat)
  | arm64 (origin : Nat)

def parse (id : Nat) (props : Data) : Except String Filter := do
  if id = 3 && props.size = 1 then return .delta (props[0]!.toNat+1)
  if props.size != 0 && props.size != 4 then throw "invalid XZ filter properties"
  let p := if props.isEmpty then 0 else getLE props 0 4
  let align := if id = 4 then 1 else if id = 6 then 16 else if id = 8 then 2 else 4
  if p%align != 0 then throw "unaligned XZ filter origin"
  match id with
  | 4 => return .x86 p
  | 5 => return .powerpc p
  | 6 => return .ia64 p
  | 7 => return .arm p
  | 8 => return .thumb p
  | 9 => return .sparc p
  | 10 => return .arm64 p
  | _ => throw "unsupported XZ preprocessing filter"

private def putWord (a : Data) (i n value : Nat) (big : Bool := false) : Data := Id.run do
  let mut bytes := a
  for j in [:n] do
    let shift := 8 * (if big then n-1-j else j)
    bytes := bytes.set! (i+j) (UInt8.ofNat (value >>> shift))
  return bytes

private def readBE (a : Data) (i : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [:4] do x := (x <<< 8) + a[i+j]!.toNat
  return x

private def relative (abs pc bits : Nat) : Nat :=
  let modulus := 1 <<< bits
  (abs%modulus + modulus - pc%modulus) % modulus

private def signedByte (b : Nat) : Bool := b == 0 || b == 255

private def undoX86 (origin : Nat) (a : Data) : Data := Id.run do
  let mut bytes := a
  let mut next := 0
  let mut skipped : List Nat := []
  for i in [:a.size-4] do
    if i < next || bytes[i]!.toNat &&& 254 != 232 then continue
    -- Only skipped candidate opcodes close enough to overlap this operand
    -- can affect the decision. Two overlaps make the site ambiguous.
    skipped := skipped.filter (fun j => i-j ≤ 3)
    let d := match skipped with | [j] => i-j | _ => 0
    if !signedByte bytes[i+4]!.toNat || skipped.length ≥ 2 ||
        (d > 0 && signedByte bytes[i+4-d]!.toNat) then
      skipped := i :: skipped
      continue
    let pc := origin+i+5
    let mut dest := relative (getLE bytes (i+1) 4) pc 32
    if d > 0 && signedByte ((dest >>> (24-8*d))%256) then
      dest := relative (dest ^^^ ((1 <<< (32-8*d))-1)) pc 32
    let high := if dest &&& 0x1000000 = 0 then 0 else 0xff000000
    bytes := putWord bytes (i+1) 4 (high + (dest%0x1000000))
    next := i+5
    skipped := []
  return bytes

private def undoThumb (origin : Nat) (a : Data) : Data := Id.run do
  let mut bytes := a
  let mut next := 0
  for k in [:(a.size-2)/2] do
    let i := 2*k
    if i < next then continue
    let hi := getLE bytes i 2
    let lo := getLE bytes (i+2) 2
    if hi >>> 11 = 30 && lo >>> 11 = 31 then
      let disp := relative (((hi%2048) <<< 11) + lo%2048) ((origin+i+4)/2) 22
      bytes := putWord bytes i 2 (0xf000 + (disp >>> 11))
      bytes := putWord bytes (i+2) 2 (0xf800 + disp%2048)
      next := i+4
  return bytes

private def undoIa64 (origin : Nat) (a : Data) : Data := Id.run do
  let mut bytes := a
  for k in [:a.size/16] do
    let i := 16*k
    let word := getLE bytes i 16
    -- IA-64 templates encode which of the three 41-bit slots are branches.
    let slots := match (word%32)/2 with
      | 8 | 12 | 14 => 4 | 9 => 6 | 11 => 7 | _ => 0
    let mut value := word
    for j in [:3] do
      if (slots >>> j)%2 = 0 then continue
      let shift := 5+41*j
      let instr := (word >>> shift)%0x20000000000
      if instr >>> 37 = 5 && (instr >>> 9)%8 = 0 then
        let addr := ((instr >>> 13)%0x100000) + (((instr >>> 36)%2) <<< 20)
        let delta := relative addr ((origin+i)/16) 21
        let changed := addr ^^^ delta
        value := value ^^^ (((((changed%0x100000) <<< 13) + ((changed >>> 20) <<< 36))) <<< shift)
    if value != word then bytes := putWord bytes i 16 value
  return bytes

private def arm64Word (pc ins : Nat) : Nat :=
  if ins >>> 26 = 37 then 0x94000000 + relative ins (pc/4) 26
  else if ins &&& 0x9f000000 = 0x90000000 then
    let imm := (ins >>> 29)%4 + (((ins >>> 5)%0x80000) <<< 2)
    if imm < 0x20000 || imm ≥ 0x1e0000 then
      let d := relative imm (pc/4096) 18
      let ext := if d < 0x20000 then d else d+0x1c0000
      0x90000000 + ins%32 + ((ext%4) <<< 29) + ((ext >>> 2) <<< 5)
    else ins
  else ins

private def wordFilter (id origin : Nat) (a : Data) : Data := Id.run do
  let mut bytes := a
  let big := id == 5 || id == 9
  for k in [:a.size/4] do
    let i := k*4
    let pc := (origin+i)%0x100000000
    let w := if big then readBE bytes i else getLE bytes i 4
    let v := match id with
      | 5 => if w >>> 26 = 18 && w%4 = 1 then
               0x48000001 + (relative (w >>> 2) (pc/4) 24 <<< 2)
             else w
      | 7 => if w >>> 24 = 0xeb then 0xeb000000 + relative w ((pc+8)/4) 24 else w
      | 9 => if w >>> 22 = 0x100 || w >>> 22 = 0x1ff then
               let d := relative w (pc/4) 23
               0x40000000 + d + (if d < 0x400000 then 0 else 0x3f800000)
             else w
      | _ => arm64Word pc w
    if v != w then bytes := putWord bytes i 4 v big
  return bytes

def inverse (a : Data) : Filter → Data
  | .delta d => Id.run do
    let mut bytes := a
    for i in [d:a.size] do
      bytes := bytes.set! i (bytes[i]! + bytes[i-d]!)
    return bytes
  | .x86 p => undoX86 p a
  | .powerpc p => wordFilter 5 p a
  | .ia64 p => undoIa64 p a
  | .arm p => wordFilter 7 p a
  | .thumb p => undoThumb p a
  | .sparc p => wordFilter 9 p a
  | .arm64 p => wordFilter 10 p a

end Ztool.LzFilters
