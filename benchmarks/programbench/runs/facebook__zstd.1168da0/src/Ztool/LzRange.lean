import Std.Data.HashMap.Basic
namespace Ztool.LzRange

-- The probability address space is private to the codec, not a wire format.
-- Only the context chosen for each decision and its update affect the stream.
structure Props where
  lc : Nat := 3
  lp : Nat := 0
  pb : Nat := 2
  deriving Inhabited

def parseProps (b : Nat) : Option Props :=
  if b ≥ 225 then none else some ⟨b % 9, b / 9 % 5, b / 45⟩

abbrev Models := Array Nat
def initModels (p : Props) : Models :=
  Array.replicate (2052 + (768 <<< (p.lc + p.lp))) 1024

structure History where
  state : Nat := 0
  d0 : Nat := 1
  d1 : Nat := 1
  d2 : Nat := 1
  d3 : Nat := 1
  deriving Inhabited

def History.literal (h : History) : History :=
  { h with state := if h.state < 4 then 0 else if h.state < 10 then h.state - 3 else h.state - 6 }

def History.fresh (h : History) (dist : Nat) : History :=
  ⟨if h.state < 7 then 7 else 10, dist, h.d0, h.d1, h.d2⟩

def History.repDist (h : History) (i : Nat) : Nat :=
  match i with | 0 => h.d0 | 1 => h.d1 | 2 => h.d2 | _ => h.d3

def History.repeatAt (h : History) (i len : Nat) : History :=
  let s := if len = 1 then (if h.state < 7 then 9 else 11) else (if h.state < 7 then 8 else 11)
  match i with
  | 0 => { h with state := s }
  | 1 => ⟨s, h.d1, h.d0, h.d2, h.d3⟩
  | 2 => ⟨s, h.d2, h.d0, h.d1, h.d3⟩
  | _ => ⟨s, h.d3, h.d0, h.d1, h.d2⟩

def posState (p : Props) (pos : Nat) := pos % (1 <<< p.pb)
def litBase (p : Props) (pos prev : Nat) : Nat :=
  2052 + 768 * (((pos % (1 <<< p.lp)) <<< p.lc) + (prev >>> (8 - p.lc)))

private def adapt (p bit : Nat) : Nat :=
  if bit = 0 then p + ((2048 - p) >>> 5) else p - (p >>> 5)

private def partition (range prob : Nat) := (range >>> 11) * prob

structure Reader where
  bytes : Array UInt8
  pos : Nat
  stop : Nat
  code : Nat
  range : Nat := 0xffffffff
  model : Models
  deriving Inhabited

def initReader (bytes : Array UInt8) (start stop : Nat) (m : Models) : Except String Reader := do
  if start + 5 > stop || stop > bytes.size || bytes[start]?.getD 1 != 0 then
    throw "invalid LZMA range prefix"
  let mut code := 0
  for i in [start+1:start+5] do code := (code <<< 8) + bytes[i]!.toNat
  if code = 0xffffffff then throw "invalid LZMA range code"
  return { bytes, pos := start + 5, stop, code, model := m }

private def rdNorm (s : Reader) : Reader :=
  if s.range ≥ 0x1000000 then s else
    let v := (s.bytes[s.pos]?.getD 0).toNat
    { s with pos := s.pos + 1, range := s.range <<< 8, code := (s.code <<< 8) + v }

abbrev ReadM := StateM Reader

@[inline] def getBit (i : Nat) : ReadM Nat := fun s =>
  let p := s.model[i]!
  let split := partition s.range p
  let b := if s.code < split then 0 else 1
  let m := s.model.set! i (adapt p b)
  let t := if b = 0 then { s with range := split, model := m }
           else { s with range := s.range - split, code := s.code - split, model := m }
  (b, rdNorm t)

private def getDirect : ReadM Nat := fun s =>
  let half := s.range >>> 1
  let b := if s.code < half then 0 else 1
  (b, rdNorm { s with range := half, code := s.code - b * half })

def readTree (base width : Nat) (rev : Bool := false) : ReadM Nat := do
  let mut node := 1
  let mut v := 0
  for i in [:width] do
    let b ← getBit (base + node)
    node := 2 * node + b
    v := if rev then v + (b <<< i) else 2 * v + b
  return v

def readLength (base ps : Nat) : ReadM Nat := do
  if (← getBit base) = 0 then return 2 + (← readTree (base + 2 + 8*ps) 3)
  if (← getBit (base+1)) = 0 then return 10 + (← readTree (base + 130 + 8*ps) 3)
  return 18 + (← readTree (base + 258) 8)

def readDistCode (len : Nat) : ReadM Nat := do
  let slot ← readTree (432 + 64 * min (len - 2) 3) 6
  if slot < 4 then return slot
  let n := slot / 2 - 1
  let hi := (2 + slot % 2) <<< n
  if slot < 14 then return hi + (← readTree (688 + 32*(slot-4)) n true)
  let mut v := hi
  for i in [:n-4] do
    let b ← getDirect
    v := v + (b <<< (n - 1 - i))
  return v + (← readTree 1008 4 true)

def readLit (base : Nat) (predict : Option Nat) : ReadM UInt8 := do
  let mut node := 1
  let mut matched := predict.isSome
  for i in [:8] do
    let refBit := ((predict.getD 0) >>> (7-i)) % 2
    let off := if matched then 256 * (1 + refBit) else 0
    let b ← getBit (base + node + off)
    matched := matched && b == refBit
    node := 2 * node + b
  return UInt8.ofNat node

structure Writer where
  bytes : Array UInt8 := #[]
  low : Nat := 0
  range : Nat := 0xffffffff
  cache : Nat := 0
  count : Nat := 1
  model : Models
  deriving Inhabited

-- Delay a maximal suffix of FF bytes until the carry into its head is known.
private def emitByte (s : Writer) : Writer := Id.run do
  let lo := s.low % 0x100000000
  let carry := s.low >>> 32
  let newLow := (lo % 0x1000000) <<< 8
  if carry = 0 && lo ≥ 0xff000000 then
    return { s with low := newLow, count := s.count + 1 }
  let mut out := s.bytes.push (UInt8.ofNat (s.cache + carry))
  for _ in [1:s.count] do out := out.push (UInt8.ofNat (255 + carry))
  return { s with low := newLow, cache := lo >>> 24, count := 1, bytes := out }

private def wrNorm (s : Writer) : Writer :=
  if s.range ≥ 0x1000000 then s else emitByte { s with range := s.range <<< 8 }

abbrev WriteM := StateM Writer

@[inline] def putBit (i b : Nat) : WriteM Unit := modify fun s =>
  let p := s.model[i]!
  let split := partition s.range p
  let m := s.model.set! i (adapt p b)
  wrNorm (if b = 0 then { s with model := m, range := split }
    else { s with model := m, range := s.range - split, low := s.low + split })

private def putDirect (b : Nat) : WriteM Unit := modify fun s =>
  let half := s.range >>> 1
  wrNorm { s with range := half, low := s.low + half * b }

def writeTree (base width value : Nat) (rev : Bool := false) : WriteM Unit := do
  let mut node := 1
  for i in [:width] do
    let b := (value >>> (if rev then i else width - 1 - i)) % 2
    putBit (base + node) b
    node := 2 * node + b

def writeLength (base ps len : Nat) : WriteM Unit := do
  if len < 10 then
    putBit base 0
    writeTree (base + 2 + 8*ps) 3 (len-2)
  else
    putBit base 1
    if len < 18 then
      putBit (base+1) 0
      writeTree (base + 130 + 8*ps) 3 (len-10)
    else
      putBit (base+1) 1
      writeTree (base + 258) 8 (len-18)

def writeDistCode (len code : Nat) : WriteM Unit := do
  let n := code.log2 - 1
  let slot := if code < 4 then code else 2 * (n+1) + ((code >>> n) % 2)
  writeTree (432 + 64 * min (len - 2) 3) 6 slot
  if slot ≥ 4 then
    if slot < 14 then writeTree (688 + 32*(slot-4)) n code true
    else
      for i in [:n-4] do putDirect ((code >>> (n - 1 - i)) % 2)
      writeTree 1008 4 code true

def writeLit (base val : Nat) (predict : Option Nat) : WriteM Unit := do
  let mut node := 1
  let mut matched := predict.isSome
  for i in [:8] do
    let k := 7 - i
    let b := (val >>> k) % 2
    let refBit := ((predict.getD 0) >>> k) % 2
    let off := if matched then 256 * (1 + refBit) else 0
    putBit (base + node + off) b
    matched := matched && b == refBit
    node := 2 * node + b

def finish (s : Writer) : Array UInt8 := Id.run do
  let mut t := s
  for _ in [:5] do t := emitByte t
  return t.bytes

end Ztool.LzRange
