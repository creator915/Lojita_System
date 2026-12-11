import Seven.ZstdEntropy
namespace Seven.ZstdLiterals
open Seven.ZstdEntropy

structure HuffCell where
  byte : UInt8
  bits : Nat
  deriving Inhabited

structure Huff where
  depth : Nat
  cells : Array HuffCell
  deriving Inhabited

-- One state for even and one for odd weights. On the first transition
-- past the stream, both current symbols are terminal (no new state).
def readWeights (a : Array UInt8) (p stop : Nat) : Result (Array Nat) := do
  let (t, q) ← readFse a p stop 6 12
  let r ← Rev.start a q stop
  let (s1, r) ← r.take a t.log
  let (s2, r) ← r.take a t.log
  let mut current := s1
  let mut other := s2
  let mut cursor := r
  let mut weights := #[]
  for _ in [:255] do
    let c ← t.cell current
    weights := weights.push c.symbol
    if c.bits > cursor.left then
      if weights.size ≥ 255 then return ← invalid
      return weights.push (← t.cell other).symbol
    let (next, rr) ← advance a cursor c
    current := other
    other := next
    cursor := rr
  invalid

def huffTable (initialWeights : Array Nat) : Result Huff := do
  if initialWeights.isEmpty || initialWeights.size > 255 then return ← invalid
  let mut total := 0
  for w in initialWeights do
    if w > 11 then return ← invalid
    if w != 0 then total := total + (1 <<< (w-1))
  let depth := total.log2+1
  if total == 0 || depth > 11 then return ← invalid
  let gap := (1 <<< depth)-total
  if (1 <<< gap.log2) != gap then return ← invalid
  let weights := initialWeights.push (gap.log2+1)
  if !weights.contains 1 then return ← invalid
  -- In increasing weight order, each code covers 2^(weight-1) keys
  -- in the depth-bit lookup table. Within a weight the alphabet is ordered.
  let mut cells : Array HuffCell := #[]
  for i in [:depth] do
    for sym in [:weights.size] do
      if weights[sym]! == i+1 then
        let c := HuffCell.mk sym.toUInt8 (depth-i)
        for _ in [:(1 <<< i : Nat)] do cells := cells.push c
  return ⟨depth, cells⟩

def readTree (a : Array UInt8) (p stop : Nat) : Result (Huff × Nat) := do
  let hdr ← field a p 1 stop
  if hdr < 128 then
    let tailPos := p+1+hdr
    if tailPos > stop then return ← invalid
    let weights ← readWeights a (p+1) tailPos
    return (← huffTable weights, tailPos)
  let n := hdr - 127
  let tailPos := p+1+(n+1)/2
  if tailPos > stop then return ← invalid
  let mut weights := #[]
  for i in [:n] do
    let v := natByte a (p+1+i/2)
    weights := weights.push (if i%2 == 0 then v/16 else v%16)
  return (← huffTable weights, tailPos)

def huffStream (t : Huff) (a : Array UInt8) (p stop n : Nat) (acc : Array UInt8) :
    Result (Array UInt8) := do
  let r ← Rev.start a p stop
  let mut pos := r.pos
  let mut out := acc
  for _ in [:n] do
    let avail := min t.depth (pos-r.floorBit)
    -- Zero-extend a short lookahead, but consume only the real code.
    let key := sliceBits a (pos-avail) avail <<< (t.depth-avail)
    let some c := t.cells[key]? | return ← invalid
    if c.bits > avail then return ← invalid
    pos := pos-c.bits
    out := out.push c.byte
  if pos != r.floorBit then return ← invalid
  return out

def decodeStreams (t : Huff) (a : Array UInt8) (p stop n : Nat) (four : Bool) :
    Result (Array UInt8) := do
  if !four then return ← huffStream t a p stop n #[]
  let split := (n+3)/4
  if n < 6 || 3*split > n || p+6 > stop then return ← invalid
  let mut s := p+6
  let mut out := #[]
  for i in [:3] do
    let e := s + word a (p+2*i) 2
    if e > stop then return ← invalid
    out ← huffStream t a s e split out
    s := e
  huffStream t a s stop (n-3*split) out

structure Literals where
  data : Array UInt8
  next : Nat
  tree : Option Huff

def readLiterals (a : Array UInt8) (p stop limit : Nat) (prev : Option Huff) :
    Result Literals := do
  let first ← field a p 1 stop
  let kind := first % 4
  let fmt := first / 4 % 4
  if kind < 2 then
    let sz := if fmt%2 == 0 then 1 else if fmt == 1 then 2 else 3
    let hdr ← field a p sz stop
    let n := hdr >>> (if sz == 1 then 3 else 4)
    let q := p+sz
    let e := q+(if kind == 0 then n else 1)
    if n > limit || e > stop then return ← invalid
    let data := if kind == 0 then a.extract q e else Array.replicate n a[q]!
    return ⟨data, e, prev⟩
  let sz := if fmt ≤ 1 then 3 else fmt+2
  let k := sz*4-2
  let hdr ← field a p sz stop
  let n := (hdr >>> 4) % (1 <<< k)
  let packed := hdr >>> (4+k)
  let q := p+sz
  let e := q+packed
  if n > limit || e > stop then return ← invalid
  let (t, s) ← if kind == 2 then readTree a q e else
    match prev with
    | some t => pure (t, q)
    | none => invalid
  let data ← decodeStreams t a s e n (fmt != 0)
  return ⟨data, e, some t⟩

end Seven.ZstdLiterals
