import LojitaCtx.Posix.Types
namespace Fetch.Inflate

abbrev Buffer := Array UInt8

def bits (data : Buffer) (pos len : Nat) : Nat :=
  let i := pos / 8
  let x := (data[i]?.getD 0).toNat + (data[i+1]?.getD 0).toNat * 256 + (data[i+2]?.getD 0).toNat * 65536
  (x >>> (pos%8)) % (1 <<< len)

structure Codebook where
  first : Array Nat
  counts : Array Nat
  offsets : Array Nat
  symbols : Array Nat

-- Canonical Huffman codes in order of length and then symbol number.
def book (lengths : Array Nat) : Codebook := Id.run do
  let mut counts := Array.replicate 16 0
  for len in lengths do
    if len > 0 && len <= 15 then counts := counts.set! len (counts[len]! + 1)
  let mut first := #[0]
  let mut offsets := #[0]
  let mut symbols := #[]
  for k in [1:16] do
    first := first.push ((first[k-1]! + counts[k-1]!) * 2)
    offsets := offsets.push symbols.size
    for i in [:lengths.size] do
      if lengths[i]! == k then symbols := symbols.push i
  return ⟨first,counts,offsets,symbols⟩

def symbol (b : Codebook) (data : Buffer) (start : Nat) : Option (Nat × Nat) := do
  let mut code := 0
  let bitStream := bits data start 15
  for k in [1:16] do
    code := code * 2 + ((bitStream >>> (k-1)) % 2)
    let base := b.first[k]!
    if base <= code && code < base + b.counts[k]! then
      let sym ← b.symbols[b.offsets[k]! + code - base]?
      return (sym, start+k)
  none

def fixed : Codebook × Codebook :=
  let lens := (List.range 288).map fun i => if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
  (book lens.toArray, book (Array.replicate 32 5))

def dynamic (data : Buffer) (start : Nat) : Option (Codebook × Codebook × Nat) := do
  let nl := bits data start 5 + 257
  let nd := bits data (start+5) 5 + 1
  let n := bits data (start+10) 4 + 4
  let order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
  let mut lengths := Array.replicate 19 0
  let mut pos := start + 14
  for k in [:n] do
    lengths := lengths.set! order[k]! (bits data pos 3)
    pos := pos + 3
  let codes := book lengths
  let mut lens := #[]
  for _ in [:nl+nd] do
    if lens.size >= nl + nd then break
    let (x,p) ← symbol codes data pos
    pos := p
    if x < 16 then lens := lens.push x
    else
      let val := if x == 16 then lens.back?.getD 0 else 0
      let extra := if x == 16 then 2 else if x == 17 then 3 else 7
      let amount := bits data pos extra + (if x == 18 then 11 else 3)
      pos := pos + extra
      for _ in [:amount] do lens := lens.push val
  guard (lens.size == nl + nd)
  return (book (lens.extract 0 nl), book (lens.extract nl (nl+nd)), pos)

def lengthBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]

def inflateBlock (data : Buffer) (start : Nat) (literal dist : Codebook) (initial : Buffer)
    (limit : Nat) : Option (Buffer × Nat) := do
  let mut pos := start
  let mut out := initial
  for _ in [:limit+1] do
    guard (pos < data.size*8)
    let (x,p) ← symbol literal data pos
    pos := p
    if x == 256 then return (out,pos)
    if x < 256 then
      guard (out.size < limit)
      out := out.push (UInt8.ofNat x)
    else
      let base ← lengthBase[x-257]?
      let extra := if x == 285 then 0 else (x-257)/4-1
      let count := base + bits data pos extra
      let (y,q) ← symbol dist data (pos+extra)
      guard (y < 30)
      let shift := y/2-1
      let offset := if y < 4 then y+1 else ((2+y%2) <<< shift) + 1 + bits data q shift
      pos := q + shift
      guard (offset <= out.size && out.size+count <= limit)
      for _ in [:count] do
        let byte := out[out.size-offset]!
        out := out.push byte
  none

def decompress (data : Buffer) (limit : Nat) : Option Buffer := do
  guard (limit <= 67108864 && data.size >= 6)
  let mut pos := 16
  let mut out := #[]
  for _ in [:data.size] do
    guard (pos+3 <= data.size*8)
    let last := bits data pos 1
    let kind := bits data (pos+1) 2
    pos := pos+3
    if kind == 0 then
      let j := (pos+7)/8
      let len := bits data (j*8) 16
      guard (j+4+len <= data.size && out.size+len <= limit)
      out := out ++ data.extract (j+4) (j+4+len)
      pos := (j+4+len)*8
    else
      guard (kind != 3)
      let (lit,dist,p) ← if kind == 1 then some (fixed.1,fixed.2,pos) else dynamic data pos
      let (buf,next) ← inflateBlock data p lit dist out limit
      out := buf
      pos := next
    if last == 1 then
      guard (out.size == limit)
      return out
  none

end Fetch.Inflate
