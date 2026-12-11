import Mill.Types
namespace Mill.Inflate
open Mill.Types

-- LSB-first bit cursor for zlib/gzip DEFLATE blocks.
structure Input where
  bytes : Array UInt8
  pos : Nat
abbrev Decode := StateT Input (Except String)
def bits (count : Nat) : Decode Nat := do
  let r ← getThe Input
  if r.pos+count > r.bytes.size*8 then throw "unexpected EOF"
  let mut v := 0
  for j in [:count] do
    let p := r.pos+j
    let b := r.bytes[p/8]?.getD 0
    v := v ||| (((b.toNat >>> (p%8)) &&& 1) <<< j)
  modify fun s => {s with pos := r.pos+count}
  return v
abbrev Codes := Std.HashMap Nat Nat
def huffman (lengths : Array Nat) : Codes := Id.run do
  let mut codes := {}
  let mut base := 0
  for len in [1:16] do
    base := base*2
    for i in [:lengths.size] do
      if lengths[i]?.getD 0 == len then
        codes := (codes : Codes).insert (2^len+base) i
        base := base+1
  return codes
def decode (codes : Codes) : Decode Nat := do
  let mut k := 1
  for _ in [:15] do
    k := k*2 + (← bits 1)
    if let some i := codes[k]? then return i
  throw "invalid Huffman code"
def fixedLit := huffman (((Array.replicate 144 8 ++ Array.replicate 112 9) ++ Array.replicate 24 7) ++ Array.replicate 8 8)
def fixedDist := huffman (Array.replicate 32 5)

def dynamicCodes : Decode (Codes × Codes) := do
  let nl := 257 + (← bits 5)
  let nd := 1 + (← bits 5)
  let nc := 4 + (← bits 4)
  let mut lens := Array.replicate 19 0
  for j in ([16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15].take nc) do
    lens := lens.setIfInBounds j (← bits 3)
  let codes := huffman lens
  let mut ls := #[]
  for _ in [:nl+nd] do
    if ls.size >= nl+nd then break
    let n ← decode codes
    if n < 16 then ls := ls.push n
    else
      let amt ← if n == 18 then pure (11 + (← bits 7)) else if n == 17 then pure (3 + (← bits 3)) else pure (3 + (← bits 2))
      ls := ls ++ Array.replicate amt (if n == 16 then ls.back?.getD 0 else 0)
  if ls.size != nl+nd then throw "invalid code lengths"
  return (huffman (ls.extract 0 nl),huffman (ls.extract nl (nl+nd)))

def lengths := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def expand : Decode (Array UInt8) := do
  let input ← getThe Input
  let limit := input.bytes.size*8
  let mut out := #[]
  for _ in [:limit] do
    let last ← bits 1
    let kind ← bits 2
    if kind == 3 then throw "invalid block type"
    if kind == 0 then
      modify fun r => {r with pos := (r.pos+7)/8*8}
      let n ← bits 16
      let check ← bits 16
      if n+check != 65535 then throw "invalid block length"
      for _ in [:n] do out := out.push (← bits 8).toUInt8
    else
      let (lit,dist) ← if kind == 1 then pure (fixedLit,fixedDist) else dynamicCodes
      for _ in [:limit] do
        let k ← decode lit
        if k == 256 then break
        if k < 256 then out := out.push k.toUInt8
        else
          let i := k-257
          let some l := lengths[i]? | throw "invalid length"
          let size := l + (← bits (if i == 28 then 0 else i/4-1))
          let d ← decode dist
          if d >= 30 then throw "invalid distance code"
          let exponent := d/2-1
          let base := if d < 4 then d+1 else 1+(2+d%2)*2^exponent
          let back := base + (← bits exponent)
          if out.size < back || out.size + size > 67108864 then throw "invalid distance"
          for _ in [:size] do
            out := out.push (out[out.size-back]?.getD 0)
    if last == 1 then return out
  throw "unexpected EOF"

def unpack (gzip : Bool) (s : String) : Except String String := do
  let bs := (s.toList.map (fun c => c.toNat.toUInt8)).toArray
  if bs.isEmpty then throw "EOF"
  let mut p := 2
  if gzip then
    if bs.size < 10 then throw "unexpected EOF"
    if bs[0]? != some 31 || bs[1]? != some 139 || bs[2]? != some 8 then throw "gzip: invalid header"
    let flags := bs[3]?.getD 0
    p := 10
    if flags &&& 4 != 0 then
      p := p+2+(bs[10]?.getD 0).toNat+256*(bs[11]?.getD 0).toNat
    for bit in [8,16] do
      if flags &&& bit != 0 then
        for _ in [:bs.size] do
          p := p+1
          if bs[p-1]? == some 0 then break
    if flags &&& 2 != 0 then p := p+2
  else
    if bs[0]?.getD 0 &&& 15 != 8 then throw "zlib: invalid header"
  let (out,_) ← expand.run {bytes := bs,pos := p*8}
  return (String.fromUTF8? ⟨out⟩).getD ""

end Mill.Inflate
