import Std
namespace Bed.Inflate

def byte (xs : ByteArray) (i : Nat) : Nat := xs[i]?.getD 0 |>.toNat
def word (xs : ByteArray) (i : Nat) : Nat := byte xs i + byte xs (i+1) * 256
def dword (xs : ByteArray) (i : Nat) : Nat := word xs i + word xs (i+2) * 65536

structure Bits where
  bytes : ByteArray
  pos : Nat
  deriving Inhabited

def Bits.peek (s : Bits) (n : Nat) : Nat :=
  let i := s.pos / 8
  ((word s.bytes i + byte s.bytes (i+2) * 65536) >>> (s.pos % 8)) % 2^n
def Bits.read (s : Bits) (n : Nat) : Option (Nat × Bits) :=
  if s.pos + n > s.bytes.size*8 then none else some (s.peek n, {s with pos := s.pos+n})

def reverseBits (x n : Nat) : Nat := Id.run do
  let mut y := 0
  let mut a := x
  for _ in [:n] do
    y := y*2 + a%2
    a := a/2
  return y

structure Tree where
  lut : Array Nat
  width : Nat
  deriving Inhabited

def codes (lens : Array Nat) : Array Nat := Id.run do
  let counts := lens.foldl (fun (a : Array Nat) l => if l == 0 then a else a.modify l (· + 1)) (Array.replicate 16 0)
  let mut start := Array.replicate 16 0
  let mut v := 0
  for i in [1:16] do
    v := (v + counts[i-1]!) * 2
    start := start.set! i v
  let mut ret := #[]
  for l in lens do
    let x := start[l]?.getD 0
    ret := ret.push (reverseBits x l)
    if l > 0 then start := start.modify l (· + 1)
  return ret

def tree (lens : Array Nat) : Tree := Id.run do
  let w := min 15 (lens.foldl max 0)
  let mut lut := Array.replicate (2^w) 0
  let cs := codes lens
  for sym in [:lens.size] do
    let l := lens[sym]!
    if l == 0 || l > 15 then continue
    for extra in [:2^(w-l)] do
      lut := lut.set! (cs[sym]! + extra*2^l) (sym*16+l)
  return ⟨lut,w⟩

def Tree.get (t : Tree) (s : Bits) : Option (Nat × Bits) := do
  let entry := t.lut[s.peek t.width]?.getD 0
  if entry % 16 == 0 then none else
    let (_,n) ← s.read (entry%16)
    return (entry/16,n)

def fixedLitLens : Array Nat := (Array.range 288).map fun i =>
  if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
def fixedDistLens : Array Nat := Array.replicate 32 5
def fixedTrees : Tree × Tree := (tree fixedLitLens, tree fixedDistLens)
def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

def readLens (s : Bits) : Option (Tree × Tree × Bits) := do
  let (hl,s) ← s.read 5
  let (hd,s) ← s.read 5
  let (hc,s) ← s.read 4
  let mut bs := s
  let mut lens := Array.replicate 19 0
  for i in [:hc+4] do
    let (v,s') ← bs.read 3
    bs := s'
    lens := lens.set! order[i]! v
  let ct := tree lens
  let count := hl + hd + 258
  let mut lens2 := #[]
  for _ in [:count] do
    if lens2.size >= count then break
    let (k,s') ← ct.get bs
    bs := s'
    if k < 16 then lens2 := lens2.push k
    else
      if k == 16 && lens2.isEmpty then failure
      let (n,s') ← bs.read (if k == 16 then 2 else if k == 17 then 3 else 7)
      bs := s'
      let v := if k == 16 then lens2.back! else 0
      for _ in [:n + (if k == 18 then 11 else 3)] do lens2 := lens2.push v
  if lens2.size != count then failure
  return (tree (lens2.extract 0 (hl+257)), tree (lens2.extract (hl+257) count),bs)

def lenBase : Array Nat := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
def lenExt (i : Nat) := if i < 8 || i >= 28 then 0 else (i/4)-1
def distExt (i : Nat) := if i < 4 then 0 else (i/2)-1
def distBase (i : Nat) := if i < 4 then i+1 else 1 + (2+i%2)*2^(distExt i)

def maxOutput : Nat := 536870912
def symbols (t d : Tree) (s : Bits) (out : ByteArray) : Option (Bits × ByteArray) := do
  let mut atBit := s
  let mut result := out
  for _ in [:s.bytes.size*8 - s.pos + 1] do
    let (v,ss) ← t.get atBit
    atBit := ss
    if v == 256 then return (atBit,result)
    if result.size >= maxOutput then failure
    if v < 256 then result := result.push v.toUInt8
    else
      let off := v-257
      let base ← lenBase[off]?
      let (ex,ss) ← atBit.read (lenExt off)
      let (k,ss) ← d.get ss
      if k >= 30 then failure
      let (exd,ss) ← ss.read (distExt k)
      atBit := ss
      let distance := distBase k + exd
      if distance > result.size then failure
      for _ in [:base+ex] do result := result.push (result[result.size-distance]?.getD 0)
  failure

def blocks (s : Bits) (out : ByteArray) : Option (ByteArray × Nat) := do
  let mut result := out
  let mut atBit := s
  for _ in [:s.bytes.size*8 / 3 + 1] do
    let (last,ss) ← atBit.read 1
    let (kind,ss) ← ss.read 2
    if kind == 0 then
      let i := (ss.pos+7)/8
      let n := word ss.bytes i
      if i+4+n > ss.bytes.size || n + word ss.bytes (i+2) != 65535 then failure
      result := result ++ ss.bytes.extract (i+4) (i+4+n)
      atBit := {ss with pos := (i+4+n)*8}
    else
      if kind == 3 then failure
      let (t,d,ss) ← if kind == 1 then some (fixedTrees.1, fixedTrees.2, ss) else readLens ss
      let (ss',rs) ← symbols t d ss result
      atBit := ss'
      result := rs
    if last == 1 then return (result,(atBit.pos+7)/8)
  failure

def skipZ (ba : ByteArray) (i : Nat) : Nat := Id.run do
  for j in [i:ba.size] do if byte ba j == 0 then return j+1
  return ba.size

def gunzip (ba : ByteArray) : Option ByteArray := do
  let mut result := ByteArray.empty
  let mut j := 0
  for _ in [:ba.size / 10 + 1] do
    if byte ba j != 31 || byte ba (j+1) != 139 then break
    if byte ba (j+2) != 8 then failure
    let flags := byte ba (j+3)
    let mut k := j+10
    if flags &&& 4 != 0 then k := k + 2 + word ba k
    if flags &&& 8 != 0 then k := skipZ ba k
    if flags &&& 16 != 0 then k := skipZ ba k
    if flags &&& 2 != 0 then k := k+2
    let (rs,afterBlock) ← blocks ⟨ba,k*8⟩ result
    if afterBlock+8 > ba.size then failure
    result := rs
    j := afterBlock+8
  return result

def unpack (ba : ByteArray) : ByteArray :=
  if word ba 0 == 35615 then (gunzip ba).getD ByteArray.empty else ba

end Bed.Inflate
