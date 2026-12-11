import Ztool.Types
import Ztool.EncBits
namespace Ztool.SeqEncode
open Ztool.Types Ztool.EncBits

structure Model where
  stream : Stream
  mode : Nat
  description : Data

def hist (symbols : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate (1 + symbols.foldl max 0) 0
  for s in symbols do out := out.modify s (· + 1)
  return out

-- Quantize the empirical distribution. Every observed symbol receives at
-- least one state; assign the residual states by largest representation error.
def normalize (h : Array Nat) (log : Nat) : Array Int := Id.run do
  let total := h.foldl (·+·) 0
  let size := 2^log
  let mut counts := h.map fun n => if n == 0 then 0 else max 1 (n*size/total)
  let mut sum := counts.foldl (·+·) 0
  for _ in [:size+h.size] do
    if sum == size then break
    let plus := sum < size
    let mut best : Option (Nat × Int) := none
    for i in [:h.size] do
      let c := counts[i]?.getD 0
      if c > 0 && (plus || c > 1) then
        let x : Int := Int.ofNat ((h[i]?.getD 0)*size) - Int.ofNat (c*total)
        let score := if plus then x else -x
        if best.all (fun b => score > b.2) then best := some (i,score)
    let some (idx,_) := best | break
    counts := counts.modify idx (fun c => if plus then c+1 else c-1)
    sum := if plus then sum+1 else sum-1
  return (counts.zip h).map fun (n,f) => if n == 1 && f*size <= total then -1 else Int.ofNat n

def describe (ns : Array Int) (log : Nat) : Data := Id.run do
  let mut w := put {} (log-5) 4
  let mut left := 2^log
  let mut i := 0
  for _ in [:ns.size] do
    if i>=ns.size || left==0 then break
    let n := ns[i]?.getD 0
    let sym := (n+1).toNat
    let bits := (left+1).log2
    let cut := 2^(bits+1) - (left+2)
    w := if sym<cut then put w sym bits else put w (if sym<2^bits then sym else sym+cut) (bits+1)
    i := i+1
    left := left - n.natAbs
    if n==0 then
      let mut zeros := 0
      for j in [i:ns.size] do
        if ns[j]?.getD 0 != 0 then break
        zeros := zeros+1
      i := i+zeros
      for _ in [:zeros/3] do w := put w 3 2
      w := put w (zeros%3) 2
  return if w.fill==0 then w.bytes else w.bytes.push w.remBits.toUInt8

def cost (a : Alphabet) (symbols : Array Nat) : Nat := Id.run do
  let mut state := a.first[symbols.back?.getD 0]?.getD 0
  let mut bits := a.logSize
  for j in [1:symbols.size] do
    let sym := symbols[symbols.size-1-j]?.getD 0
    state := a.byTarget[sym*a.rows.size+state]?.getD 0
    let row := a.rows[state]?.getD default
    bits := bits+row.width
  return bits

def choose (pre : Alphabet) (symbols : Array Nat) (maxLog : Nat) : Model := Id.run do
  let h := hist symbols
  let first := symbols[0]?.getD 0
  if symbols.all (· == first) then return ⟨⟨pre,true⟩,1,#[first.toUInt8]⟩
  let mut best := (⟨⟨pre,false⟩,0,#[]⟩ : Model)
  let mut bestSize := if h.size > pre.first.size then 0x7fffffff else cost pre symbols
  let used := h.foldl (fun n c => n+(if c>0 then 1 else 0)) 0
  for log in [5:maxLog+1] do
    if 2^log >= used then
      let ns := normalize h log
      let desc := describe ns log
      let model := fromCounts log ns
      let score := cost model symbols + desc.size*8
      if score < bestSize then
        best := ⟨⟨model,false⟩,2,desc⟩
        bestSize := score
  return best

def sectionData (qs : Array Seq) : Data := Id.run do
  if qs.size < 16 then return seqSection qs
  let ls := qs.map fun q => literalCode q.litLen
  let ms := qs.map fun q => matchCode q.matchLen
  let os := qs.map fun q => offsetCode q.offValue
  let l := choose literalAlphabet (ls.map Code.sym) 8
  let m := choose matchAlphabet (ms.map Code.sym) 8
  let o := choose offsetAlphabet (os.map Code.sym) 7
  let header := (sequenceCount qs.size).push ((l.mode*64+o.mode*16+m.mode*4).toUInt8)
  let mut w : Writer := {}
  let mut sl := 0
  let mut sm := 0
  let mut so := 0
  for j in [:qs.size] do
    let i := qs.size-1-j
    let a := ls[i]?.getD default
    let b := ms[i]?.getD default
    let c := os[i]?.getD default
    let (so',w1) := o.stream.prior c.sym so (j==0) w
    let (sm',w2) := m.stream.prior b.sym sm (j==0) w1
    let (sl',w3) := l.stream.prior a.sym sl (j==0) w2
    so := so'
    sm := sm'
    sl := sl'
    w := put (put (put w3 a.extra a.bits) b.extra b.bits) c.extra c.bits
  return header ++ l.description ++ o.description ++ m.description ++ finish (put (put (put w sm m.stream.width) so o.stream.width) sl l.stream.width)

end Ztool.SeqEncode
