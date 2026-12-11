import Ztool.Types

namespace Ztool.EncBits

open Ztool.Types

-- Bits arrive least significant first; keep strictly less than a byte pending.
structure Writer where
  bytes : Data := #[]
  remBits : Nat := 0
  fill : Nat := 0
  deriving Inhabited

def put (w : Writer) (value count : Nat) : Writer := Id.run do
  let v := w.remBits ||| ((value % (1 <<< count)) <<< w.fill)
  let size := w.fill + count
  let mut out := w.bytes
  for i in [:size/8] do
    out := out.push (UInt8.ofNat (v >>> (8*i)))
  return ⟨out, v >>> (size/8*8), size%8⟩

def finish (w : Writer) : Data :=
  w.bytes.push (UInt8.ofNat (w.remBits ||| (1 <<< w.fill)))

-- Each row partitions a symbol's successor-state space with its siblings.
structure Row where
  sym : Nat := 0
  width : Nat := 0
  base : Nat := 0
  deriving Inhabited, Repr

structure Alphabet where
  logSize : Nat
  rows : Array Row
  first : Array Nat
  -- byTarget[symbol * rows.size + successor] = the unique predecessor
  byTarget : Array Nat
  deriving Inhabited

-- RFC 8878 sections 3.1.1.3.2.2 and 4.1. Generate the permutation over
-- *all* slots, filling only the slots not reserved for low probabilities.
def fromCounts (logSize : Nat) (counts : Array Int) : Alphabet := Id.run do
  let n := 1 <<< logSize
  let mut syms := Array.replicate n 0
  let mut hi := n
  let mut spread : Array Nat := #[]
  for s in [:counts.size] do
    let f := counts[s]?.getD 0
    if f < 0 then
      hi := hi-1
      syms := syms.set! hi s
    else
      for _ in [:f.toNat] do spread := spread.push s
  let step := n / 2 + n / 8 + 3
  let mut j := 0
  for k in [:n] do
    let i := k * step % n
    if i < hi then
      syms := syms.set! i (spread[j]?.getD 0)
      j := j+1
  let mut rank := counts.map Int.natAbs
  let mut first := Array.replicate counts.size n
  let mut inv := Array.replicate (counts.size * n) 0
  let mut rows : Array Row := #[]
  for i in [:n] do
    let s := syms[i]?.getD 0
    let r := rank[s]?.getD 1
    rank := rank.set! s (r+1)
    if first[s]?.getD n == n then first := first.set! s i
    -- The dyadic interval rooted at r is stretched to end in [n,2*n).
    let width := logSize - r.log2
    let base := (r <<< width) - n
    rows := rows.push ⟨s, width, base⟩
    for x in [base:base+(1 <<< width)] do
      inv := inv.set! (s*n+x) i
  return ⟨logSize, rows, first, inv⟩

def literalAlphabet : Alphabet :=
  fromCounts 6 #[4,3,2,2,2,2,2,2,2,2,2,2,2,1,1,1,
                 2,2,2,2,2,2,2,2,2,3,2,1,1,1,1,1,-1,-1,-1,-1]

def matchAlphabet : Alphabet :=
  fromCounts 6 (#[1,4,3,2,2,2,2,2,2] ++ Array.replicate 37 1 ++ Array.replicate 7 (-1))

def offsetAlphabet : Alphabet :=
  fromCounts 5 (#[1,1,1,1,1,1,2,2,2] ++ Array.replicate 15 1 ++ Array.replicate 5 (-1))

structure Code where
  sym : Nat
  extra : Nat
  bits : Nat
  deriving Inhabited, Repr

def lenCode (v short first : Nat) (widths : Array Nat) : Code := Id.run do
  if v < first then return ⟨short + v - first, 0, 0⟩
  let mut base := first
  for j in [:widths.size] do
    let k := widths[j]?.getD 0
    let limit := base+(1 <<< k)
    if v < limit then return ⟨short+j, v-base, k⟩
    base := limit
  return ⟨0,0,0⟩

def literalCode (n : Nat) : Code :=
  lenCode n 16 16 #[1,1,1,1,2,2,3,3,4,6,7,8,9,10,11,12,13,14,15,16]

def matchCode (n : Nat) : Code :=
  lenCode n 32 35 #[1,1,1,1,2,2,3,3,4,4,5,7,8,9,10,11,12,13,14,15,16]

def offsetCode (v : Nat) : Code := ⟨v.log2, v - (1 <<< v.log2), v.log2⟩

structure Seq where
  litLen : Nat
  matchLen : Nat
  offValue : Nat
  deriving Repr, Inhabited

-- For RLE the implicit state is zero and there are no state bits.
structure Stream where
  alpha : Alphabet
  constant : Bool := false

def Stream.prior (t : Stream) (sym target : Nat) (last : Bool) (w : Writer) : Nat × Writer :=
  if t.constant then (0, w)
  else if last then (t.alpha.first[sym]?.getD 0, w)
  else
    let p := t.alpha.byTarget[sym*t.alpha.rows.size + target]?.getD 0
    let r := t.alpha.rows[p]?.getD default
    (p, put w (target - r.base) r.width)

def Stream.width (t : Stream) : Nat := if t.constant then 0 else t.alpha.logSize

def sequenceCount (n : Nat) : Data :=
  if n < 128 then #[UInt8.ofNat n]
  else if n < 0x7f00 then #[UInt8.ofNat ((n >>> 8)+128), UInt8.ofNat n]
  else #[255] ++ leBytes (n-0x7f00) 2

def seqSection (qs : Array Seq) : Data := Id.run do
  let mut header := sequenceCount qs.size
  if qs.isEmpty then return header
  let q₀ := qs[0]?.getD default
  let l₀ := (literalCode q₀.litLen).sym
  let m₀ := (matchCode q₀.matchLen).sym
  let o₀ := q₀.offValue.log2
  -- A constant alphabet costs one byte to transmit. Use it only if there
  -- are enough symbols, or if its offset lies outside the predefined table.
  let lR := qs.size > 2 && qs.all (fun q => (literalCode q.litLen).sym == l₀)
  let mR := qs.size > 2 && qs.all (fun q => (matchCode q.matchLen).sym == m₀)
  let oR := (qs.size > 2 || o₀ > 28) && qs.all (fun q => q.offValue.log2 == o₀)
  header := header.push (UInt8.ofNat ((if lR then 64 else 0) +
      (if oR then 16 else 0) + (if mR then 4 else 0)))
  if lR then header := header.push (UInt8.ofNat l₀)
  if oR then header := header.push (UInt8.ofNat o₀)
  if mR then header := header.push (UInt8.ofNat m₀)
  let lt : Stream := ⟨literalAlphabet,lR⟩
  let mt : Stream := ⟨matchAlphabet,mR⟩
  let ot : Stream := ⟨offsetAlphabet,oR⟩
  let mut w : Writer := {}
  let mut ls := 0
  let mut ms := 0
  let mut os := 0
  for j in [:qs.size] do
    let q := qs[qs.size-1-j]?.getD default
    let l := literalCode q.litLen
    let m := matchCode q.matchLen
    let o := offsetCode q.offValue
    let (oi,w₁) := ot.prior o.sym os (j == 0) w
    let (mi,w₂) := mt.prior m.sym ms (j == 0) w₁
    let (li,w₃) := lt.prior l.sym ls (j == 0) w₂
    os := oi
    ms := mi
    ls := li
    w := put (put (put w₃ l.extra l.bits) m.extra m.bits) o.extra o.bits
  return header ++ finish (put (put (put w ms mt.width) os ot.width) ls lt.width)

end Ztool.EncBits
