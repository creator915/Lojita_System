import Ztool.Types
namespace Ztool.Entropy

open Ztool.Types

abbrev Result := Except String
def formatError : String := "Data corruption detected"

@[inline] def octet (d : Data) (p : Nat) : Nat := (d[p]?.getD 0).toNat

-- Extract an already bounds-checked, little-endian field at a bit offset.
@[inline] def field (d : Data) (bit n : Nat) : Nat :=
  if n == 0 then 0 else
  let p := bit / 8
  let k := bit % 8
  let bytes :=
    if k+n ≤ 8 then octet d p
    else if k+n ≤ 16 then octet d p + (octet d (p+1) <<< 8)
    else getLE d p ((k+n+7)/8)
  (bytes >>> k) % (1 <<< n)

structure Rev where
  src : Data
  first : Nat
  left : Nat
  deriving Inhabited

def reverseStream (src : Data) (start stop : Nat) : Result Rev := do
  if stop > src.size || start ≥ stop then throw formatError
  let b := octet src (stop-1)
  if b == 0 then throw formatError
  return ⟨src, start, (stop-1-start)*8 + b.log2⟩

@[inline] def Rev.take (r : Rev) (n : Nat) : Result (Nat × Rev) := do
  if n > r.left then throw formatError
  let left := r.left-n
  return (field r.src (r.first*8+left) n, {r with left})

-- Prefix-code lookup may look ahead past the *beginning* of the stream.
-- Only lookup pads; consuming the chosen codeword still needs real bits.
@[inline] def Rev.peek (r : Rev) (n : Nat) : Nat :=
  let k := min r.left n
  field r.src (r.first*8+r.left-k) k <<< (n-k)

structure Cell where
  symbol : Nat
  bits : Nat
  base : Nat
  deriving Inhabited, Repr

structure Fse where
  log : Nat := 0
  cells : Array Cell := #[]
  deriving Inhabited

def Fse.one (sym : Nat) : Fse := ⟨0, #[⟨sym, 0, 0⟩]⟩

@[inline] def Fse.lookup (t : Fse) (state : Nat) : Result Cell :=
  match t.cells[state]? with
  | none => .error formatError
  | some c => .ok c

-- Scatter positive counts in step order, reserving a suffix for -1 counts.
-- Then assign the transition intervals to each symbol in sorted-state order.
def buildFse (log : Nat) (counts : Array Int) : Result Fse := do
  if log < 5 || log > 9 || counts.size > 256 then throw formatError
  let size := 1 <<< log
  let mut total := 0
  let mut nonzero := 0
  let mut high := size
  let mut syms := Array.replicate size 0
  let mut next : Array Nat := #[]
  for i in [:counts.size] do
    let c := counts[i]?.getD 0
    if c < -1 then throw formatError
    total := total + c.natAbs
    if total > size then throw formatError
    if c != 0 then nonzero := nonzero+1
    if c == -1 then
      high := high-1
      syms := syms.setIfInBounds high i
    next := next.push c.natAbs
  if total != size || nonzero < 2 then throw formatError
  let stride := size/2 + size/8 + 3
  let mut slots : Array Nat := #[]
  for i in [:size] do
    let j := (i*stride) % size
    if j < high then slots := slots.push j
  let mut k := 0
  for i in [:counts.size] do
    for _ in [:(counts[i]?.getD 0).toNat] do
      syms := syms.setIfInBounds (slots[k]?.getD 0) i
      k := k+1
  let mut cells : Array Cell := #[]
  for sym in syms do
    let n := next[sym]?.getD 0
    let bits := log - n.log2
    cells := cells.push ⟨sym, bits, (n <<< bits) - size⟩
    next := next.setIfInBounds sym (n+1)
  return ⟨log, cells⟩

private def forward (d : Data) (bit stop n : Nat) : Result (Nat × Nat) :=
  if bit+n > stop*8 then .error formatError
  else .ok (field d bit n, bit+n)

-- Probability counts are truncated binary fields, read forwards. A decoded
-- count of zero is followed by a base-three continuation run of more zeros.
def readFse (d : Data) (p stop maxLog maxSym : Nat) : Result (Fse × Nat) := do
  if p ≥ stop || stop > d.size || maxSym > 255 then throw formatError
  let log := 5 + octet d p % 16
  if log > maxLog || log > 9 then throw formatError
  let mut rem := 1 <<< log
  let mut bit := p*8 + 4
  let mut counts : Array Int := #[]
  for _ in [:maxSym+1] do
    if rem == 0 then break
    if counts.size > maxSym then throw formatError
    let lowBits := (rem+1).log2
    let cut := (1 <<< (lowBits+1)) - rem - 2
    let (v,b) ← forward d bit stop lowBits
    bit := b
    let mut code := v
    if v ≥ cut then
      let (extra,b') ← forward d bit stop 1
      bit := b'
      if extra == 1 then code := v + (1 <<< lowBits) - cut
    let c := (Int.ofNat code) - 1
    if c.natAbs > rem then throw formatError
    counts := counts.push c
    rem := rem - c.natAbs
    if c == 0 then
      for _ in [:maxSym+1] do
        let (z,b') ← forward d bit stop 2
        bit := b'
        if counts.size + z > maxSym+1 then throw formatError
        for _ in [:z] do counts := counts.push 0
        if z != 3 then break
  if rem != 0 then throw formatError
  return (← buildFse log counts, (bit+7)/8)

end Ztool.Entropy
