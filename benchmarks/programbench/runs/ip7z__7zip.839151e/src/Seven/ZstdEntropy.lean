import LojitaCtx.Posix.Types
namespace Seven.ZstdEntropy

abbrev Result := Except String

def invalid {α : Type} : Result α := .error "Data Error"

-- All cursors are absolute; byte and bit intervals are half-open.
def natByte (a : Array UInt8) (i : Nat) : Nat := (a[i]?.getD 0).toNat

def word (a : Array UInt8) (p width : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:width] do
    v := v ||| (natByte a (p+i) <<< (8*i))
  return v

def field (a : Array UInt8) (p width stop : Nat) : Result Nat :=
  if p + width ≤ stop && stop ≤ a.size then .ok (word a p width) else invalid

-- Read a little-endian bit field at a known-valid position. Reading high
-- padding in the last byte is harmless: it is masked away, not consumed.
def sliceBits (a : Array UInt8) (p n : Nat) : Nat :=
  if n == 0 then 0 else
  let shift := p % 8
  (word a (p / 8) ((shift+n+7)/8) >>> shift) &&& ((1 <<< n) - 1)

def forward (a : Array UInt8) (p n endBit : Nat) : Result Nat :=
  if p+n ≤ endBit then .ok (sliceBits a p n) else invalid

structure Rev where
  floorBit : Nat
  pos : Nat
  deriving Inhabited

def Rev.start (a : Array UInt8) (p stop : Nat) : Result Rev := do
  if stop ≤ p || a.size < stop then invalid else
  let last := natByte a (stop-1)
  if last == 0 then invalid else
  return ⟨8*p, 8*(stop-1) + last.log2⟩

def Rev.left (r : Rev) : Nat := r.pos - r.floorBit

def Rev.take (r : Rev) (a : Array UInt8) (n : Nat) : Result (Nat × Rev) :=
  if r.floorBit+n ≤ r.pos then
    let p := r.pos-n
    .ok (sliceBits a p n, {r with pos := p})
  else invalid

structure Cell where
  symbol : Nat
  bits : Nat
  base : Nat
  deriving Inhabited, Repr, BEq

structure Fse where
  log : Nat
  cells : Array Cell
  deriving Inhabited

def Fse.constant (sym : Nat) : Fse := ⟨0, #[⟨sym, 0, 0⟩]⟩

def Fse.cell (t : Fse) (s : Nat) : Result Cell :=
  match t.cells[s]? with
  | some c => .ok c
  | none => invalid

def advance (a : Array UInt8) (r : Rev) (c : Cell) : Result (Nat × Rev) := do
  let (v, r) ← r.take a c.bits
  return (c.base+v, r)

-- A normalized probability is represented by P+1, so the special
-- low-probability marker (-1) is distinct from a one-cell regular symbol.
def mass (v : Nat) : Nat := if v == 0 then 1 else v-1

def makeFse (log : Nat) (freq : Array Nat) : Result Fse := do
  if log < 5 || log > 9 then return ← invalid
  let size := 1 <<< log
  if freq.foldl (fun n v => n + mass v) 0 != size then return ← invalid
  if (freq.foldl (fun n v => if v == 1 then n else n+1) 0) < 2 then return ← invalid
  let mut top := size
  let mut symbols := Array.replicate size 0
  for sym in [:freq.size] do
    if freq[sym]! == 0 then
      top := top - 1
      symbols := symbols.set! top sym
  -- One cycle of the specified odd stride visits each table slot once.
  let stride := size/2 + size/8 + 3
  let mut slots : Array Nat := #[]
  for i in [:size] do
    let s := (i*stride) % size
    if s < top then slots := slots.push s
  let mut k := 0
  for sym in [:freq.size] do
    for _ in [:freq[sym]! - 1] do
      symbols := symbols.set! slots[k]! sym
      k := k+1
  let mut rank := freq.map mass
  let mut cells : Array Cell := #[]
  for sym in symbols do
    let v := rank[sym]!
    let bits := log - v.log2
    cells := cells.push ⟨sym, bits, (v <<< bits)-size⟩
    rank := rank.set! sym (v+1)
  return ⟨log, cells⟩

-- Distribution headers advance forwards. Counts up to remaining+1 are
-- truncated-binary integers, with short values distinguished by the low bits.
def readFse (a : Array UInt8) (p stop maxLog maxSymbols : Nat) :
    Result (Fse × Nat) := do
  if p ≥ stop || stop > a.size then return ← invalid
  let endBit := stop*8
  let log := (natByte a p &&& 15) + 5
  if log > maxLog || log > 9 then return ← invalid
  let mut bit := 8*p + 4
  let mut remaining := 1 <<< log
  let mut freq : Array Nat := #[]
  for _ in [:maxSymbols] do
    if remaining == 0 then break
    if freq.size ≥ maxSymbols then return ← invalid
    let n := (remaining+1).log2
    let half := 1 <<< n
    let short := 2*half - (remaining+2)
    let lo ← forward a bit n endBit
    bit := bit + n
    let mut v := lo
    if lo ≥ short then
      let high ← forward a bit 1 endBit
      bit := bit+1
      if high != 0 then v := lo+half-short
    if mass v > remaining then return ← invalid
    remaining := remaining - mass v
    freq := freq.push v
    if v == 1 then
      for _ in [:maxSymbols+1] do
        let more ← forward a bit 2 endBit
        bit := bit+2
        if freq.size+more > maxSymbols then return ← invalid
        for _ in [:more] do freq := freq.push 1
        if more < 3 then break
  if remaining != 0 then return ← invalid
  return (← makeFse log freq, (bit+7)/8)

end Seven.ZstdEntropy
