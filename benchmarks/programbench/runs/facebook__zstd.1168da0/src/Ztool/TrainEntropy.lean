import Ztool.Types
namespace Ztool.TrainEntropy
open Ztool.Types

-- All bits here are written low bit first. The probability descriptions are
-- forward streams, while the compressed Huffman weights are read backwards.
structure Bits where
  bytes : Data := #[]
  low : Nat := 0
  used : Nat := 0
  deriving Inhabited

def Bits.put (b : Bits) (v n : Nat) : Bits := Id.run do
  let word := b.low ||| ((v % (1 <<< n)) <<< b.used)
  let used := n + b.used
  let mut out := b.bytes
  for j in [:used/8] do out := out.push (UInt8.ofNat (word >>> (8*j)))
  return ⟨out, word >>> (8*(used/8)), used%8⟩

def Bits.finish (b : Bits) : Data :=
  if b.used == 0 then b.bytes else b.bytes.push (UInt8.ofNat b.low)

abbrev Counts := Array Nat

def countAt (xs : Counts) (i : Nat) := xs[i]?.getD 0

-- Reserve one state for *every* symbol, including unseen ones. Distribute
-- the spare states by differences of cumulative quotas (no rounding deficit).
def normalized (hist : Counts) (log : Nat) : Counts := Id.run do
  let extra := (1 <<< log) - hist.size
  let total := hist.foldl (· + · + 1) 0
  let mut counts := #[]
  let mut cumulative := 0
  let mut allocated := 0
  for n in hist do
    cumulative := cumulative + n + 1
    let quota := cumulative * extra / total
    counts := counts.push (1 + quota - allocated)
    allocated := quota
  return counts

-- RFC 8878 section 4.1.1. Because all counts are positive we never need
-- zero runs, nor the special negative count.
def describe (ns : Counts) (log : Nat) : Data := Id.run do
  let mut b := ({} : Bits).put (log-5) 4
  let mut left := 1 <<< log
  for n in ns do
    let sym := n + 1
    let w := (left + 1).log2
    let half := 1 <<< w
    let cut := 2*half - (left + 2)
    if sym < cut then b := b.put sym w
    else b := b.put (if sym < half then sym else sym + cut) (w+1)
    left := left - n
  return b.finish

structure Cell where
  symbol : Nat
  width : Nat
  base : Nat
  deriving Inhabited

def stateTable (ns : Counts) (log : Nat) : Array Cell := Id.run do
  let size := 1 <<< log
  let mut symbols := Array.replicate size 0
  let mut pos := 0
  let step := size / 2 + size / 8 + 3
  for i in [:ns.size] do
    for _ in [:countAt ns i] do
      symbols := symbols.setIfInBounds pos i
      pos := (pos + step) % size
  let mut next := ns
  let mut dt := #[]
  for symbol in symbols do
    let seq := countAt next symbol
    let width := log - seq.log2
    dt := dt.push {symbol := symbol, width := width, base := (seq <<< width) - size}
    next := next.setIfInBounds symbol (seq + 1)
  return dt

def inverseState (table : Array Cell) (symbol after : Nat) (terminal : Bool) : Nat := Id.run do
  for i in [:table.size] do
    let cell := table[i]?.getD default
    if cell.symbol == symbol &&
        (terminal || (cell.base <= after && after < cell.base + (1 <<< cell.width))) then
      return i
  return 0

-- Per-parity paths through the same automaton. The terminal symbols do not
-- write transitions; their lowest states require at least one bit to refill
-- and so signal the end correctly even on a byte boundary.
def compressWeights (ws : Counts) : Data := Id.run do
  let maxW := ws.foldl max 1
  let mut hist := Array.replicate (maxW+1) 0
  for w in ws do hist := hist.modify w (· + 1)
  let ns := normalized hist 5
  let dt := stateTable ns 5
  let mut bits : Bits := {}
  let mut even := 0
  let mut odd := 0
  for j in [:ws.size] do
    let i := ws.size - 1 - j
    let terminal := j < 2
    let after := if i % 2 == 0 then even else odd
    let pos := inverseState dt (countAt ws i) after terminal
    let cell := dt[pos]?.getD default
    if !terminal then bits := bits.put (after - cell.base) cell.width
    if i%2 == 0 then even := pos else odd := pos
  return describe ns 5 ++ (((bits.put odd 5).put even 5).put 1 1).finish

-- Make a complete frequency-partitioned prefix tree. Clamp the split rank
-- so each subtree can still finish with at most 11 bits, even for a single
-- hot literal. 'mass' is an exclusive prefix sum in descending count order.
def assignDepths (syms mass : Counts) (fuel lo hi : Nat) (depths : Counts) : Counts :=
  match fuel with
  | 0 => depths.setIfInBounds (countAt syms lo) 11
  | f+1 =>
    if hi <= lo+1 then depths.setIfInBounds (countAt syms lo) (11-(f+1)) else Id.run do
      let halfCap := 1 <<< f
      let first := max (lo+1) (hi-halfCap)
      let last := min (hi-1) (lo+halfCap)
      let target := countAt mass lo + countAt mass hi
      let mut split := first
      let mut best := target + 1
      for m in [first:last+1] do
        let twice := 2 * countAt mass m
        let delta := max twice target - min twice target
        if delta < best then
          split := m
          best := delta
      let left := assignDepths syms mass f lo split depths
      return assignDepths syms mass f split hi left

def literalTable (freq : Counts) : Data := Id.run do
  let syms := (List.range 256).mergeSort fun a b => countAt freq a >= countAt freq b
  let mut mass := #[0]
  let mut sum := 0
  for s in syms do
    sum := sum + countAt freq s + 1
    mass := mass.push sum
  let depths := assignDepths syms.toArray mass 11 0 256 (Array.replicate 256 0)
  let maxD := depths.foldl max 0
  let ws := (depths.extract 0 255).map (fun d => maxD+1-d)
  let packed := compressWeights ws
  -- The tag has only seven size bits. A balanced full-alphabet tree is
  -- always representable, irrespective of histogram.
  let packed := if packed.size < 128 then packed else compressWeights (Array.replicate 255 1)
  return #[UInt8.ofNat packed.size] ++ packed

structure Stats where
  lit : Counts := Array.replicate 256 0
  off : Counts := Array.replicate 32 0
  ml : Counts := Array.replicate 53 0
  ll : Counts := Array.replicate 36 0
  deriving Inhabited

def tables (s : Stats) : Data :=
  literalTable s.lit ++ describe (normalized s.off 6) 6 ++
    describe (normalized s.ml 6) 6 ++ describe (normalized s.ll 6) 6

end Ztool.TrainEntropy
