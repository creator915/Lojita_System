import Ztool.Types
import Ztool.HuffBits

namespace Ztool.HuffFse
open Ztool.Types Ztool.HuffBits

/-- Each present weight gets a slot. Allocate the remaining slots by largest
deficit against the empirical distribution (comparing numerators exactly). -/
private def normalize (obs : Array Nat) (t : Nat) : Array Nat := Id.run do
  let total := obs.foldl (· + ·) 0
  let mut ns := obs.map (min 1)
  let assigned := ns.foldl (· + ·) 0
  for _ in [:t-assigned] do
    let mut best := 0
    for s in [:obs.size] do
      if obs[s]! != 0 && (obs[best]! == 0 ||
          obs[s]! * t + ns[best]! * total > obs[best]! * t + ns[s]! * total) then
        best := s
    ns := ns.modify best (· + 1)
  return ns

/-- Forward truncated-binary value in the inclusive range 0..hi. Short
values occupy one less bit; long values must avoid those same low bits. -/
private def putProb (w : Writer) (v hi : Nat) : Writer :=
  let small := hi.log2
  let half := 1 <<< small
  let shortCount := 2 * half - (hi + 1)
  if v < shortCount then put w v small
  else put w (if v < half then v else v + shortCount) (small + 1)

private def tableHeader (ns : Array Nat) (accuracy : Nat) : Data := Id.run do
  let mut w := put {} (accuracy - 5) 4
  let mut left := 1 <<< accuracy
  let mut skipTo := 0
  for s in [:ns.size] do
    if left == 0 then break
    if s < skipTo then continue
    let n := ns[s]!
    -- Only positive counts and true zeroes, no reserved low-probability slots.
    w := putProb w (n + 1) (left + 1)
    left := left - n
    if n == 0 then
      let mut more := 0
      for i in [s+1:ns.size] do
        if ns[i]! != 0 then break
        more := more + 1
      for _ in [:more/3] do w := put w 3 2
      w := put w (more % 3) 2
      skipTo := s + more + 1
  return align w

/-- For each symbol, collect its decoder states in increasing order. -/
private def stateRows (ns : Array Nat) (t : Nat) : Array (Array Nat) := Id.run do
  let mut syms := Array.replicate t 0
  let step := t / 2 + t / 8 + 3
  let mut p := 0
  for s in [:ns.size] do
    for _ in [:ns[s]!] do
      syms := syms.set! p s
      p := (p + step) % t
  let mut rows : Array (Array Nat) := Array.replicate ns.size #[]
  for st in [:t] do rows := rows.modify syms[st]! (·.push st)
  return rows

private def body (weights ns : Array Nat) (accuracy : Nat) : Data := Id.run do
  let t := 1 <<< accuracy
  let rows := stateRows ns t
  let mut w : Writer := {}
  let mut even := 0
  let mut odd := 0
  for back in [:weights.size] do
    let i := weights.size - (back + 1)
    let sym := weights[i]!
    let states := rows[sym]!
    let isEven := i % 2 == 0
    -- Final state for each parity just names its symbol. Rank zero has
    -- positive decoding width (0 < ns[sym] < t), so termination is by overflow.
    let mut st := states[0]!
    if back >= 2 then
      let x := t + (if isEven then even else odd)
      -- Current rank r covers all successors with (t+next) >> k = ns[sym]+r.
      -- The unique k is the one normalizing the quotient into [n, 2*n).
      let n := ns[sym]!
      let k := (x / n).log2
      let r := (x >>> k) - n
      st := states[r]!
      w := put w (x % (1 <<< k)) k
    if isEven then even := st else odd := st
  return close (put (put w odd accuracy) even accuracy)

/-- Return a complete length-prefixed FSE weight description at precision
5 or 6, or none if it cannot fit the format. -/
def fseDescription (weights : Array Nat) (accuracy : Nat) : Option Data := Id.run do
  if (accuracy != 5 && accuracy != 6) || weights.size < 2 || weights.size > 255 then return none
  let mut obs := Array.replicate 12 0
  for s in weights do
    if s > 11 then return none
    obs := obs.modify s (· + 1)
  -- A valid table needs two nonzero probabilities, even for a constant message.
  if obs.any (· == weights.size) then
    let extra := if obs[0]! == 0 then 0 else 1
    obs := obs.set! extra 1
  let ns := normalize obs (1 <<< accuracy)
  let payload := tableHeader ns accuracy ++ body weights ns accuracy
  if payload.size >= 128 then return none
  return some (#[UInt8.ofNat payload.size] ++ payload)

def directDescription (weights : Array Nat) : Option Data := Id.run do
  if weights.isEmpty || weights.size > 128 then return none
  let mut out := #[UInt8.ofNat (127 + weights.size)]
  for p in [:(weights.size + 1)/2] do
    let hi := weights[2*p]!
    let lo := weights[2*p+1]?.getD 0
    if hi > 11 || lo > 11 then return none
    out := out.push (UInt8.ofNat (16 * hi + lo))
  return some out

private def shorter : Option Data → Option Data → Option Data
  | none, b => b
  | a, none => a
  | some a, some b => if a.size ≤ b.size then some a else some b

def describe (weights : Array Nat) : Option Data :=
  let direct := directDescription weights
  if weights.size ≤ 6 then direct
  else shorter (shorter direct (fseDescription weights 5)) (fseDescription weights 6)

end Ztool.HuffFse
