import Br.Words
namespace Br.HqMatch

/-- A zero wire length denotes an ordinary history or raw-prefix reference. -/
structure Hit where
  len : Nat
  dist : Nat
  wire : Nat := 0
  deriving Inhabited, Repr

structure AtPos where
  hits : Array Hit := #[]
  step : Nat := 1
  deriving Inhabited

-- Conservative with default distance parameters even for a large-window caller.
def distanceLimit : Nat := 0x3fffffc

def window (lgwin : Nat) : Nat := (1 <<< (max 10 (min 30 lgwin))) - 16

-- Keep costs bounded even for a caller with an enormous dictionary or window.
-- A link and a bucket head encode (position + 1); zero is not a position.
structure Chain where
  heads : Array Nat
  prev : Array Nat
  shift : UInt32
  deriving Inhabited

def newChain (capacity : Nat) : Chain :=
  let n := max capacity 1
  let bits := min 17 (max 1 (n.log2 + 1))
  ⟨Array.replicate (1 <<< bits) 0, Array.replicate n 0, (32-bits).toUInt32⟩

@[inline] private def slot (c : Chain) (a : Array UInt8) (i : Nat) : Nat :=
  let x := a[i]!.toUInt32 ||| (a[i+1]!.toUInt32 <<< 8) ||| (a[i+2]!.toUInt32 <<< 16)
  ((x * 0x1e35a7bd) >>> c.shift).toNat

private def put (c : Chain) (a : Array UInt8) (p : Nat) : Chain := Id.run do
  if p+2 ≥ a.size then return c
  let k := slot c a p
  let old := c.heads[k]!
  return ⟨c.heads.set! k (p+1), c.prev.set! (p % c.prev.size) old, c.shift⟩

def rawChain (dict : Array UInt8) : Chain := Id.run do
  let cap := min (1 <<< 20) dict.size
  let mut chain := newChain cap
  for p in [dict.size-cap:dict.size] do chain := put chain dict p
  return chain

def historyChain (src : Array UInt8) (win : Nat) : Chain :=
  newChain (min src.size (min win (1 <<< 21)))

-- Bounds are independently clamped for the two buffers. Reading ahead in the
-- input is intentional: it tests exactly the periodicity of an overlapping copy.
private def lcp (a : Array UInt8) (i : Nat) (b : Array UInt8) (j lim : Nat) : Nat := Id.run do
  let n := min lim (min (a.size-i) (b.size-j))
  for k in [:n] do
    if a[i+k]! != b[j+k]! then return k
  return n

-- RFC 9841 §3.2: the raw dictionary is *outside* the current window.
-- For decoder interoperability we never straddle its end in one command:
-- a following history reference can encode the continuation separately.

/-- Verify a particular cached distance; never interpret a static distance here. -/
def lengthAt (dict src : Array UInt8) (win p d lim : Nat) : Nat :=
  let back := min win p
  if d == 0 || d > distanceLimit then 0
  else if d ≤ back then lcp src p src (p-d) lim
  else if d ≤ back + dict.size then lcp src p dict (back+dict.size-d) lim
  else 0

/-- Probe nearest first; a farther uncached distance of no greater length is
    dominated in the first-pass model. Cached distances are also checked by DP. -/
private def search (raw : Bool) (c : Chain) (dict src : Array UInt8)
    (win p lim depth nice : Nat) (start : Array Hit) : Array Hit := Id.run do
  let buf := if raw then dict else src
  if lim < 3 || buf.size < 3 then return start
  let back := min win p
  let lower := if raw then buf.size - c.prev.size else p - min back c.prev.size
  let mut link := c.heads[slot c src p]!
  let mut hits := start
  let mut best := 2
  let mut spent := 0
  for _ in [:depth] do
    if link == 0 then break
    let j := link-1
    if j < lower then break
    let dist := if raw then back + (dict.size-j) else p-j
    if dist ≤ distanceLimit then
      -- A losing candidate normally costs just one byte comparison.
      if j+best < buf.size && buf[j+best]! == src[p+best]! then
        let n := lcp src p buf j lim
        spent := spent + n+1
        if n > best then
          hits := hits.push ⟨n, dist, 0⟩
          best := n
          if n == lim || n ≥ nice then break
        if spent ≥ 8*nice then break
    link := c.prev[j % c.prev.size]!
  return hits

private def addWord (base : Nat) (ws : Array Hit) (m : Br.Words.Match) : Array Hit := Id.run do
  let d := m.distance base
  if d > distanceLimit then return ws
  let hit : Hit := ⟨m.outputLength, d, m.copyLength⟩
  for i in [:ws.size] do
    let w := ws[i]!
    if w.len == hit.len then
      if d < w.dist || (d == w.dist && hit.wire < w.wire) then return ws.set! i hit
      else return ws
  return ws.push hit

structure Block where
  atPos : Array AtPos
  mass : Nat
  longest : Nat
  deriving Inhabited

/-- Build the match graph once per bounded tile, for both cost passes. Interior
    points of a long exact match are sparsely indexed, not repeatedly extended. -/
def collect (quality win base stop : Nat) (dict src : Array UInt8)
    (ix : Option Br.Words.Index) (raw hist : Chain) (sparse : Bool := false) : Block × Chain := Id.run do
  let depth := if sparse then 12 else if quality ≥ 11 then 64 else 28
  let nice := if quality ≥ 11 then 128 else 88
  let stride := if sparse then 4 else 1
  let mut evs := Array.replicate (stop-base) ({step := stride} : AtPos)
  let mut chain := hist
  let mut mass := 0
  let mut longest := 0
  let mut p := base
  for _ in [:stop-base] do
    if p ≥ stop then break
    let lim := stop-p
    let mut hits := search false chain dict src win p lim depth nice #[]
    if dict.size ≥ 3 && (hits.back?.map Hit.len).getD 0 < nice then
      hits := search true raw dict src win p lim depth nice hits
    let mut n := hits.foldl (fun n m => max n m.len) 0
    if n < 32 && lim ≥ 4 then
      if let some idx := ix then
        let words := Br.Words.foldMatches idx src p #[] (fun ws m =>
          if m.outputLength ≤ lim then addWord (min win p + dict.size) ws m else ws)
        for w in words do
          hits := hits.push w
          n := max n w.len
    -- Leave the last few alignments available for an overlapping next match.
    -- On a nearly uniform tile scout at a stride, but still *index* every
    -- skipped byte, so an unaligned repeated region can be found later.
    let step := if n ≥ nice then n - 3 else if n == 0 then min stride lim else 1
    if !hits.isEmpty then
      evs := evs.set! (p-base) ⟨hits, step⟩
      mass := mass+n
      longest := max longest n
    if step == 1 then
      chain := put chain src p
    else
      for k in [:min 8 step] do chain := put chain src (p+k)
      for k in [8:step-8:8] do chain := put chain src (p+k)
      for k in [max 8 (step-8):step] do chain := put chain src (p+k)
    p := p + step
  return (⟨evs,mass,longest⟩, chain)

end Br.HqMatch

