import LojitaCtx.Posix.Types
namespace Br.ContextCluster

abbrev Histogram := Array Nat
/-- Sorted (alphabet symbol, multiplicity) pairs. Empty contexts are common. -/
abbrev Sparse := Array (Nat × Nat)

def packHistogram (h : Histogram) : Sparse := Id.run do
  let mut s := #[]
  for i in [0:h.size] do
    if h[i]! != 0 then s := s.push (i,h[i]!)
  return s

def plus (a b : Sparse) : Sparse := Id.run do
  if a.isEmpty then return b
  if b.isEmpty then return a
  let mut i := 0
  let mut j := 0
  let mut s := #[]
  for _ in [0:a.size+b.size] do
    if i == a.size then return s ++ b.extract j b.size
    if j == b.size then return s ++ a.extract i a.size
    let x := a[i]!
    let y := b[j]!
    if x.1 < y.1 then
      s := s.push x
      i := i + 1
    else if x.1 > y.1 then
      s := s.push y
      j := j + 1
    else
      s := s.push (x.1,x.2+y.2)
      i := i + 1
      j := j + 1
  return s

/-- Costs are in units of 2^-20 bits. Integer arithmetic keeps the merge and
    tie comparisons deterministic; no transcendental library in the encoder. -/
def unitCost : Nat := 1048576

private def calcLog (n : Nat) : Nat := Id.run do
  if n ≤ 1 then return 0
  let k := n.log2
  if n == 1 <<< k then return k * unitCost
  let mut x := (n <<< 29) >>> k
  let mut v := k
  for _ in [0:20] do
    x := (x*x) >>> 29
    v := 2*v
    if x ≥ 1 <<< 30 then
      x := x >>> 1
      v := v+1
  return v

private def smallLogs := (Array.range 513).map calcLog

private def logQ (n : Nat) : Nat :=
  if n < 513 then smallLogs[n]! else calcLog n

private def entropyTerm (n : Nat) : Nat := n * logQ n

/-- Estimated bits to describe the symbol population AND to code its data.
    For the four simple tree shapes use their payload path lengths directly;
    for bigger alphabets estimate a depth population including interior zero
    runs (but not trailing alphabet padding). -/
def population (s : Sparse) : Nat := Id.run do
  let k := s.size
  if k ≤ 1 then return 12*unitCost
  let total := s.foldl (fun n p => n+p.2) 0
  if k == 2 then return (20+total)*unitCost
  if k == 3 then
    return (28+2*total - s.foldl (fun n p => max n p.2) 0)*unitCost
  if k == 4 then
    let cs := (s.map Prod.snd).qsort (· < ·)
    let t := cs[0]! + cs[1]!
    return (37+total+t+min (t+cs[2]!) (cs[2]!+cs[3]!))*unitCost
  let mut lens := Array.replicate 18 0
  let mut size := 0
  let mut maxDepth := 0
  let mut next := 0
  let mut extra := 0
  let mut data := 0
  let logTotal := logQ total
  for (sym,c) in s do
    let z := sym - next
    next := sym+1
    if z < 3 then
      size := size+z
      lens := lens.modify 0 (·+z)
    else
      let digits := (z-2).log2 / 3 + 1
      size := size+digits
      lens := lens.modify 17 (·+digits)
      extra := extra + 3*digits
    let bits := logTotal - logQ c
    data := data + c*bits
    let d := min 15 ((bits + unitCost/2) / unitCost)
    maxDepth := max maxDepth d
    lens := lens.modify d (·+1)
    size := size+1
  let depthData := entropyTerm size - lens.foldl (fun n c => n + entropyTerm c) 0
  return data + (18+2*maxDepth+extra)*unitCost + max (size*unitCost) depthData

structure Groups where
  contextMap : Array Nat
  histograms : Array Histogram
  deriving Inhabited

private structure Group where
  symbols : Sparse
  pop : Nat
  /-- Number of original context IDs, not the number of literal observations. -/
  members : Nat := 1
  epoch : Nat := 0
  deriving Inhabited

private def mergeGain (a b : Group) : Nat :=
  let joint := if a.symbols.isEmpty then b.pop else if b.symbols.isEmpty then a.pop
               else population (plus a.symbols b.symbols)
  let mapBits := (entropyTerm (a.members+b.members)
                - (entropyTerm a.members + entropyTerm b.members)) / 2
  a.pop+b.pop+mapBits-joint

private def assign (raw : Array Sparse) (gs : Array Group) : Array Nat := Id.run do
  let mut prev := 0
  let mut ids := #[]
  for h in raw do
    if !h.isEmpty then
      let mut best := prev
      let mut add := population (plus h gs[best]!.symbols)
      let mut base := gs[best]!.pop
      for j in [0:gs.size] do
        if j == best || gs[j]!.members == 0 then continue
        let v := population (plus h gs[j]!.symbols)
        if v+base < add+gs[j]!.pop then
          best := j
          base := gs[j]!.pop
          add := v
      prev := best
    ids := ids.push prev
  return ids

/-- Merge while there is a positive estimated saving. Only the pairs
    incident on a changed cluster need a new population cost. After merging,
    reassign each original population to its least expensive book (an empty
    context carries forward the preceding assignment), then number books in
    context-map order, rebuilding their actual populations. -/
def cluster (hist : Array Histogram) : Groups := Id.run do
  let m := hist.size
  if m == 0 then return ⟨#[],#[]⟩
  let raw := hist.map packHistogram
  let active := (Array.range m).filter fun i => !raw[i]!.isEmpty
  -- An empty population always has positive gain with the only live one.
  if active.size ≤ 1 then
    return ⟨Array.replicate m 0, #[hist[active[0]?.getD 0]!]⟩
  let mut gs := raw.map fun h => ({symbols := h, pop := population h} : Group)
  let mut gain := Array.replicate (m*m) 0
  for i in [0:m] do
    for j in [i+1:m] do gain := gain.set! (i*m+j) (mergeGain gs[i]! gs[j]!)
  for step in [0:m-1] do
    let mut bi := 0
    let mut bj := 0
    let mut high := 0
    let mut age := 0
    for i in [0:m] do
      if gs[i]!.members == 0 then continue
      for j in [i+1:m] do
        if gs[j]!.members == 0 then continue
        let g := gain[i*m+j]!
        let t := max gs[i]!.epoch gs[j]!.epoch
        if g > high || (g == high && g != 0 && (j-i < bj-bi || (j-i == bj-bi && t < age))) then
          age := t
          high := g
          bi := i
          bj := j
    if high == 0 then break
    let a := gs[bi]!
    let b := gs[bj]!
    let h := plus a.symbols b.symbols
    gs := (gs.set! bj ⟨#[],0,0,0⟩).set! bi ⟨h,population h,a.members+b.members,step+1⟩
    for j in [0:m] do
      if j != bi && gs[j]!.members != 0 then
        gain := gain.set! ((min bi j)*m+max bi j) (mergeGain gs[bi]! gs[j]!)
  let ids := if (gs.filter (fun g => g.members != 0)).size == 1 then Array.replicate m 0 else assign raw gs
  let mut seen := Array.replicate m m
  let mut actual : Array Histogram := #[]
  let mut cm := #[]
  for i in [0:m] do
    let j := ids[i]!
    let mut book := seen[j]!
    if book == m then
      book := actual.size
      seen := seen.set! j book
      actual := actual.push hist[i]!
    else if !raw[i]!.isEmpty then
      actual := actual.modify book fun a =>
        raw[i]!.foldl (fun h p => h.modify p.1 (·+p.2)) a
    cm := cm.push book
  return ⟨cm,actual⟩

end Br.ContextCluster

