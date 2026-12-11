import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeBits
import Br.EncodeHuffman
import Br.EncodeCommand
import Br.EncodeMath
namespace Br.EncodeContext

open Br.Types Br.EncodeBits Br.EncodeHuffman Br.EncodeCommand Br.EncodeMath

private def ascii0 : Array Nat := #[
  0,0,0,0,0,0,0,0,0,4,4,0,0,4,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  8,12,16,12,12,20,12,16,24,28,12,12,32,12,36,12,
  44,44,44,44,44,44,44,44,44,44,32,32,24,40,28,12,
  12,48,52,52,52,48,52,52,52,48,52,52,52,52,52,48,
  52,52,52,52,52,48,52,52,52,52,52,24,12,28,12,12,
  12,56,60,60,60,56,60,60,60,56,60,60,60,60,60,56,
  60,60,60,60,60,56,60,60,60,60,60,24,12,28,12,0]

private def utf8high (p : Nat) : Nat :=
  if p < 128 then ascii0[p]! else (if p < 192 then 0 else 2) + p%2

private def utf8low (b : Nat) : Nat :=
  if b < 33 || (b ≥ 127 && b < 224) then 0 else if b ≥ 224 then 2
  else if b ≥ 97 && b ≤ 122 then 3
  else if (b ≥ 65 && b ≤ 90) || (b ≥ 48 && b ≤ 57) then 2 else 1

private def signedClass (p : Nat) : Nat :=
  if p == 0 then 0 else if p < 16 then 1 else if p < 64 then 2 else if p < 128 then 3
  else if p < 192 then 4 else if p < 240 then 5 else if p < 255 then 6 else 7

def idAt (src : Octets) (pos mode : Nat) : Nat :=
  let p := if pos == 0 then 0 else src[pos-1]!.toNat
  let q := if pos < 2 then 0 else src[pos-2]!.toNat
  if mode == 3 then 8*signedClass p + signedClass q
  else if mode == 2 then utf8high p ||| utf8low q
  else if mode == 1 then p/4 else p%64

structure Layout where
  mapping : Array Nat
  hists : Array (Array Nat)
  deriving Inhabited

private def addHist (a b : Array Nat) : Array Nat := a.zipWith (·+·) b

private structure Group where
  hist : Array Nat
  count : Nat
  cost : Float
  empty : Bool
  deriving Inhabited

private def delta (a b : Group) : Float :=
  let joint := if a.empty then b.cost else if b.empty then a.cost else population (addHist a.hist b.hist)
  joint - a.cost - b.cost + 0.5 * (xlog a.count + xlog b.count - xlog (a.count+b.count))

/-- Agglomerate the context histograms by change in coding cost. Cache the
    pair scores: merging two groups affects only pairs incident to them. -/
def cluster (hs : Array (Array Nat)) : Layout := Id.run do
  let n := hs.size
  let initial := Array.range n
  let mut gs := hs.map fun h => ({hist := h, count := 1, empty := h.all (· == 0), cost := population h} : Group)
  let total := hs.foldl addHist (Array.replicate (hs[0]?.getD #[]).size 0)
  if (nonzeros total).size ≤ 1 || (gs.filter fun g => !g.empty).size ≤ 1 then
    return ⟨Array.replicate n 0, #[total]⟩
  let mut owner := initial
  let mut active := initial
  let mut scores := Array.replicate (n*n) 0.0
  for i in [0:n] do
    for j in [i+1:n] do scores := scores.set! (i*n+j) (delta gs[i]! gs[j]!)
  for _ in [0:n-1] do
    let mut best := 0.0
    let mut a := n
    let mut b := n
    for ii in [0:active.size] do
      let i := active[ii]!
      for jj in [ii+1:active.size] do
        let j := active[jj]!
        let v := scores[i*n+j]!
        if v < best - 0.000001 || (a < n && (v-best).abs < 0.000001 && j-i < b-a) then
          a := i
          b := j
          best := v
    if a == n then break
    let ga := gs[a]!
    let gb := gs[b]!
    let hist := if ga.empty then gb.hist else if gb.empty then ga.hist else addHist ga.hist gb.hist
    let g : Group := ⟨hist,ga.count+gb.count,population hist,ga.empty && gb.empty⟩
    gs := gs.set! a g
    active := active.filter (· != b)
    owner := owner.map fun id => if id == b then a else id
    for j in active do
      if j != a then scores := scores.set! ((min a j)*n+max a j) (delta gs[j]! g)
  if active.size == 1 then return ⟨Array.replicate n 0,#[total]⟩
  let mut idxs := Array.replicate n n
  let mut mapping := #[]
  let mut hists := #[]
  let mut last := owner[0]!
  for h in hs do
    if h.any (· != 0) then
      let mut best := population (addHist gs[last]!.hist h) - gs[last]!.cost
      for j in active do
        let cost := population (addHist gs[j]!.hist h) - gs[j]!.cost
        if cost < best - 0.000001 then
          best := cost
          last := j
    let id := idxs[last]!
    if id == n then
      mapping := mapping.push hists.size
      idxs := idxs.set! last hists.size
      hists := hists.push h
    else
      mapping := mapping.push id
      hists := hists.modify id (fun base => addHist base h)
  return ⟨mapping,hists⟩

private def byteClass (v : UInt8) : Nat := if v < 128 then 0 else if v < 192 then 1 else 2

/-- Estimate the dependence of successive byte classes, using short samples
    so that context selection is cheap even for a large metastream. -/
private def countModels (s : Octets) (start n q : Nat) : Nat := Id.run do
  if n < 64 then return 1
  let mut h0 := #[0,0,0]
  let mut h2 := Array.replicate 2 #[0,0,0]
  let mut h3 := Array.replicate 3 #[0,0,0]
  let mut count := 0
  for k in [0:(n-64)/4096+1] do
    let off := start+k*4096
    let mut prev := byteClass s[off]!
    for j in [off+1:off+64] do
      let v := byteClass s[j]!
      h0 := bump h0 v
      h2 := h2.modify (if prev == 1 then 1 else 0) (fun h => bump h v)
      h3 := h3.modify prev (fun h => bump h v)
      count := count+1
      prev := v
  let h1c := entropy h0
  let h2c := h2.foldl (fun c h => c+entropy h) 0
  let h3c := h3.foldl (fun c h => c+entropy h) 0
  let gain := count.toFloat * 0.2
  if q ≥ 7 && h2c-h3c > gain && h1c-h3c > gain then return 3
  return if h1c-h2c > gain then 2 else 1

def literalLayout (src : Octets) (ts : Array Token) (q ctx start n : Nat) : Layout := Id.run do
  let count := if q ≥ 10 then 64 else if q < 5 then 1 else countModels src start n q
  let map := (Array.range 64).map fun id =>
    if count == 64 then id else if count == 1 || id ≥ 4 then 0
    else if count == 3 then 1+id/2 else id/2
  let mut hs := Array.replicate count (Array.replicate 256 0)
  for t in ts do
    for j in [t.literalStart:t.literalStart+t.insertLen] do
      let id := if count == 1 then 0 else map[idAt src j ctx]!
      hs := hs.modify id (fun h => bump h src[j]!.toNat)
  if count == 64 then return cluster hs
  return ⟨map,hs⟩

def distanceId (t : Token) : Nat := min 3 (copyBases[t.copy.sym]! + t.copy.extra - 2)

def distanceLayout (ts : Array Token) (p : Params) (q : Nat) (large : Bool) : Layout := Id.run do
  let useContext := q ≥ 10
  let mut hs := Array.replicate (if useContext then 4 else 1) (Array.replicate (p.alphabet large) 0)
  for t in ts do
    if let some d := t.dist then
      let id := if useContext then distanceId t else 0
      hs := hs.modify id (fun h => bump h (p.pack d).sym)
  if useContext then return cluster hs
  return ⟨#[0,0,0,0],hs⟩

private def countField (w : Writer) (n : Nat) : Writer :=
  if n ≤ 1 then w.bits 1 0 else
    let nb := (n-1).log2
    ((w.bits 1 1).bits 3 nb).bits nb (n-1)

private def mtf (map : Array Nat) (size : Nat) : Array Nat := Id.run do
  let mut table := Array.range size
  let mut out := #[]
  for id in map do
    let i := table.idxOf id
    out := out.push i
    for j in [0:i] do table := table.set! (i-j) table[i-j-1]!
    table := table.set! 0 id
  return out

def putMap (w : Writer) (layout : Layout) : Writer := Id.run do
  let mut w := countField w layout.hists.size
  if layout.hists.size ≤ 1 then return w
  let map := mtf layout.mapping layout.hists.size
  let mut run := 0
  let mut maxRun := 0
  for v in map do
    run := if v == 0 then run+1 else 0
    maxRun := max maxRun run
  let maxBits := min 6 maxRun.log2
  w := if maxBits == 0 then w.bits 1 0 else (w.bits 1 1).bits 4 (maxBits-1)
  let mut hist := Array.replicate (layout.hists.size+maxBits) 0
  let mut fields := #[]
  run := 0
  for i in [0:map.size+1] do
    let v := map[i]?.getD (layout.hists.size+1)
    if v == 0 then run := run+1
    else
      if run != 0 then
        let k := run.log2
        hist := bump hist k
        fields := fields.push (k,k,run)
        run := 0
      if i < map.size then
        hist := bump hist (v+maxBits)
        fields := fields.push (v+maxBits,0,0)
  let (w',code) := storeTree w hist
  w := w'
  for (s,k,e) in fields do w := (code.write w s).bits k e
  return w.bits 1 1

def putBooks (w : Writer) (hs : Array (Array Nat)) (fast : Bool) : Writer × Array Book := Id.run do
  let mut w := w
  let mut bs := #[]
  for h in hs do
    let (next,b) := storeTree w h fast
    w := next
    bs := bs.push b
  return (w,bs)

end Br.EncodeContext

