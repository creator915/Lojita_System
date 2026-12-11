import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeBits
import Br.EncodeCommand
import Br.EncodeHuffman
import Br.EncodeBlock
import Br.ContextBook
import Br.ContextMap
import Br.ContextCluster
namespace Br.ContextEncode

open Br.Types Br.EncodeBits Br.EncodeCommand Br.EncodeHuffman Br.ContextCluster

private def contextAt (src : Octets) (mode pos : Nat) : Nat :=
  let p1 := if pos == 0 then 0 else src[pos-1]!
  let p2 := if pos < 2 then 0 else src[pos-2]!
  Br.ContextMap.literalContext mode p1 p2

private def frequencies (ts : Array Token) : Sparse := Id.run do
  let ds := (ts.filterMap (·.dist)).qsort (· < ·)
  let mut fs := #[]
  let mut last := 0
  let mut count := 0
  for d in ds do
    if d != last && count != 0 then
      fs := fs.push (last,count)
      count := 0
    last := d
    count := count+1
  if count != 0 then fs := fs.push (last,count)
  return fs

private def price (p : Params) (fs : Sparse) (large : Bool) : Nat := Id.run do
  let mut h := Array.replicate (p.alphabet large) 0
  let mut extra := 0
  for (d,n) in fs do
    let f := p.pack d
    h := h.modify f.sym (·+n)
    extra := extra + n*f.width
  return population (packHistogram h) + extra * unitCost

/-- Favor more direct codes at equal estimated cost. Carry the density
    reached with k postfix bits into the search with k+1 bits. -/
private def choose (ts : Array Token) (large : Bool) : Params := Id.run do
  let fs := frequencies ts
  if fs.all (fun x => x.1 < 16) then return ⟨3,120⟩
  let mut best : Params := {}
  let mut low := price best fs large
  let mut start := 0
  for k in [0:4] do
    let mut last := start
    for a in [start:16] do
      let p : Params := ⟨k,a <<< k⟩
      let cost := price p fs large
      if cost > low then break
      best := p
      low := cost
      last := a
    start := last / 2
  return best

private def literalGroups (src : Octets) (ts : Array Token) (mode : Nat) : Groups := Id.run do
  let mut hist := Array.replicate (64*256) 0
  for t in ts do
    for i in [t.literalStart:t.literalStart+t.insertLen] do
      let c := contextAt src mode i
      hist := bump hist (256*c+src[i]!.toNat)
  return cluster ((Array.range 64).map (fun i => hist.extract (256*i) (256*(i+1))))

private def distContext (t : Token) : Nat :=
  -- Length classes 0,1,2 stand for nominal copies of 2,3,4 bytes.
  min 3 t.copy.sym

private def distanceGroups (ts : Array Token) (p : Params) (large : Bool) : Groups := Id.run do
  let size := p.alphabet large
  let mut hist := Array.replicate (4*size) 0
  for t in ts do
    if let some d := t.dist then hist := bump hist (size*distContext t+(p.pack d).sym)
  return cluster ((Array.range 4).map (fun i => hist.extract (size*i) (size*(i+1))))

private def writeBooks (w : Writer) (g : Groups) : Writer × Array Book := Id.run do
  let mut w := w
  let mut books := #[]
  for h in g.histograms do
    let (next,b) := Br.ContextBook.store w h true
    books := books.push b
    w := next
  return (w,books)

private def writeTokens (w : Writer) (lgwin : Nat) (src : Octets) (start n : Nat)
    (ts : Array Token) (last : Bool) : Writer := Id.run do
  let large := lgwin > 24
  let p := choose ts large
  let mode := if Br.EncodeBlock.mostlyUtf8 src start n then 2 else 3
  let l := literalGroups src ts mode
  let d := distanceGroups ts p large
  let commandsHist := ts.foldl (fun a t => bump a t.symbol) (Array.replicate 704 0)
  let wh := blockHeader w n last false
  let wh := (((wh.bits 3 0).bits 2 p.postBits).bits 4 (p.direct >>> p.postBits)).bits 2 mode
  let wl := Br.ContextMap.writeMap wh l.contextMap l.histograms.size
  let wd := Br.ContextMap.writeMap wl d.contextMap d.histograms.size
  let (wl,lb) := writeBooks wd l
  let (wc,cb) := Br.ContextBook.store wl commandsHist true
  let (wd,db) := writeBooks wc d
  let mut w := wd
  for t in ts do
    w := ((cb.write w t.symbol).bits t.ins.width t.ins.extra).bits t.copy.width t.copy.extra
    for i in [t.literalStart:t.literalStart+t.insertLen] do
      let b := lb[l.contextMap[contextAt src mode i]!]!
      w := b.write w src[i]!.toNat
    if let some code := t.dist then
      let f := p.pack code
      let b := db[d.contextMap[distContext t]!]!
      w := (b.write w f.sym).bits f.width f.extra
  return w

/-- Serialize a nonempty compressed metablock. The high quality path keeps one
    block type per category, clustering its 64 literal and 4 distance context
    populations. LZ decisions, command fields, and cache updates come unchanged
    from the caller's commands and Br.EncodeCommand.tokens. -/
def compressed (w : Writer) (quality lgwin : Nat) (src : Octets) (start n : Nat)
    (commands : Array Command) (last : Bool) (cache : Cache := {}) : Writer × Cache :=
  if quality < 10 then Br.EncodeBlock.compressed w quality lgwin src start n commands last cache
  else
    let t := tokens commands start cache
    (writeTokens w lgwin src start n t.1 last, t.2)

end Br.ContextEncode

