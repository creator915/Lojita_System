import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeBits
import Br.EncodeHuffman
import Br.EncodeCommand
import Br.EncodeMath
import Br.EncodeContext
namespace Br.EncodeBlock

open Br.Types Br.EncodeBits Br.EncodeHuffman Br.EncodeCommand Br.EncodeMath Br.EncodeContext

private def byteAt (s : Octets) (i : Nat) : Nat := (s[i]?.getD 0).toNat

private def continuation (n : Nat) : Bool := n ≥ 128 && n < 192

/-- Estimate whether at least three quarters of the block are UTF-8 text.
    Zero bytes don't vote for text. -/
def mostlyUtf8 (s : Octets) (start n : Nat) : Bool := Id.run do
  let mut valid := 0
  let mut next := start
  let stop := min s.size (start+n)
  for i in [start:stop] do
    if i < next then continue
    let a := byteAt s i
    if a != 0 && a < 128 then valid := valid+1
    else if a ≥ 194 && a < 245 then
      let b := byteAt s (i+1)
      if !continuation b then continue
      let k := if a < 224 then 2 else if a < 240 then 3 else 4
      if i+k > stop then continue
      if k ≥ 3 && (!continuation (byteAt s (i+2)) || (a == 224 && b < 160)) then continue
      if k == 4 && (!continuation (byteAt s (i+3)) || (a == 240 && b < 144) || (a == 244 && b > 143)) then continue
      valid := valid+k
      next := i+k
  return 4*valid > 3*n

private def distanceFreqs (ts : Array Token) : Array (Nat × Nat) := Id.run do
  let sorted := (ts.filterMap (·.dist)).qsort (· < ·)
  let mut fs := #[]
  let mut prev := 0
  let mut count := 0
  for d in sorted do
    if d != prev && count != 0 then
      fs := fs.push (prev,count)
      count := 0
    prev := d
    count := count+1
  if count != 0 then fs := fs.push (prev,count)
  return fs

private def price (fs : Array (Nat × Nat)) (p : Params) (large : Bool) : Float := Id.run do
  let mut h := Array.replicate (p.alphabet large) 0
  let mut cost := 0
  for (d,count) in fs do
    let f := p.pack d
    cost := cost + count*f.width
    h := h.modify f.sym (·+count)
  return cost.toFloat + population h

def chooseParams (ts : Array Token) (large : Bool) : Params := Id.run do
  let fs := distanceFreqs ts
  if fs.all (fun pair => pair.1 < 16) then return ⟨3,120⟩
  let mut best : Params := {}
  let mut start := 0
  let mut bestCost := price fs best large
  for k in [0:4] do
    let mut msb := start
    for a in [start:16] do
      let p : Params := ⟨k,a <<< k⟩
      let cost := price fs p large
      if cost > bestCost then break
      bestCost := cost
      best := p
      msb := a
    start := msb/2
  return best

private def fixedCommandLens := Array.replicate 448 9 ++ Array.replicate 256 11
private def fixedDistanceLens := Array.replicate 64 6

private def fixedTree (w : Writer) (lengths : Array Nat) : Writer × Book :=
  (complex w lengths, canonical lengths)

/-- Serialize a nonempty compressed metablock (one block type per category, context-dependent entropy codes).
    The source and command positions refer to the entire stream. For a transformed
    static-word match, the caller supplies its actual and nominal lengths in
    Command. Cache is threaded across compressed blocks only. -/
def compressed (w : Writer) (quality lgwin : Nat) (src : Octets) (start n : Nat)
    (commands : Array Command) (last : Bool) (cache : Cache := {}) : Writer × Cache := Id.run do
  let (ts,h) := tokens commands start cache
  let large := lgwin > 24
  let p : Params := if quality ≥ 10 then chooseParams ts large else {}
  let ctx := if quality ≤ 3 then 0 else if quality ≤ 9 || mostlyUtf8 src start n then 2 else 3
  let wh := blockHeader w n last false
  let wh := (((wh.bits 3 0).bits 2 p.postBits).bits 4 (p.direct >>> p.postBits)).bits 2 ctx
  let fast := quality ≤ 2
  let fixed := fast && commands.size ≤ 128 && !large
  let ll := literalLayout src ts quality ctx start n
  let dl := distanceLayout ts p quality large
  let maps := putMap (putMap wh ll) dl
  let refine := fun h => if quality ≥ 4 then smoothHistogram h else h
  let (wl,lit) := putBooks maps (ll.hists.map refine) fast
  let (wc,cmd) := if fixed then fixedTree wl fixedCommandLens else
    storeTree wl (refine (ts.foldl (fun a t => bump a t.symbol) (Array.replicate 704 0))) fast
  let (wd,dist) := if fixed then
    let (next,book) := fixedTree wc fixedDistanceLens
    (next,#[book])
    else putBooks wc (dl.hists.map refine) fast
  let mut w := wd
  for t in ts do
    w := ((cmd.write w t.symbol).bits t.ins.width t.ins.extra).bits t.copy.width t.copy.extra
    for i in [t.literalStart:t.literalStart+t.insertLen] do
      let id := if lit.size == 1 then 0 else ll.mapping[idAt src i ctx]!
      w := lit[id]!.write w src[i]!.toNat
    if let some d := t.dist then
      let f := p.pack d
      w := (dist[dl.mapping[distanceId t]!]!.write w f.sym).bits f.width f.extra
  return (w,h)

end Br.EncodeBlock

