import Ztool.Types
import Ztool.TrainCorpus
import Ztool.TrainCover
import Ztool.TrainEntropy
namespace Ztool.TrainBuilder
open Ztool.Types Ztool.TrainCorpus Ztool.TrainCover Ztool.TrainEntropy

-- Keep the shortest high-priority prefix of the selection that retains the
-- requested fraction of the held-out feature hits.
def shrinkPieces (c : Corpus) (sk : Sketch) (sel : Selection) (d pct : Nat) : Array Span := Id.run do
  let tests := pilot (if c.test.isEmpty then c.train else c.test) 64 65536
  let mut mass := Array.replicate sk.freq.size 0
  let mut target := 0
  for s in tests do
    for key in sampleKeys s d sk.step sk.mask do
      if sel.used[key]?.getD false then
        mass := mass.modify key (· + 1)
        target := target + 1
  if target == 0 then return sel.pieces
  let mut got := 0
  for i in [:sel.pieces.size] do
    let sp := sel.pieces[i]?.getD default
    let s := c.train[sp.sid]?.getD default
    let keys := sk.keys[sp.sid]?.getD #[]
    let (a,b) := keyRange sp.pos sp.len (min d s.size) sk.step
    for j in [a:min keys.size b] do
      let key := keys[j]?.getD 0
      got := got + countAt mass key
      mass := mass.setIfInBounds key 0
    if got*100 >= target*(100-pct) then return sel.pieces.extract 0 (i+1)
  return sel.pieces

def history (c : Corpus) (cfg : Config) (p : Params) : Data := Id.run do
  let sk := sketch c.train p.d cfg
  let selection := select c.train sk cfg p.k p.d cfg.maxSize
  let pieces := match cfg.shrink with
    | none => selection.pieces
    | some pct => shrinkPieces c sk selection p.d pct
  let mut buf := #[]
  -- The best pieces are nearest the end, hence reachable with small offsets.
  for t in [:pieces.size] do
    let sp := pieces[pieces.size-1-t]?.getD default
    let s := c.train[sp.sid]?.getD default
    for j in [:sp.len] do buf := buf.push (s.atByte (sp.pos+j))
  if buf.size < 9 then
    let s := c.train[0]?.getD default
    for j in [:9-buf.size] do buf := buf.push (s.atByte (j % max 1 s.size))
  return buf

def literalCode (n : Nat) : Nat :=
  if n < 16 then n else if n < 24 then 16+(n-16)/2
  else if n < 32 then 20+(n-24)/4 else if n < 48 then 22+(n-32)/8
  else if n < 64 then 24 else min 35 (19+n.log2)

def matchCode (len : Nat) : Nat :=
  let n := len-3
  if n < 32 then n else if n < 40 then 32+(n-32)/2
  else if n < 48 then 36+(n-40)/4 else if n < 64 then 38+(n-48)/8
  else if n < 96 then 40+(n-64)/16 else if n < 128 then 42 else min 52 (36+n.log2)

def address (bytes : Data) (pos bits : Nat) : Nat :=
  let x := (getLE bytes pos 4).toUInt32
  (((x ^^^ (x >>> 16)) * 2654435761) >>> (32-bits).toUInt32).toNat

structure Model where
  stats : Stats
  distances : Counts
  noisy : Bool

-- A small dictionary-only match parser estimates the literal, length, and
-- distance populations on held-out bytes. Confirm byte equality after every
-- hash lookup. Smoothed literals include a background count for matched bytes.
def model (c : Corpus) (body : Data) : Model := Id.run do
  let bits := min 18 (max 6 ((body.size+1).log2+1))
  let mut index := Array.replicate (1 <<< bits) 0
  for j in [:body.size-3] do index := index.setIfInBounds (address body j bits) (j+1)
  let mut lit := Array.replicate 256 0
  -- Advertise only offset codes needed to reach this history from a
  -- maximum-size block. Do not demand a large-window decoder for a small dict.
  let maxOffsetCode := min 31 (body.size+131072+3).log2
  let mut off := Array.replicate (maxOffsetCode+1) 0
  let mut ll := Array.replicate 36 0
  let mut ml := Array.replicate 53 0
  let mut dist := Array.replicate (1+min 32768 body.size) 0
  let mut literals := 0
  let mut total := 0
  for s in pilot (if c.test.isEmpty then c.train else c.test) 256 262144 do
    let mut next := 0
    let mut run := 0
    let mut prev := 0
    total := total+s.size
    for pos in [:s.size] do
      let byte := (s.atByte pos).toNat
      let mut unmatched := false
      if pos >= next then
        let entry := if pos+4 <= s.size then index[address s.bytes (s.start+pos) bits]?.getD 0 else 0
        let j := entry-1
        let mut len := 0
        if entry > 0 then
          for t in [:min (body.size-j) (s.size-pos)] do
            if (s.atByte (pos+t)) != body[j+t]?.getD 0 then break
            len := len+1
        if len >= 4 then
          let delta := body.size+pos-j
          let oc := if prev == delta && run > 0 then 0 else min 31 (delta+3).log2
          off := off.modify oc (· + 1)
          ll := ll.modify (literalCode run) (· + 1)
          ml := ml.modify (matchCode len) (· + 1)
          if pos < 128 && delta < dist.size then dist := dist.modify delta (· + 1)
          next := pos+len
          run := 0
          prev := delta
        else
          unmatched := true
          run := run+1
          literals := literals+1
      lit := lit.modify byte (· + (if unmatched then 8 else 1))
  let peak := lit.foldl max 0
  let sum := lit.foldl (· + ·) 0
  return ⟨⟨lit,off,ml,ll⟩,dist,
    literals < 64 || 16*literals < total || peak*10 > 9*sum || peak*96 < sum⟩

def repeatBytes (freq : Counts) (contentSize : Nat) : Data := Id.run do
  let mut used : Array Nat := #[]
  let mut bs := #[]
  for _ in [:3] do
    let mut best := 1
    let mut score := 0
    for n in [1:min contentSize freq.size] do
      let tie := if n == 1 then 3 else if n == 4 then 2 else if n == 8 then 1 else 0
      let w := countAt freq n * 4 + tie
      if !used.contains n && w > score then
        best := n
        score := w
    used := used.push best
    bs := bs ++ leBytes best 4
  return bs

structure Built where
  bytes : Data
  noisy : Bool

def build (c : Corpus) (cfg : Config) (p : Params) : Except String Built := do
  let body := history c cfg p
  let m := model c body
  let entropy := tables m.stats
  let room := cfg.maxSize - (20 + entropy.size)
  if room < 9 then throw "Destination buffer is too small"
  let content := body.extract (body.size-room) body.size
  let payload := entropy ++ repeatBytes m.distances content.size ++ content
  let id := if cfg.dictID == 0 then 32768 + (xxh64 payload).toNat % (2147483648 - 32768)
            else cfg.dictID
  return ⟨leBytes 0xec30a437 4 ++ leBytes id 4 ++ payload, m.noisy⟩

end Ztool.TrainBuilder
