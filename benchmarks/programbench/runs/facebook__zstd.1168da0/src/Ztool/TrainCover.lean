import Ztool.TrainCorpus
namespace Ztool.TrainCover
open Ztool.TrainCorpus

-- Features never straddle a sample boundary. Small chunks contribute their
-- whole value rather than disappearing when smaller than a requested d-mer.
def gram (s : Sample) (pos len : Nat) : UInt32 := Id.run do
  let n := min len 16
  let mut h := 2166136261 ^^^ UInt32.ofNat len
  for i in [:n] do
    let j := if len <= 16 then i else i*(len-1)/15
    h := (h ^^^ (s.atByte (pos+j)).toUInt32) * 16777619
  return h ^^^ (h >>> 16)

structure Sketch where
  keys : Array (Array Nat)
  freq : Array Nat
  step : Nat
  mask : Nat

def sampleKeys (s : Sample) (d step mask : Nat) : Array Nat := Id.run do
  let len := min d s.size
  let mut keys := #[]
  for j in [:(s.size-len)/step+1] do
    keys := keys.push ((gram s (j*step) len).toNat &&& mask)
  return keys

def sketch (samples : Array Sample) (d : Nat) (cfg : Config) : Sketch := Id.run do
  let size := samples.foldl (fun n s => n+s.size) 0
  let minStep := if cfg.method == .fast then max 1 cfg.accel else 1
  let step := max minStep (ceilDiv size 524288)
  let maxBits := if cfg.method == .fast then cfg.hashLog else 20
  let bits := min 19 (min maxBits (max 6 ((size/step*2+1).log2+1)))
  let buckets := 1 <<< bits
  let mut freq := Array.replicate buckets 0
  let mut seen := Array.replicate buckets 0
  let mut keys := #[]
  for s in samples do
    let ks := sampleKeys s d step (buckets-1)
    let epoch := keys.size+1
    for key in ks do
      if seen[key]?.getD 0 != epoch then
        seen := seen.setIfInBounds key epoch
        freq := freq.modify key (· + 1)
    keys := keys.push ks
  return ⟨keys, freq, step, buckets-1⟩

structure Span where
  sid : Nat
  pos : Nat
  len : Nat
  weight : Nat
  rate : Nat
  deriving Inhabited

def keyRange (first len d step : Nat) : Nat × Nat :=
  (ceilDiv first step, if len < d then 0 else (first+len-d)/step + 1)

def merit (count : Nat) := 1 + 8*(count-1)

-- Legacy discovery grows runs of recurrent anchors through short gaps.
-- Selectivity increases both anchor length and the number of independent
-- samples that must support an anchor. Unlike the fixed windows in COVER,
-- these candidate lengths and boundaries come from the pattern itself.
def recurringWindows (sk : Sketch) (keys : Array Nat) (size k d selectivity : Nat) :
    Array (Nat × Nat) := Id.run do
  let width := min d size
  let threshold := 2 + min 3 (selectivity/10)
  let gap := max sk.step (min (2*width) (k/8))
  let mut spans := #[]
  let mut start : Option Nat := none
  let mut last := 0
  for j in [:keys.size] do
    if (sk.freq[keys[j]?.getD 0]?.getD 0) >= threshold then
      let pos := j*sk.step
      if let some a := start then
        if pos - last > gap || pos+width-a > k then
          spans := spans.push (a,last+width-a)
          start := some pos
      else start := some pos
      last := pos
  if let some a := start then spans := spans.push (a,last+width-a)
  return spans

def fixedWindows (size k hop : Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for w in [:1 + ceilDiv (size-k) hop] do
    out := out.push (min (w*hop) (size-k), min size k)
  return out

-- Rank by distinct d-mer mass per occupied dictionary byte. Spans that
-- contain the same common gram many times do not get paid many times for it.
def candidates (samples : Array Sample) (sk : Sketch) (k d : Nat) (cfg : Config) :
    Array Span := Id.run do
  let mut spans := #[]
  let mut seen := Array.replicate sk.freq.size 0
  let bytes := samples.foldl (fun n s => n+s.size) 0
  let stride := max sk.step (ceilDiv bytes 131072)
  let hop := max stride (if cfg.method == .cover then k/2 else k)
  for i in [:samples.size] do
    let s := samples[i]?.getD default
    let keys := sk.keys[i]?.getD #[]
    let patterns := if cfg.method == .legacy then
        recurringWindows sk keys s.size k d cfg.selectivity
      else #[]
    let windows := if patterns.isEmpty then fixedWindows s.size k hop else patterns
    for (pos,len) in windows do
      let (a,b) := keyRange pos len (min d s.size) sk.step
      let mut weight := 0
      let epoch := spans.size + 1
      for j in [a:min b keys.size] do
        let key := keys[j]?.getD 0
        if seen[key]?.getD 0 != epoch then
          seen := seen.setIfInBounds key epoch
          weight := weight + merit (sk.freq[key]?.getD 0)
      let rate := (weight*1024)/(len+4)
      spans := spans.push ⟨i,pos,len,weight,rate⟩
  return spans.qsort fun a b =>
    a.rate > b.rate || (a.rate == b.rate && (a.sid < b.sid || (a.sid == b.sid && a.pos < b.pos)))

structure Selection where
  pieces : Array Span
  used : Array Bool
  size : Nat

-- Greedy marginal-coverage filter. Try good nonredundant spans first, then
-- revisit the less novel spans if space permits. Costs include the actual
-- clipping at the byte limit; only grams actually kept become covered.
def select (samples : Array Sample) (sk : Sketch) (cfg : Config) (k d budget : Nat) :
    Selection := Id.run do
  let spans := candidates samples sk k d cfg
  let mut used := Array.replicate sk.freq.size false
  let mut seen := Array.replicate sk.freq.size 0
  let mut pieces := #[]
  let mut size := 0
  for pass in [:2] do
    for i in [:spans.size] do
      if size >= budget then break
      let sp := spans[i]?.getD default
      let s := samples[sp.sid]?.getD default
      let keys := sk.keys[sp.sid]?.getD #[]
      let len := min sp.len (budget-size)
      let (a,b) := keyRange sp.pos len (min d s.size) sk.step
      let mut gain := 0
      let tag := pass*spans.size+i+1
      for j in [a:min b keys.size] do
        let key := keys[j]?.getD 0
        if !(used[key]?.getD false) && seen[key]?.getD 0 != tag then
          seen := seen.setIfInBounds key tag
          gain := gain + merit (sk.freq[key]?.getD 0)
      if gain > 0 && (pass == 1 || gain*3*sp.len >= sp.weight*len) then
        for j in [a:min b keys.size] do
          used := used.setIfInBounds (keys[j]?.getD 0) true
        pieces := pieces.push {sp with len := len}
        size := size + len
  return ⟨pieces, used, size⟩

def kValues (cfg : Config) : Array Nat := Id.run do
  if cfg.method == .legacy then return #[min cfg.maxSize (max 32 (16*max 1 cfg.selectivity))]
  if cfg.k != 0 then return #[cfg.k]
  let step := max 1 (1950 / max 1 cfg.steps)
  return (List.range (1950 / step + 1)).toArray.map (fun i => 50+i*step)

def dValues (cfg : Config) : Array Nat :=
  if cfg.method == .legacy then #[min 32 (max 3 cfg.selectivity)]
  else if cfg.d == 0 then #[6,8] else #[cfg.d]

def valid (cfg : Config) (k d : Nat) : Bool :=
  k >= d && k <= cfg.maxSize && d > 0 && cfg.percent > 0 && cfg.percent <= 100 &&
    (cfg.method != .fast || ((d == 6 || d == 8) && cfg.accel <= 10 &&
      cfg.hashLog <= 31 && cfg.hashLog > 0))

-- Stratified, bounded pilots allow every requested (k,d) combination to be
-- compared on a holdout without retraining on the entire input each time.
def pilot (src : Array Sample) (count bytes : Nat) : Array Sample := Id.run do
  let n := min count src.size
  let mut out := #[]
  for i in [:n] do
    let s := src[(i*src.size)/n]?.getD default
    let len := min s.size (max 16 (bytes/n))
    let off := ((i+1)*2654435761) % (s.size-len+1)
    out := out.push {s with start := s.start+off, size := len}
  return out

structure Params where
  k : Nat := 0
  d : Nat := 0
  invalid : Nat := 0
  score : Nat := 0
  deriving Inhabited

def choose (cfg : Config) (corpus : Corpus) : Params := Id.run do
  let ks := kValues cfg
  let ds := dValues cfg
  if ks.size == 1 && ds.size == 1 then
    let k := ks[0]?.getD 0
    let d := ds[0]?.getD 0
    return if valid cfg k d then ⟨k,d,0,0⟩ else ⟨0,0,1,0⟩
  let bytes := max 512 (min 12288 (786432/(ks.size*ds.size)))
  let train := pilot corpus.train 16 bytes
  let checkSet := pilot (if corpus.test.isEmpty then corpus.train else corpus.test) 12 (bytes/2)
  let budget := min (cfg.maxSize - 128) (max 64 ((train.foldl (fun n s => n+s.size) 0)*2/3))
  let mut best : Params := {}
  for d in ds do
    let sk := sketch train d cfg
    let checks := checkSet.map (fun s => sampleKeys s d sk.step sk.mask)
    for k in ks do
      if !(valid cfg k d) then
        best := {best with invalid := best.invalid+1}
      else
        let sel := select train sk cfg k d budget
        let mut hits := 0
        let mut tested := 0
        for obs in checks do
          let mut streak := 0
          for key in obs do
            if sel.used[key]?.getD false then
              streak := min 8 (streak+1)
              hits := hits + 8 + streak
            else streak := 0
            tested := tested+1
        let score := hits*(64+min 32 d)*65536 / max 1 tested
        if best.k == 0 || score > best.score then
          best := {best with k := k, d := d, score := score}
  return best

end Ztool.TrainCover
