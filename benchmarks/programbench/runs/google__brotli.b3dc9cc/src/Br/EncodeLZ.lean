import LojitaCtx.Posix.Types
import Br.Types
import Br.EncodeCommand
namespace Br.EncodeLZ

open Br.Types Br.EncodeCommand

/-- Address is the zero-based transformed-word id (not a backward distance). -/
structure WordMatch where
  produced : Nat
  nominal : Nat
  address : Nat
  deriving Inhabited, Repr

/-- A pure lookup on the stream captured by the caller: source position, bytes
    remaining in this parsing slice, length of our current best match. -/
abbrev WordFinder := Nat → Nat → Nat → Option WordMatch
def noWords : WordFinder := fun _ _ _ => none

private structure Candidate where
  len : Nat := 0
  dist : Nat := 0
  nominal : Option Nat := none
  score : Nat := 0
  deriving Inhabited

private structure Index where
  head : Array Nat
  prev : Array Nat
  base : Nat
  mask : Nat
  bits : Nat
  five : Bool
  deriving Inhabited

private def indexFor (base stop q : Nat) (five : Bool := false) : Index :=
  let bits := if q < 5 then 16 else min 17 (max 5 (stop-base).log2)
  let slots := 1 <<< bits
  ⟨Array.replicate slots 0, Array.replicate (stop-base) 0, base, slots-1,bits,five⟩

private def hashAt (s : Octets) (p : Nat) (idx : Index) : Nat :=
  let v := s[p]!.toNat ||| (s[p+1]!.toNat <<< 8) ||| (s[p+2]!.toNat <<< 16) ||| (s[p+3]!.toNat <<< 24)
  if idx.five then
    let raw := v.toUInt64 ||| ((s[p+4]?.getD 0).toUInt64 <<< 32)
    let h := (raw <<< 24) * (0x1E35A7BD1E35A7BD : UInt64)
    (h >>> (64-idx.bits).toUInt64).toNat
  else
    let h := v.toUInt32 * (506832829 : UInt32)
    (h >>> (32-idx.bits).toUInt32).toNat

private def Index.record (idx : Index) (s : Octets) (p : Nat) : Index :=
  if p+3 ≥ s.size || p < idx.base then idx else
  let key := hashAt s p idx
  let previous := idx.head[key]!
  {idx with head := idx.head.set! key (p+1), prev := idx.prev.setIfInBounds (p-idx.base) previous}

private def Index.fill (idx : Index) (s : Octets) (start stop : Nat) : Index := Id.run do
  let mut idx := idx
  for i in [start:stop] do idx := idx.record s i
  return idx

structure DictionaryIndex where
  data : Octets
  private idx : Index
  deriving Inhabited

def prepareDictionary (s : Octets) (q : Nat) : DictionaryIndex :=
  let base := s.size - (1 <<< 22)
  if q ≤ 2 then ⟨#[],indexFor 0 0 q⟩ else
  ⟨s,(indexFor base s.size q true).fill s base (s.size-7)⟩

private def countEqual (a : Octets) (i : Nat) (b : Octets) (j n : Nat) : Nat := Id.run do
  for k in [0:n] do
    if a[i+k]! != b[j+k]! then return k
  return n

private def choose (c : Candidate) (h : Cache) (len dist : Nat) (wordLen : Option Nat)
    (isLast : Bool := false) : Candidate :=
  let score := 4096 + 135*len + (if isLast && dist == h.a then 15 else 0) -
    (if isLast && dist == h.a then 0 else 30*dist.log2)
  if score > c.score then ⟨len,dist,wordLen,score⟩ else c

private def atDistance (best : Candidate) (h : Cache) (src : Octets) (pos n window dist minLen : Nat)
    (recent : Bool := false) : Candidate :=
  if dist == 0 || dist > pos || dist > window || n < minLen ||
      src[pos]! != src[pos-dist]! then best
  else
    let len := countEqual src (pos-dist) src pos n
    if len < minLen then best else choose best h len dist none recent

private def searchIndex (cand : Candidate) (h : Cache) (idx : Index) (history src : Octets)
    (pos n window effort : Nat) (isDict : Bool) (zeroSlot : Bool := false) : Candidate := Id.run do
  let key := hashAt src pos idx
  let mut cur := idx.head[key]!
  let mut best := cand
  let maxBack := min pos window
  for _ in [0:effort] do
    if cur == 0 then
      if zeroSlot && pos > 0 then best := atDistance best h src pos n window pos 4
      break
    let p := cur-1
    if !isDict && p+window < pos then break
    let limit := if isDict then min n (history.size-p) else n
    let distance := if isDict then maxBack + history.size-p else pos-p
    if distance > 0 && distance < (1 <<< 30) && limit ≥ 4 &&
        (best.len < 5 || (best.len ≤ limit && history[p+best.len-1]! == src[pos+best.len-1]!)) then
      let len := countEqual history p src pos limit
      if len ≥ 4 then best := choose best h len distance none
    if best.len == n then break
    cur := idx.prev[p-idx.base]!
  return best

private def effort (q : Nat) : Nat :=
  if q ≤ 2 then 1 else if q == 3 then 2 else if q == 4 then 4
  else if q ≤ 6 then 16 else if q ≤ 8 then 48 else 96

private def shortValue (h : Cache) (i : Nat) : Nat :=
  if i == 0 then h.a else if i == 1 then h.b else if i == 2 then h.c else if i == 3 then h.d
  else
    let base := if i < 10 then h.a else h.b
    let off := 1 + (if i < 10 then i-4 else i-10)/2
    if i%2 == 0 then base-off else base+off

private def recent (c : Candidate) (h : Cache) (src : Octets) (dict : DictionaryIndex)
    (pos n window i minLen : Nat) : Candidate :=
  let dist := shortValue h i
  let back := min pos window
  if dist == 0 || dist > back+dict.data.size then c else
  let len := if dist ≤ back then countEqual src (pos-dist) src pos n else
    let atPos := dict.data.size+back-dist
    countEqual dict.data atPos src pos (min n (dict.data.size-atPos))
  if len < minLen then c else
  let penalty := if i == 0 then 0 else 39 + ((0x1CA10 >>> (i &&& 14)) &&& 14)
  let score := 4111 + 135*len - penalty
  if score > c.score then ⟨len,dist,none,score⟩ else c

private def bestAt (word : WordFinder) (dict : DictionaryIndex) (h : Cache) (idx : Index)
    (src : Octets) (pos stop window q : Nat) : Candidate := Id.run do
  let n := stop-pos
  let minAvail := if q ≤ 4 then 9 else if q ≤ 9 then 5 else 4
  if n < minAvail then return {}
  let mut best : Candidate := {}
  let recents := if q < 5 then 1 else if q < 7 then 4 else if q < 9 then 10 else 16
  for i in [0:recents] do
    let minLen := if q < 5 then 4 else if i < 2 then 2 else 3
    best := recent best h src dict pos n window i minLen
    if best.len == n then return best
  best := searchIndex best h idx src src pos n window (effort q) false (q ≤ 4)
  if !dict.data.isEmpty && best.len < n then
    best := searchIndex best h dict.idx dict.data src pos n window (effort q + 8) true
  if best.len < n && q ≥ 4 then
    if let some m := word pos n best.len then
      if m.produced ≥ 2 && m.produced ≤ n && m.nominal ≥ 4 && m.nominal ≤ 31 then
        let distance := min pos window + dict.data.size + 1 + m.address
        if distance < (1 <<< 30) then best := choose best h m.produced distance (some m.nominal)
  return best

private def highLazy (h : Cache) (src : Octets) (cand : Candidate)
    (pos stop window : Nat) : Nat × Candidate := Id.run do
  if cand.len < 4 || cand.nominal.isSome || cand.dist == h.a then return (0,cand)
  if cand.len > 76 || cand.len+pos+2 < stop then return (0,cand)
  for d in [1:5] do
    let p := pos+d
    let c := atDistance {} h src p (stop-p) window h.a 4 true
    if c.len+d ≥ cand.len && c.len ≤ 69 then return (d,c)
  return (0,cand)

/-- Parse one independent match-finding slice. History preceding start can be
    read through the LZ window. Long literal stretches sparsify the hash
    probes; repeated data uses a lazy comparison with the next position. -/
def parse (word : WordFinder) (dict : DictionaryIndex) (src : Octets)
    (start n quality lgwin : Nat) (initial : Cache := {}) : Array Command := Id.run do
  let stop := min src.size (start+n)
  let window := (1 <<< lgwin)-16
  let base := start - min window (1 <<< 21)
  let mut idx := (indexFor base stop quality (quality ≤ 4)).fill src base start
  let mut h := initial
  let mut cmds := #[]
  let mut literals := start
  let mut pos := start
  let mut since := start
  let sparse := if quality < 9 then 64 else if quality == 9 then 512 else n+1
  for _ in [0:n] do
    if pos ≥ stop then break
    let mut best := bestAt word dict h idx src pos stop window quality
    idx := idx.record src pos
    if best.len == 0 then
      let step := if pos ≥ since+5*sparse then 17 else if pos ≥ since+sparse then 9 else 1
      let step := min step (stop-pos)
      if step > 1 then
        let gap := if step > 9 then 4 else 2
        for k in [0:(step-1)/gap] do idx := idx.record src (pos+1+k*gap)
      pos := pos + step
    else
      let orig := pos
      if quality ≥ 10 then
        let (d,c) := highLazy h src best pos stop window
        pos := pos+d
        best := c
      if pos == orig && best.len < stop-pos then
        for _ in [0:4] do
          let c := bestAt word dict h idx src (pos+1) stop window quality
          if c.score < best.score+175 then break
          pos := pos+1
          idx := idx.record src pos
          best := c
      cmds := cmds.push ⟨pos-literals,best.len,best.dist,best.nominal⟩
      if best.dist != h.a && best.nominal.isNone then h := h.push best.dist
      let next := pos+best.len
      let keep := if quality ≥ 9 then 1024 else 128
      let after := if best.len > 2*keep then next-keep else orig+1
      idx := idx.fill src (max after (pos+1)) next
      pos := next
      literals := pos
      -- Extend dense probing past a recent copy in proportion to its length.
      since := pos + best.len
  if literals < stop then cmds := cmds.push {insertLen := stop-literals}
  return cmds

structure Match where
  len : Nat
  dist : Nat
  nominal : Option Nat := none
  deriving Inhabited, Repr

def cachedValue (h : Cache) (code : Nat) := shortValue h code

def matchLength (src : Octets) (dict : DictionaryIndex) (pos n window dist : Nat) : Nat :=
  let back := min pos window
  if dist == 0 || dist > back+dict.data.size then 0 else
  if dist ≤ back then countEqual src (pos-dist) src pos n else
    countEqual dict.data (dict.data.size+back-dist) src pos (min n (dist-back))

/-- General matches for a shortest-path pass. Keep the nearest short match and
    each successive increase in attainable length. Very long matches jump over
    their interior (including for table construction). Recent-distance matches
    depend on the path and are added separately by the optimal parser. -/
def candidateLists (word : WordFinder) (dict : DictionaryIndex) (src : Octets)
    (start n q lgwin : Nat) : Array (Array Match) := Id.run do
  let window := (1 <<< lgwin)-16
  let stop := min src.size (start+n)
  let base := start - min window (1 <<< 21)
  let mut idx := (indexFor base stop q).fill src base start
  let mut out := Array.replicate n #[]
  let mut p := start
  let limit := if q == 10 then 150 else 325
  for _ in [0:n] do
    if p+4 > stop then break
    let avail := stop-p
    let mut ms := #[]
    let mut longest := 1
    let back := min window p
    for d in [1:min back (if q == 10 then 16 else 64)+1] do
      if src[p]! != src[p-d]! || src[p+1]! != src[p-d+1]! then continue
      let l := countEqual src (p-d) src p avail
      if l > longest then
        ms := ms.push ⟨l,d,none⟩
        longest := l
        if l > 2 then break
    let mut key := idx.head[hashAt src p idx]!
    for _ in [0:96] do
      if key == 0 || longest ≥ avail then break
      let atPos := key-1
      let d := p-atPos
      if d > window then break
      if src[atPos+longest]! == src[p+longest]! then
        let l := countEqual src atPos src p avail
        if l > longest && l ≥ 4 then
          longest := l
          ms := ms.push ⟨l,d,none⟩
      key := idx.prev[atPos-base]!
    if !dict.data.isEmpty && longest < avail then
      let m := searchIndex {} {} dict.idx dict.data src p avail window 96 true
      if m.len ≥ 4 then
        longest := max longest m.len
        ms := ms.push ⟨m.len,m.dist,none⟩
    if longest < avail then
      if let some m := word p avail longest then
        let distance := back+dict.data.size+1+m.address
        if m.produced ≥ 2 && m.produced ≤ avail && m.nominal ≥ 4 && m.nominal ≤ 31 && distance < 1 <<< 30 then
          ms := ms.push ⟨m.produced,distance,some m.nominal⟩
    out := out.set! (p-start) ms
    let jump := if longest > limit then longest else 1
    idx := idx.fill src (max p (p+jump-1024)) (p+jump)
    p := p+jump
  return out

end Br.EncodeLZ

