import Pig.Types
namespace Pig.Zopf

open Pig.Types

private def put (b : Bits) (v n : Nat) : Bits := Id.run do
  let mut reg := b.hold ||| (v <<< b.count)
  let total := b.count + n
  let mut bytes := b.bytes
  for _ in [:total/8] do
    bytes := bytes.push reg.toUInt8
    reg := reg >>> 8
  return ⟨bytes, reg, total % 8⟩

private def pad (b : Bits) : Bits :=
  if b.count == 0 then b else ⟨b.bytes.push b.hold.toUInt8, 0, 0⟩

private def word16 (a : ByteArray) (v : Nat) := (a.push v.toUInt8).push (v >>> 8).toUInt8

private def stored (w : Bits) (data : ByteArray) (s n : Nat) (last : Bool) : Bits := Id.run do
  let chunks := max 1 ((n+65534)/65535)
  let mut b := w
  for i in [:chunks] do
    let k := min 65535 (n - i*65535)
    let a := (pad (put b (if last && i+1 == chunks then 1 else 0) 3)).bytes
    b := ⟨word16 (word16 a k) (65535-k) ++ data.extract (s+i*65535) (s+i*65535+k), 0, 0⟩
  return b

@[inline] private def add (a : Array Nat) (i v : Nat) := a.set! i (a[i]! + v)

/-- An entry in one package-merge list. Tags below the alphabet size are leaves.
    A package's tag points to the first of its two children in the previous list. -/
private structure Coin where
  w : Nat
  tag : Nat
  deriving Inhabited

private def sortCoins (hist : Array Nat) : Array Coin := Id.run do
  let top := hist.foldl max 0
  if top <= max 32 hist.size then
    let mut buckets : Array (List Nat) := Array.replicate (top+1) []
    for k in [:hist.size] do
      let i := hist.size-1-k
      let w := hist[i]!
      if w != 0 then buckets := buckets.set! w (i :: buckets[w]!)
    let mut ls := Array.mkEmpty hist.size
    for w in [1:top+1] do
      for i in buckets[w]! do ls := ls.push ⟨w,i⟩
    return ls
  let mut syms : List Coin := []
  for i in [:hist.size] do
    if hist[i]! != 0 then syms := ⟨hist[i]!, i⟩ :: syms
  return (syms.mergeSort (fun a b =>
    a.w < b.w || (a.w == b.w && a.tag <= b.tag))).toArray

private def bounded (m lim : Nat) (leaves : Array Coin) : Array Nat := Id.run do
  let mut out := Array.replicate m 0
  let need := 2*leaves.size - 2
  let levels := min lim (leaves.size-1)
  let mut lists := #[leaves]
  let mut prev := leaves
  for _ in [1:levels] do
    let mut xs := Array.mkEmpty need
    let mut l := 0
    let mut p := 0
    for _ in [:min need (leaves.size + prev.size/2)] do
      let packaged := p+1 < prev.size
      let w := if packaged then prev[p]!.w + prev[p+1]!.w else 0
      if packaged && (l == leaves.size || w <= leaves[l]!.w) then
        xs := xs.push ⟨w, m+p⟩
        p := p + 2
      else
        xs := xs.push leaves[l]!
        l := l + 1
    lists := lists.push xs
    prev := xs
  let mut used := need
  for j in [:levels] do
    let xs := lists[levels-j-1]!
    let mut next := 0
    for i in [:min used xs.size] do
      let t := xs[i]!.tag
      if t < m then out := add out t 1
      else next := next+2
    used := next
  return out

/-- With an inactive depth constraint the package tree is the two-queue
    Huffman tree; internal nodes beat equal-weight unopened leaves. -/
private def lengths (hist : Array Nat) (lim : Nat) : Array Nat := Id.run do
  let leaves := sortCoins hist
  let n := leaves.size
  let mut out := Array.replicate hist.size 0
  if n <= 1 then
    return if n == 0 then out else out.set! leaves[0]!.tag 1
  let mut weights := Array.mkEmpty (n-1)
  let mut parent := Array.replicate (2*n-1) 0
  let mut l := 0
  let mut p := 0
  for k in [:n-1] do
    let mut sum := 0
    for _ in [:2] do
      if p < k && (l == n || weights[p]! <= leaves[l]!.w) then
        parent := parent.set! (n+p) (n+k)
        sum := sum + weights[p]!
        p := p+1
      else
        parent := parent.set! l (n+k)
        sum := sum + leaves[l]!.w
        l := l+1
    weights := weights.push sum
  for j in [:2*n-2] do
    let i := 2*n-3-j
    let depth := parent[parent[i]!]! + 1
    if depth > lim then return bounded hist.size lim leaves
    parent := parent.set! i depth
    if i < n then out := out.set! leaves[i]!.tag depth
  return out

private def patchDist (a : Array Nat) : Array Nat := Id.run do
  let mut n := 0
  for w in a do
    if w != 0 then n := n+1
    if n == 2 then return a
  if n == 0 then return (a.set! 0 1).set! 1 1
  return a.set! (if a[0]! == 0 then 0 else 1) 1

private def lastUsed (a : Array Nat) (minimum : Nat) : Nat := Id.run do
  for j in [:a.size-minimum] do
    let i := a.size-1-j
    if a[i]! != 0 then return i+1
  return minimum

/-- Conserve a long run's equal counts. Short stretches of similar frequencies
    can instead share a rounded mean, yielding cheaper length descriptions. -/
private def smooth (hist : Array Nat) : Array Nat := Id.run do
  let n := lastUsed hist 0
  if n == 0 then return hist
  let mut good := Array.replicate n false
  let mut i0 := 0
  for i in [1:n+1] do
    if i == n || hist[i]! != hist[i0]! then
      if i-i0 >= (if hist[i0]! == 0 then 5 else 7) then
        for j in [i0:i] do good := good.set! j true
      i0 := i
  let mut a := hist
  let mut limit := a[0]!
  let mut stride := 0
  let mut sum := 0
  for i in [:n+1] do
    if i == n || good[i]! || max a[i]! limit - min a[i]! limit >= 4 then
      if stride >= 4 || (stride >= 3 && sum == 0) then
        let v := if sum == 0 then 0 else max 1 ((sum + stride/2)/stride)
        for j in [i-stride:i] do a := a.set! j v
      stride := 0
      sum := 0
      if i+3 < n then limit := (a[i]!+a[i+1]!+a[i+2]!+a[i+3]!+2)/4
      else if i < n then limit := a[i]!
    stride := stride+1
    if i < n then sum := sum + a[i]!
  return a

private def reverseBits (v n : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [:n] do r := (r <<< 1) ||| ((v >>> j) &&& 1)
  return r

private structure Alphabet where
  len : Array Nat
  code : Array Nat

private def alphabet (len : Array Nat) : Alphabet := Id.run do
  let mut cnt := Array.replicate 16 0
  for k in len do
    if k != 0 then cnt := add cnt k 1
  let mut next := Array.replicate 16 0
  let mut c := 0
  for k in [1:16] do
    c := (c+cnt[k-1]!) <<< 1
    next := next.set! k c
  let mut words := Array.mkEmpty len.size
  for k in len do
    if k == 0 then words := words.push 0
    else
      words := words.push (reverseBits next[k]! k)
      next := add next k 1
  return ⟨len, words⟩

private def fixedLL := alphabet ((Array.replicate 144 8) ++ Array.replicate 112 9
                                ++ Array.replicate 24 7 ++ Array.replicate 8 8)
private def fixedD := alphabet (Array.replicate 32 5)

@[inline] private def lenSlot (n : Nat) :=
  let x := n-3
  if n >= 258 then 28 else if x < 8 then x else
  let k := x.log2-2
  4*k + (x >>> k)

@[inline] private def distSlot (d : Nat) :=
  let x := d-1
  if x < 4 then x else
  let k := x.log2-1
  2*k + (x >>> k)

@[inline] private def lenExtra (l : Nat) := if l == 28 then 0 else l/4-1
@[inline] private def distExtra (d : Nat) := d/2-1
private def putSym (w : Bits) (a : Alphabet) (i : Nat) := put w a.code[i]! a.len[i]!
private def putExtra (w : Bits) (v n : Nat) :=
  if n == 0 then w else put w (v &&& ((1 <<< n)-1)) n

private def emitTokens (w : Bits) (ll dd : Alphabet) (ts : Array Token) : Bits := Id.run do
  let mut w := w
  for t in ts do
    match t with
    | .lit c => w := putSym w ll c
    | .copy n d =>
      let l := lenSlot n
      let r := distSlot d
      w := putExtra (putSym w ll (257+l)) (n-3) (lenExtra l)
      w := putExtra (putSym w dd r) (d-1) (distExtra r)
  return putSym w ll 256

private structure Freq where
  ll : Array Nat := (Array.replicate 288 0).set! 256 1
  dd : Array Nat := Array.replicate 32 0
  extra : Nat := 0
  deriving Inhabited

@[inline] private def gain (f : Freq) : Token → Freq
  | .lit c => {f with ll := add f.ll c 1}
  | .copy n d =>
    let l := lenSlot n
    let r := distSlot d
    ⟨add f.ll (257+l) 1, add f.dd r 1, f.extra + lenExtra l + distExtra r⟩

@[inline] private def subOne (a : Array Nat) (i : Nat) := a.set! i (a[i]!-1)

@[inline] private def lose (f : Freq) : Token → Freq
  | .lit c => {f with ll := subOne f.ll c}
  | .copy n d =>
    let l := lenSlot n
    let r := distSlot d
    ⟨subOne f.ll (257+l), subOne f.dd r, f.extra - lenExtra l - distExtra r⟩

private def tallyFrom (f : Freq) (ts : Array Token) (s e : Nat) : Freq := Id.run do
  let mut f := f
  for i in [s:e] do f := gain f ts[i]!
  return f

private def tallyRange (ts : Array Token) (s e : Nat) := tallyFrom {} ts s e

private def dot (a b : Array Nat) : Nat := Id.run do
  let mut k := 0
  for i in [:min a.size b.size] do k := k + a[i]!*b[i]!
  return k

private def fixedCost (f : Freq) := 3 + f.extra + dot f.ll fixedLL.len + dot f.dd fixedD.len

private structure Run where
  sym : Nat
  extra : Nat := 0
  deriving Inhabited

private def runWidth : Nat → Nat
  | 16 => 2 | 17 => 3 | 18 => 7 | _ => 0

private def lengthRuns (widths : Array Nat) (mask : Nat) : Array Run := Id.run do
  let mut rs := #[]
  let mut i0 := 0
  for i in [1:widths.size+1] do
    if i < widths.size && widths[i]! == widths[i0]! then continue
    let x := widths[i0]!
    let mut n := i-i0
    if x == 0 && mask &&& 4 != 0 then
      for _ in [:n/11] do
        if n < 11 then break
        let k := min n 138
        rs := rs.push ⟨18,k-11⟩
        n := n-k
    if x == 0 && mask &&& 2 != 0 then
      for _ in [:n/3] do
        if n < 3 then break
        let k := min n 10
        rs := rs.push ⟨17,k-3⟩
        n := n-k
    if mask &&& 1 != 0 && n >= 4 then
      rs := rs.push ⟨x,0⟩
      n := n-1
      for _ in [:n/3] do
        if n < 3 then break
        let k := min n 6
        rs := rs.push ⟨16,k-3⟩
        n := n-k
    for _ in [:n] do rs := rs.push ⟨x,0⟩
    i0 := i
  return rs

private def orderCL : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private structure Header where
  ll : Array Nat
  dd : Array Nat
  cl : Array Nat
  ncl : Nat
  runs : Array Run
  bits : Nat
  deriving Inhabited

private def codeCostCL (f : Array Nat) : Nat := Id.run do
  let leaves := sortCoins f
  let n := leaves.size
  if n <= 1 then return if n == 1 then leaves[0]!.w else 0
  let mut pairs : Array Coin := Array.mkEmpty (n-1)
  let mut l := 0
  let mut p := 0
  let mut total := 0
  for k in [:n-1] do
    let mut sum := 0
    let mut depth := 0
    for _ in [:2] do
      if p < k && (l == n || pairs[p]!.w <= leaves[l]!.w) then
        let ch : Coin := pairs[p]!
        sum := sum+ch.w
        depth := max depth ch.tag
        p := p+1
      else
        sum := sum+leaves[l]!.w
        l := l+1
    if depth >= 7 then return dot f (bounded f.size 7 leaves)
    pairs := pairs.push ⟨sum, depth+1⟩
    total := total+sum
  return total

/-- Number of runs of size [lo,hi] emitted by longest-run-first coding, and
    residual symbol count. No expanded header sequence is needed to score it. -/
@[inline] private def runDiv (n lo hi : Nat) : Nat × Nat :=
  let q := n/hi
  let r := n%hi
  if r >= lo then (q+1,0) else (q,r)

private def bestMask (ll dd : Array Nat) : Nat × Nat := Id.run do
  let lens := ll.extract 0 (lastUsed ll 257) ++ dd.extract 0 (lastUsed dd 1)
  let mut off := Array.replicate 19 0
  let mut on := Array.replicate 19 0
  let mut zeros := #[]
  let mut i0 := 0
  for i in [1:lens.size+1] do
    if i < lens.size && lens[i]! == lens[i0]! then continue
    let n := i-i0
    let v := lens[i0]!
    if v == 0 then zeros := zeros.push n
    else
      off := add off v n
      if n < 4 then on := add on v n
      else
        let (q,r) := runDiv (n-1) 3 6
        on := add (add on v (r+1)) 16 q
    i0 := i
  let mut best := 0
  let mut win := 0
  let mut prev : Array Nat := #[]
  let mut prevBits := 0
  for mask in [:8] do
    let base := if mask &&& 1 == 1 then on else off
    let mut n0 := 0
    let mut n16 := base[16]!
    let mut n17 := 0
    let mut n18 := 0
    for n in zeros do
      let (q,r) := if mask &&& 4 != 0 then runDiv n 11 138 else (0,n)
      n18 := n18+q
      let (q,r) := if mask &&& 2 != 0 then runDiv r 3 10 else (0,r)
      n17 := n17+q
      if mask &&& 1 != 0 && r >= 4 then
        let (q,r) := runDiv (r-1) 3 6
        n0 := n0+r+1
        n16 := n16+q
      else n0 := n0+r
    let f := (((base.set! 0 n0).set! 16 n16).set! 17 n17).set! 18 n18
    let mut bits := prevBits
    if f != prev then
      let mut ncl := 4
      for j in [4:19] do
        if f[orderCL[j]!]! != 0 then ncl := j+1
      bits := 14 + 3*ncl + codeCostCL f + 2*n16 + 3*n17 + 7*n18
      prev := f
      prevBits := bits
    if mask == 0 || bits < best then
      best := bits
      win := mask
  return (win,best)

private def header (ll dd : Array Nat) : Header := Id.run do
  let (mask,bits) := bestMask ll dd
  let ll := ll.extract 0 (lastUsed ll 257)
  let dd := dd.extract 0 (lastUsed dd 1)
  let runs := lengthRuns (ll ++ dd) mask
  let mut f := Array.replicate 19 0
  for r in runs do f := add f r.sym 1
  let cl := lengths f 7
  let mut ncl := 4
  for j in [4:19] do
    if cl[orderCL[j]!]! != 0 then ncl := j+1
  return ⟨ll,dd,cl,ncl,runs,bits⟩

private def headerCost (f : Freq) (h : Header) := 3 + h.bits + f.extra + dot h.ll f.ll + dot h.dd f.dd

private def plan (f : Freq) : Header × Nat := Id.run do
  let h := header (lengths f.ll 15) (patchDist (lengths f.dd 15))
  let b := headerCost f h
  let l := smooth f.ll
  let d := smooth f.dd
  if l == f.ll && d == f.dd then return (h,b)
  let alt := header (lengths l 15) (patchDist (lengths d 15))
  let q := headerCost f alt
  if q < b then return (alt,q)
  return (h,b)

private def emitDyn (w : Bits) (ts : Array Token) (h : Header) (last : Bool) : Bits := Id.run do
  let mut b := put w (if last then 5 else 4) 3
  b := put b ((h.ll.size-257) ||| ((h.dd.size-1) <<< 5) ||| ((h.ncl-4) <<< 10)) 14
  for j in [:h.ncl] do b := put b h.cl[orderCL[j]!]! 3
  let cl := alphabet h.cl
  for r in h.runs do b := put (putSym b cl r.sym) r.extra (runWidth r.sym)
  return emitTokens b (alphabet h.ll) (alphabet h.dd) ts

/-- Each position has a short list of increasing match lengths. An edge to any
    length in the newly covered interval uses the corresponding nearest source. -/
private structure Catalog where
  offsets : Array Nat
  upper : Array Nat
  distances : Array Nat
  same : Array Nat
  deriving Inhabited

private def matchTable (data : ByteArray) (s n dict : Nat) : Catalog := Id.run do
  let base := s - min 32768 dict
  let stop := s+n
  let span := stop-base
  let mut same := Array.replicate (span+1) 0
  for j in [:span-1] do
    let t := span-j-2
    if data[base+t]! == data[base+t+1]! then same := same.set! t (min 65535 (same[t+1]!+1))
  let mut heads := Array.replicate 32768 0
  let mut heads2 := Array.replicate 32768 0
  let mut links := Array.replicate span 0
  let mut links2 := Array.replicate span 0
  let mut verified := Array.replicate 32768 0
  let mut offsets := Array.mkEmpty (n+1)
  let mut upper := Array.mkEmpty n
  let mut distances := Array.mkEmpty n
  for i in [base:stop] do
    if i >= s then offsets := offsets.push upper.size
    if i+2 >= stop then continue
    let z := i-base
    let c := data[i]!.toNat
    let key := ((c <<< 10) ^^^ (data[i+1]!.toNat <<< 5) ^^^ data[i+2]!.toNat) &&& 32767
    let run := same[z]!
    let key2 := key ^^^ ((run + 253) &&& 255)
    let mut prev := heads[key]!
    links := links.set! z prev
    links2 := links2.set! z heads2[key2]!
    heads := heads.set! key (i+1)
    heads2 := heads2.set! key2 (i+1)
    if i < s then continue
    let maxl := min 258 (stop-i)
    let mut best := 2
    let mut chain2 := false
    for _ in [:8192] do
      if prev == 0 then break
      let j := prev-1
      let d := i-j
      if d >= 32768 then break
      let jz := j-base
      if data[i+best]! == data[j+best]! && data[i]! == data[j]! then
        let mut k := min maxl (max (verified[d]!-i) (1 + min run same[jz]!))
        for _ in [:maxl-k] do
          if data[i+k]! != data[j+k]! then break
          k := k+1
        verified := verified.set! d (i+k)
        if k > best then
          upper := upper.push k
          distances := distances.push d
          best := k
          if k == maxl then break
      if !chain2 && best >= run && run % 256 == same[jz]! % 256 then chain2 := true
      prev := if chain2 then links2[jz]! else links[jz]!
  return ⟨offsets.push upper.size, upper, distances, same.extract (s-base) (span+1)⟩

private def distanceAt (m : Catalog) (pos n : Nat) : Nat := Id.run do
  for h in [m.offsets[pos]!:m.offsets[pos+1]!] do
    if m.upper[h]! >= n then return m.distances[h]!
  return 1

private def longest (m : Catalog) (pos hi : Nat) : Nat × Nat :=
  let past := m.offsets[pos+1]!
  if past == m.offsets[pos]! then (0,0) else
  let q := m.upper[past-1]!
  if pos+q <= hi then (q,m.distances[past-1]!)
  else if hi-pos < 3 then (0,0)
  else (hi-pos,distanceAt m pos (hi-pos))

private def greedy (data : ByteArray) (s : Nat) (m : Catalog) (lo hi : Nat) : Array Token := Id.run do
  let mut out := #[]
  let mut pos := lo
  let mut pending := 0
  let mut pd := 0
  let mut pscore := 0
  for _ in [:hi-lo] do
    if pos >= hi then break
    let (n,d) := longest m pos hi
    let score := n - (if d > 1024 then 1 else 0)
    if pending != 0 then
      if score <= pscore+1 then
        out := out.push (.copy pending pd)
        pos := pos+pending-1
        pending := 0
        continue
      out := out.push (.lit data[s+pos-1]!.toNat)
      pending := 0
    if score >= 3 then
      if n < 258 then
        pending := n
        pd := d
        pscore := score
        pos := pos+1
      else
        out := out.push (.copy n d)
        pos := pos+n
    else
      out := out.push (.lit data[s+pos]!.toNat)
      pos := pos+1
  return out

private structure Price where
  lit : Array Float
  len : Array Float
  dist : Array Float
  minPair : Float
  deriving Inhabited

private def prices (ll dd : Array Float) : Price := Id.run do
  let len := (Array.range 259).map (fun k =>
    let l := lenSlot k
    ll[257+l]! + (lenExtra l).toFloat)
  let dist := (Array.range 30).map (fun r => dd[r]! + (distExtra r).toFloat)
  let mut lmin := len[3]!
  let mut dmin := dist[0]!
  for j in [4:259] do lmin := min lmin len[j]!
  for v in dist do dmin := min dmin v
  return ⟨ll,len,dist,lmin + dmin⟩

private def fixedPrices := prices (fixedLL.len.map Nat.toFloat) (fixedD.len.map Nat.toFloat)

private def entropy (freq : Array Nat) := Id.run do
  let total := freq.foldl (· + ·) 0
  -- Match the encoder's reciprocal-ln(2) precision at power-of-two ratios.
  let scale := 1.4426950408889
  let logsum := Float.log (if total == 0 then freq.size else total).toFloat * scale
  return freq.map (fun n => if n == 0 then logsum else max 0.0 (logsum - Float.log n.toFloat * scale))

private structure CostBand where
  lo : Nat
  hi : Nat
  price : Float
  deriving Inhabited

private def costBands (p : Price) (slot : Nat) : Array CostBand := Id.run do
  let d := p.dist[slot]!
  let mut bands := #[]
  let mut l := 3
  let mut c := p.len[l]! + d
  for k in [4:259] do
    let next := p.len[k]! + d
    if c != next then
      bands := bands.push ⟨l,k-1,c⟩
      l := k
      c := next
  return (bands.push ⟨l,258,c⟩).reverse

/-- In a periodic stretch every length is available at a constant distance
    price. For each length-price band use a sliding minimum over predecessors.
    Costs in the path table are rounded to binary32 after comparison in
    binary64. Among edges with the same rounded cost, a below-rounded edge
    can overwrite another edge, whereas an above-rounded edge cannot. -/
private def relaxDense (data : ByteArray) (s : Nat) (p : Price) (bands : Array CostBand)
    (a b n : Nat) (cs : Array Float) (pred : Array Nat) : Array Float × Array Nat := Id.run do
  let mut head := Array.replicate bands.size 0
  let mut tail := Array.replicate bands.size 0
  let mut prices := Array.replicate (bands.size*512) 0.0
  let mut tags := Array.replicate (bands.size*512) 0
  let mut cs := cs
  let mut pred := pred
  for e in [a+1:min n (b+257)+1] do
    let mut best := cs[e]!
    let mut k := pred[e]!
    for g in [:bands.size] do
      let band := bands[g]!
      let base := g*512
      let mut h := head[g]!
      let mut t := tail[g]!
      if h < t && (tags[base+(h &&& 511)]! >>> 1)+band.hi < e then
        h := h+1
        head := head.set! g h
      if a+band.lo <= e && e < b+band.lo then
        let j := e-band.lo
        let v := cs[j]! + band.price
        let r := v.toFloat32.toFloat
        let up := v < r
        for _ in [:t-h] do
          let old := prices[base+((t-1) &&& 511)]!
          if r < old || (r == old && up) then t := t-1
          else break
        let idx := base + (t &&& 511)
        prices := prices.set! idx r
        tags := tags.set! idx (2*j + (if up then 1 else 0))
        t := t+1
        tail := tail.set! g t
      if h < t then
        let idx := base+(h &&& 511)
        let r := prices[idx]!
        let tag := tags[idx]!
        if r < best || (r == best && tag &&& 1 == 1) then
          best := r
          k := e-(tag >>> 1)
    if e <= b then
      let v := cs[e-1]! + p.lit[data[s+e-1]!.toNat]!
      if v < best then
        best := v.toFloat32.toFloat
        k := 1
    cs := cs.set! e best
    pred := pred.set! e k
  return (cs,pred)

private def denseSlot (m : Catalog) (pos : Nat) : Nat :=
  let off := m.offsets[pos]!
  if m.offsets[pos+1]! == off+1 && m.upper[off]! == 258 && m.same[pos]! < 516 then
    distSlot m.distances[off]!
  else 32

private def parse (data : ByteArray) (s : Nat) (m : Catalog) (lo hi : Nat) (price : Price) :
    Array Token := Id.run do
  let n := hi-lo
  let mut costs := (Array.replicate (n+1) (1.0e30 : Float)).set! 0 0.0
  let mut prev := Array.replicate (n+1) 0
  let mut j := 0
  let mut probeAfter := 0
  for _ in [:n] do
    if j >= n then break
    if j >= probeAfter && j+512 < n then
      let slot := denseSlot m (lo+j)
      if slot < 30 then
        let mut stop := j+1
        for t in [j+1:n] do
          if denseSlot m (lo+t) != slot then break
          stop := t+1
        probeAfter := stop
        if stop >= j+512 then
          let (v,t) := relaxDense data (s+lo) price (costBands price slot) j stop n costs prev
          costs := v
          prev := t
          j := stop
          continue
    -- In a long single-byte run the cheapest full-length transition repeats.
    if j > 259 && j+517 < n && m.same[lo+j]! > 516 && m.same[lo+j-258]! > 258 then
      let full := price.len[258]! + price.dist[0]!
      for _ in [:258] do
        costs := costs.set! (j+258) ((costs[j]!+full).toFloat32.toFloat)
        prev := prev.set! (j+258) 258
        j := j+1
    let pos := lo+j
    let c := data[s+pos]!.toNat
    let p := costs[j]!
    let v := p+price.lit[c]!
    if v < costs[j+1]! then
      costs := costs.set! (j+1) v.toFloat32.toFloat
      prev := prev.set! (j+1) 1
    let mut next := 3
    for h in [m.offsets[pos]!:m.offsets[pos+1]!] do
      let q := min (n-j) m.upper[h]!
      let dp := price.dist[distSlot m.distances[h]!]!
      for k in [next:q+1] do
        let old := costs[j+k]!
        if old-p <= price.minPair then continue
        let a := p + (price.len[k]! + dp)
        if a < old then
          costs := costs.set! (j+k) a.toFloat32.toFloat
          prev := prev.set! (j+k) k
      next := q+1
      if q == n-j then break
    j := j+1
  let mut path := #[]
  let mut pos := n
  for _ in [:n] do
    if pos == 0 then break
    let k := max 1 prev[pos]!
    pos := pos-k
    if k == 1 then path := path.push (.lit data[s+lo+pos]!.toNat)
    else path := path.push (.copy k (distanceAt m (lo+pos) k))
  return path.reverse

private structure Rng where
  z : UInt32 := 2
  w : UInt32 := 1

private def Rng.draw (r : Rng) : Nat × Rng :=
  let z : UInt32 := 36969 * (r.z &&& (65535 : UInt32)) + (r.z >>> (16 : UInt32))
  let w : UInt32 := 18000 * (r.w &&& (65535 : UInt32)) + (r.w >>> (16 : UInt32))
  (((z <<< (16 : UInt32))+w).toNat,⟨z,w⟩)

private def scramble (r : Rng) (counts : Array Nat) : Array Nat × Rng := Id.run do
  let mut state := r
  let mut a := counts
  for i in [:a.size] do
    let (v,r') := state.draw
    state := r'
    if (v >>> 4) % 3 == 0 then
      let (j,r') := state.draw
      state := r'
      a := a.set! i a[j%a.size]!
  return (a,state)

private def weighted (fresh old : Array Nat) := fresh.zipWith (fun a b => a+b/2) old

private structure Choice where
  tokens : Array Token
  header : Header
  bits : Nat
  deriving Inhabited

private def optimize (data : ByteArray) (s : Nat) (m : Catalog) (lo hi iter : Nat) : Choice := Id.run do
  let initial := greedy data s m lo hi
  let mut f := tallyRange initial 0 initial.size
  let mut best : Choice := default
  let mut bestFreq := f
  let mut lastFreq : Freq := {}
  let mut lastChoice : Choice := default
  let mut lastActual : Freq := {}
  let mut randomized := false
  let mut rng : Rng := {}
  for i in [:max iter 1] do
    let same := i != 0 && lastFreq.ll == f.ll && lastFreq.dd == f.dd
    let mut pick := lastChoice
    let mut counts := lastActual
    if !same then
      let ts := parse data s m lo hi (prices (entropy f.ll) (entropy f.dd))
      counts := tallyRange ts 0 ts.size
      let (h,bits) := plan counts
      pick := ⟨ts,h,bits⟩
    if i == 0 || pick.bits < best.bits then
      best := pick
      bestFreq := f
    lastFreq := f
    lastActual := counts
    f := counts
    if randomized then
      f := {f with ll := (weighted f.ll lastFreq.ll).set! 256 1,
                   dd := weighted f.dd lastFreq.dd}
    if i > 5 && pick.bits == lastChoice.bits then
      let (ll,r) := scramble rng bestFreq.ll
      let (dd,r) := scramble r bestFreq.dd
      f := {f with ll := ll.set! 256 1, dd}
      rng := r
      randomized := true
    lastChoice := pick
  return best

private def emitChoice (w : Bits) (data : ByteArray) (s : Nat) (m : Catalog) (lo hi : Nat)
    (choice : Choice) (last : Bool) : Bits := Id.run do
  let n := hi-lo
  if n == 0 then
    return emitTokens (put w (if last then 3 else 2) 3) fixedLL fixedD #[]
  let storedBits := 8*(n + 5*((n+65534)/65535))
  let mut fix := choice.tokens
  let mut fb := fixedCost (tallyRange fix 0 fix.size)
  if (fix.size < 1000 || 10*fb <= 11*choice.bits) &&
      10 + (13*n+257)/258 <= min storedBits choice.bits then
    fix := parse data s m lo hi fixedPrices
    fb := fixedCost (tallyRange fix 0 fix.size)
  if storedBits < fb && storedBits < choice.bits then return stored w data (s+lo) n last
  if fb < choice.bits then return emitTokens (put w (if last then 3 else 2) 3) fixedLL fixedD fix
  return emitDyn w choice.tokens choice.header last

private def tokenBytes (ts : Array Token) : Array Nat := Id.run do
  let mut pos := 0
  let mut a := (Array.mkEmpty (ts.size+1)).push 0
  for t in ts do
    pos := pos + (match t with | .lit _ => 1 | .copy n _ => n)
    a := a.push pos
  return a

private structure HeaderMemo where
  ll : Array Nat := #[]
  dd : Array Nat := #[]
  bits : Nat := 0
  deriving Inhabited

private def headerPrice (ll dd : Array Nat) (m : HeaderMemo) : HeaderMemo :=
  if ll == m.ll && dd == m.dd then m else ⟨ll,dd,(bestMask ll dd).2⟩

private structure ScoreMemo where
  raw : HeaderMemo := {}
  alt : HeaderMemo := {}
  deriving Inhabited

private def score (f : Freq) (n : Nat) (allowFixed : Bool) (memo : ScoreMemo) :
    Nat × ScoreMemo := Id.run do
  let plain := 8*(n+5*((n+65534)/65535))
  let mut bound := if allowFixed then min plain (fixedCost f) else plain
  let ll := lengths f.ll 15
  let dd := patchDist (lengths f.dd 15)
  let prefixCost := f.extra + 3
  let base := prefixCost + dot f.ll ll + dot f.dd dd
  if base + 26 >= bound then return (bound,memo)
  let hm := headerPrice ll dd memo.raw
  bound := min bound (base+hm.bits)
  let lf := smooth f.ll
  let df := smooth f.dd
  let ll' := if lf == f.ll then ll else lengths lf 15
  let dd' := if df == f.dd then dd else patchDist (lengths df 15)
  if ll' == ll && dd' == dd then return (bound,{memo with raw := hm})
  let alt := prefixCost + dot f.ll ll' + dot f.dd dd'
  if alt + 26 >= bound then return (bound,{memo with raw := hm})
  let ah := headerPrice ll' dd' memo.alt
  return (min bound (alt+ah.bits), ⟨hm,ah⟩)

private def estimate (ts : Array Token) (pos : Array Nat) (s e : Nat) : Nat :=
  (score (tallyRange ts s e) (pos[e]! - pos[s]!) (ts.size <= 1000) {}).1

private def choosePoint {C : Type} (init : C) (f : Nat → C → Nat × C) (a b : Nat) : Nat × Nat := Id.run do
  let mut mem := init
  let mut start := a
  let mut stop := b
  let mut win := a
  let mut cost := 0
  if b-a < 1024 then
    for p in [a:b] do
      let (q,next) := f p mem
      mem := next
      if p == a || q < cost then
        cost := q
        win := p
  else
    for round in [:64] do
      if stop-start <= 9 then break
      let stride := (stop-start)/10
      let mut best := 0
      let mut index := 0
      for j in [:9] do
        let (q,next) := f (start + (j+1)*stride) mem
        mem := next
        if j == 0 || q < best then
          best := q
          index := j
      if round != 0 && best > cost then break
      let p := start + (index+1)*stride
      let l := if index == 0 then start else p-stride
      let r := if index == 8 then stop else p+stride
      cost := best
      win := p
      start := l
      stop := r
  return (win,cost)

private def insertPoint (arr : Array Nat) (p : Nat) : Array Nat := Id.run do
  let mut out := Array.mkEmpty (arr.size+1)
  let mut inserted := false
  for v in arr do
    if !inserted && p < v then
      out := out.push p
      inserted := true
    out := out.push v
  return if inserted then out else out.push p

private def prefixes (ts : Array Token) : Array Freq := Id.run do
  let mut a := #[({} : Freq)]
  let mut f : Freq := {}
  for t in [:ts.size/256] do
    f := tallyFrom f ts (256*t) (256*t+256)
    a := a.push f
  return a

private def atToken (index : Array Freq) (ts : Array Token) (i : Nat) : Freq :=
  tallyFrom index[i/256]! ts (i-i%256) i

private def freqSpan (l r : Freq) : Freq :=
  ⟨(r.ll.zipWith (· - ·) l.ll).set! 256 1, r.dd.zipWith (· - ·) l.dd, r.extra-l.extra⟩

private def bestCut (ts : Array Token) (pos : Array Nat) (s e : Nat)
    (index : Array Freq) : Nat × Nat := Id.run do
  let allow := ts.size <= 1000
  let b0 := pos[s]!
  let b1 := pos[e]!
  let cache : ScoreMemo × ScoreMemo := ({},{})
  if e-s-1 < 1024 then
    let mut left : Freq := {}
    let mut right := tallyRange ts s e
    let mut lm := cache.1
    let mut rm := cache.2
    let mut win := s+1
    let mut best := 0
    for k in [s+1:e] do
      let t := ts[k-1]!
      left := gain left t
      right := lose right t
      let mid := pos[k]!
      let (cl,x) := score left (mid-b0) allow lm
      let (cr,y) := score right (b1-mid) allow rm
      lm := x
      rm := y
      if k == s+1 || cl+cr < best then
        win := k
        best := cl+cr
    return (win,best)
  let left := atToken index ts s
  let right := atToken index ts e
  return choosePoint cache (fun k (lm,rm) =>
    let mid := atToken index ts k
    let (cl,x) := score (freqSpan left mid) (pos[k]! - b0) allow lm
    let (cr,y) := score (freqSpan mid right) (b1 - pos[k]!) allow rm
    (cl+cr,(x,y))) (s+1) e

private def splitTokens (ts : Array Token) (maxBlocks : Nat) : Array Nat := Id.run do
  if ts.size < 10 || maxBlocks == 1 then return #[]
  let pos := tokenBytes ts
  let index := if ts.size > 1024 then prefixes ts else #[]
  let mut pts := #[]
  let mut s := 0
  let mut e := ts.size
  let mut closed := Array.replicate ts.size false
  for _ in [:ts.size] do
    if e-s < 10 || (maxBlocks != 0 && pts.size+1 >= maxBlocks) then break
    let c := estimate ts pos s e
    let (p,q) := bestCut ts pos s e index
    if p == s+1 || p >= e || q > c then closed := closed.set! s true
    else pts := insertPoint pts p
    let mut largest := 0
    let mut l := 0
    for i in [:pts.size+1] do
      let r := if i < pts.size then pts[i]! else ts.size-1
      if !closed[l]! && r-l > largest then
        largest := r-l
        s := l
        e := r
      l := r
    if largest == 0 then break
  return pts

private def cutOptimize (cfg : Opts) (data : ByteArray) (s n : Nat) (m : Catalog)
    (last : Bool) : Bits := Id.run do
  if cfg.oneBlock || cfg.maxSplits == 1 then
    return emitChoice {} data s m 0 n (optimize data s m 0 n cfg.iterations) last
  let greedyTs := greedy data s m 0 n
  let firstCuts := splitTokens greedyTs cfg.maxSplits
  if firstCuts.isEmpty then
    return emitChoice {} data s m 0 n (optimize data s m 0 n cfg.iterations) last
  let byteCuts := tokenBytes greedyTs
  let mut lo := 0
  let mut choices := #[]
  let mut ts := #[]
  let mut bounds := #[0]
  let mut cost := 0
  for i in [:firstCuts.size+1] do
    let hi := if i == firstCuts.size then n else byteCuts[firstCuts[i]!]!
    let best := optimize data s m lo hi cfg.iterations
    cost := cost + estimate best.tokens (tokenBytes best.tokens) 0 best.tokens.size
    choices := choices.push best
    ts := ts ++ best.tokens
    bounds := bounds.push ts.size
    lo := hi
  let pos := tokenBytes ts
  if firstCuts.size > 1 then
    let other := (#[0] ++ splitTokens ts cfg.maxSplits).push ts.size
    let mut altCost := 0
    for i in [:other.size-1] do altCost := altCost + estimate ts pos other[i]! other[i+1]!
    if altCost < cost then
      bounds := other
      choices := #[]
      for i in [:bounds.size-1] do
        let part := ts.extract bounds[i]! bounds[i+1]!
        let (h,q) := plan (tallyRange part 0 part.size)
        choices := choices.push ⟨part,h,q⟩
  let mut w := {}
  for i in [:choices.size] do
    w := emitChoice w data s m pos[bounds[i]!]! pos[bounds[i+1]!]! choices[i]! (last && i+1 == choices.size)
  return w

/-- Compress a slice at a fresh byte boundary. Prior bytes up to `dict` are the
    available dictionary. The pending low bits belong to the caller, not padding. -/
def compress (cfg : Opts) (input : ByteArray) (start len dict : Nat) (last : Bool) : Bits :=
  let n := min len (input.size-start)
  if n == 0 then emitTokens (put {} (if last then 3 else 2) 3) fixedLL fixedD #[]
  else
    let m := matchTable input start n dict
    cutOptimize cfg input start n m last

end Pig.Zopf
