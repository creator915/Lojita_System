import Pastel.Core
namespace Pastel.Generate

open Pastel.Core

-- SplitMix64: the caller provides the seed; these routines need no global RNG.
private def increment : UInt64 := 0x9e3779b97f4a7c15

private def word (s : UInt64) : UInt64 :=
  let x := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let y := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  y ^^^ (y >>> 31)

private def unitDraw (w : UInt64) : Float :=
  (w >>> 11).toFloat / 9007199254740992

private def rgbKey (c : Color) : UInt64 :=
  let (r,g,b) := rgb c
  ((byte r).toUInt64 <<< 16) ||| ((byte g).toUInt64 <<< 8) ||| (byte b).toUInt64

private def rgbColor (w : UInt64) : Color :=
  fromBytes (((w >>> 16) &&& 255).toNat) (((w >>> 8) &&& 255).toNat) ((w &&& 255).toNat)

def randomBatch (sp : Spaces) (strategy : String) (count seed : Nat) : List Color × Nat := Id.run do
  let mut s := seed.toUInt64
  let mut acc := []
  let draw : UInt64 → Color × UInt64 :=
    if strategy == "rgb" then fun r =>
      let r := r + increment
      (rgbColor (word r), r)
    else if strategy == "gray" then fun r =>
      let r := r + increment
      (hsl 0 0 (unitDraw (word r)), r)
    else if strategy == "lch_hue" then fun r =>
      let r := r + increment
      (rgbColor (rgbKey (sp.fromLch (70, 35, 360 * unitDraw (word r)) 1)), r)
    else fun r =>
      let a := r + increment
      let b := a + increment
      let c := b + increment
      (hsl (360 * unitDraw (word a)) (0.2 + 0.6 * unitDraw (word b))
          (0.3 + 0.4 * unitDraw (word c)), c)
  for _ in [:count] do
    let (c,r) := draw s
    s := r
    acc := c :: acc
  return (acc.reverse, s.toNat)

def randomColors (sp : Spaces) (strategy : String) (count seed : Nat) : List Color :=
  (randomBatch sp strategy count seed).1

-- Fisher-Yates with a rejection zone. The (usually unused) fuel bounds a run
-- of rejections: word permutes UInt64 and increment is odd.
private def drawIndex (bound : Nat) (s : UInt64) : Nat × UInt64 :=
  let b := bound.toUInt64
  let cut := (0 - b) % b
  let rec go (fuel : Nat) (r : UInt64) : Nat × UInt64 :=
    let r := r + increment
    let w := word r
    match fuel with
    | 0 => ((w % b).toNat, r)
    | n+1 => if w >= cut then ((w % b).toNat, r) else go n r
  go cut.toNat s

def shuffle {α : Type} (seed : Nat) (xs : List α) : List α := Id.run do
  let mut a := xs.toArray
  let mut s := seed.toUInt64
  let n := a.size
  for k in [1:n] do
    let i := n - k
    let (j,r) := drawIndex (i+1) s
    s := r
    a := a.swapIfInBounds i j
  return a.toList

private def square (x : Float) := x*x

private structure Sample where
  color : Color
  key : UInt64
  light : Float
  ca : Float
  cb : Float
  chroma : Float
  deriving Inhabited

private def sample (sp : Spaces) (de : Bool) (c : Color) (key : UInt64) : Sample :=
  let (l,a,b) := sp.lab c
  {color := c, key := key, light := l, ca := a, cb := b,
   chroma := if de then (square a + square b).sqrt else 0}

private def sampleKey (sp : Spaces) (de : Bool) (key : UInt64) : Sample :=
  sample sp de (rgbColor key) key

private def radians : Float := 0.017453292519943295
private def piF : Float := 3.141592653589793

-- For DE00, sqrt(C^7/(C^7+25^7)), without general real exponentiation.
private def chromaFactor (c : Float) : Float :=
  let q := c / 25
  let q2 := q*q
  let z := q2*q2*q2*q
  (z / (z+1)).sqrt

private def angle (b a : Float) : Float :=
  if a == 0 && b == 0 then 0 else
  let h := Float.atan2 b a
  if h < 0 then h + 2*piF else h

private def deltaE2000 (p q : Sample) : Float :=
  let g1 := 1 + 0.5 * (1 - chromaFactor ((p.chroma + q.chroma)/2))
  let ap := p.ca*g1
  let aq := q.ca*g1
  let c1 := (ap*ap + p.cb*p.cb).sqrt
  let c2 := (aq*aq + q.cb*q.cb).sqrt
  let h1 := angle p.cb ap
  let h2 := angle q.cb aq
  let dh := h2-h1
  let sh := h1+h2
  let achrom := c1 == 0 || c2 == 0
  let diffH := if achrom then 0 else if dh > piF then dh-2*piF
    else if dh < -piF then dh+2*piF else dh
  let h := if achrom then sh else if dh.abs <= piF then sh/2
    else if sh < 2*piF then sh/2 + piF else sh/2 - piF
  let t := 1 - 0.17 * (h - 30*radians).cos + 0.24 * (2*h).cos
    + 0.32 * (3*h + 6*radians).cos - 0.20 * (4*h - 63*radians).cos
  let lm2 := square ((p.light+q.light)/2 - 50)
  let cm := (c1+c2)/2
  let dl := (q.light-p.light) / (1 + 0.015*lm2/(20+lm2).sqrt)
  let dc := (c2-c1) / (1 + 0.045*cm)
  let dH := 2 * (c1*c2).sqrt * (diffH/2).sin / (1 + 0.015*cm*t)
  let rot := 60*radians * (-(square ((h/radians - 275)/25))).exp
  (max 0 (dl*dl + dc*dc + dH*dH - 2 * chromaFactor cm * rot.sin * dc * dH)).sqrt

@[inline] private def distanceOf (de : Bool) (p q : Sample) : Float :=
  if de then deltaE2000 p q else
  (square (p.light-q.light) + square (p.ca-q.ca) + square (p.cb-q.cb)).sqrt

-- Prefix traversal: keep the first color, then maximize the distance to the
-- closest color in the prefix. Swapping into place also fixes the tie order.
private def spreadOrder (de : Bool) (colors : Array Sample) : Array Sample := Id.run do
  let n := colors.size
  let mut xs := colors
  let mut dists := Array.replicate n (1e20 : Float)
  for i in [1:n] do
    let prev := xs[i-1]!
    let mut best := i
    let mut high := (-1 : Float)
    for j in [i:n] do
      let v := min dists[j]! (distanceOf de prev xs[j]!)
      dists := dists.set! j v
      if v > high then
        high := v
        best := j
    xs := xs.swapIfInBounds i best
    dists := dists.swapIfInBounds i best
  return xs

private def digits := "0123456789abcdef".toList.toArray

private def hexByte (b : UInt64) : String :=
  String.ofList [digits[((b >>> 4) &&& 15).toNat]!, digits[(b &&& 15).toNat]!]

private def labelOf (p : Sample) : String :=
  hexByte (p.key >>> 16) ++ hexByte (p.key >>> 8) ++ hexByte p.key ++
    (if p.color.a == 1 then "" else hexByte (byte p.color.a).toUInt64)

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def paletteLine (xs : Array Sample) : String :=
  String.join (xs.toList.map fun p => labelOf p ++ " ")

private def matrix (de : Bool) (xs : Array Sample) : String := Id.run do
  let mut s := "\n\n        " ++ paletteLine xs ++ "\n\n"
  for p in xs do
    s := s ++ labelOf p ++ "  "
    for q in xs do
      if p.key == q.key && p.color.a == q.color.a then
        s := s ++ "       "
      else
        let d := fixed 2 (distanceOf de p q)
        s := s ++ spaces (6-d.length) ++ d ++ " "
    s := s ++ "\n"
  return s ++ "\n\n"

-- Diagonal entries in the distance cache must not win a nearest-neighbor search.
private def far : Float := 1.0 / 0.0

private structure Hit where
  j : Nat
  d : Float
  deriving Inhabited

private structure Quality where
  mean : Float
  least : Float
  left : Nat
  right : Nat
  deriving Inhabited

private structure Model where
  xs : Array Sample
  ds : FloatArray
  near : Array Hit
  quality : Quality

private def score (nn : Array Hit) (locked : Nat) (denom : Float) : Quality := Id.run do
  let mut total := 0.0
  let mut least := far
  let mut a := 0
  let mut b := 0
  for i in [:nn.size] do
    let v := nn[i]!
    -- Fixed-to-fixed edges do not enter the energy.
    if i >= locked || v.j >= locked then
      total := total + v.d
      if v.d < least then
        least := v.d
        a := i
        b := v.j
  return ⟨total/denom, least, a, b⟩

private def initialModel (de : Bool) (xs : Array Sample) (locked : Nat) (denom : Float) : Model := Id.run do
  let n := xs.size
  let mut ds := FloatArray.emptyWithCapacity (n*n)
  let mut nn := #[]
  for i in [:n] do
    let p := xs[i]!
    let mut best : Hit := ⟨i, far⟩
    for j in [:n] do
      let d := if i == j then far else if j < i then ds[j*n+i]! else distanceOf de p xs[j]!
      ds := ds.push d
      if d < best.d then best := ⟨j,d⟩
    nn := nn.push best
  return ⟨xs, ds, nn, score nn locked denom⟩

-- Local proposals take a step in byte RGB; clipping, rather than wrapping,
-- allows the optimizer to explore the faces and corners of the gamut.
private def perturbChannel (v step : UInt64) : UInt64 :=
  -- Magnitude 0,...,9, with an independent sign.
  let delta := ((step &&& 0xffff) * 10) >>> 16
  if step &&& 0x10000 == 0 then min 255 (v + delta)
  else if delta > v then 0 else v-delta

private def perturb (key w : UInt64) : UInt64 :=
  let r := perturbChannel (key >>> 16) (w >>> 34)
  let g := perturbChannel ((key >>> 8) &&& 255) (w >>> 17)
  let b := perturbChannel (key &&& 255) w
  (r <<< 16) ||| (g <<< 8) ||| b

private def earlier (d : Float) (j : Nat) (v : Hit) : Bool :=
  d < v.d || (d == v.d && j < v.j)

-- Replacing k leaves a row's old minimum unchanged unless the new distance
-- wins or its former nearest neighbor moved away. In the latter case only
-- cached distances are needed. Ties agree with a full left-to-right scan.
private def changedHit (m : Model) (i k : Nat) (d : Float) : Hit := Id.run do
  let h := m.near[i]!
  if h.j != k then return if earlier d k h then ⟨k,d⟩ else h
  if d <= h.d then return ⟨k,d⟩
  let n := m.xs.size
  let start := i*n
  let mut best : Hit := ⟨k,d⟩
  for j in [:n] do
    if j != k then
      let v := m.ds[start+j]!
      if earlier v j best then best := ⟨j,v⟩
  return best

private def saveRow (cache : FloatArray) (k : Nat) (row : FloatArray) : FloatArray := Id.run do
  let mut ds := cache
  let n := row.size
  for i in [:n] do
    let v := row[i]!
    ds := ds.set! (i*n+k) v
    ds := ds.set! (k*n+i) v
  return ds

-- Score a one-color replacement. Each cached nearest neighbor is visited
-- once. The changed palette and pairwise distance cache are only committed
-- if the Metropolis test accepts the move.
private def considerRow (m : Model) (row : FloatArray) (rowBest : Hit) (p : Sample)
    (k locked : Nat) (denom temp : Float) (fine : Bool) (chance : UInt64) : Model := Id.run do
  let n := row.size
  let mut nn := Array.emptyWithCapacity n
  let mut total := 0.0
  let mut least := far
  let mut a := 0
  let mut b := 0
  for i in [:n] do
    let h := if i == k then rowBest else changedHit m i k row[i]!
    nn := nn.push h
    if i >= locked || h.j >= locked then
      total := total + h.d
      if h.d < least then
        least := h.d
        a := i
        b := h.j
  let mean := total/denom
  if !fine && mean < m.quality.mean &&
      unitDraw chance >= ((mean-m.quality.mean)/temp).exp then
    return m
  return ⟨m.xs.set! k p, saveRow m.ds k row, nn, ⟨mean,least,a,b⟩⟩

private def broadStep (sp : Spaces) (de : Bool) (locked : Nat) (denom temp : Float)
    (w chance : UInt64) (m : Model) : Model := Id.run do
  let n := m.xs.size
  let k := locked + (w >>> 32).toNat % (n-locked)
  let key := w &&& 0xffffff
  if key == m.xs[k]!.key then return m
  let p := sampleKey sp de key
  let mut row := FloatArray.emptyWithCapacity n
  let mut best : Hit := ⟨k,far⟩
  for j in [:n] do
    let d := if j == k then far else distanceOf de p m.xs[j]!
    if d < best.d then best := ⟨j,d⟩
    row := row.push d
  return considerRow m row best p k locked denom temp false chance

-- In the fine phase only one endpoint of the current closest pair changes.
-- Every untouched edge already exceeds the acceptance threshold. Testing
-- the other endpoint first rejects many trials with just one distance call.
private def fineStep (de : Bool) (p : Sample) (k other locked : Nat) (denom temp : Float)
    (chance : UInt64) (m : Model) : Model := Id.run do
  let n := m.xs.size
  let threshold := m.quality.least + temp * (unitDraw chance).log
  let first := distanceOf de p m.xs[other]!
  if first < threshold then return m
  let mut row := FloatArray.emptyWithCapacity n
  let mut best : Hit := ⟨k, far⟩
  for j in [:n] do
    let d := if j == k then far else if j == other then first else distanceOf de p m.xs[j]!
    if d < threshold then return m
    if d < best.d then best := ⟨j,d⟩
    row := row.push d
  return considerRow m row best p k locked denom temp true chance

-- Bounded direct-mapped cache for RGB→Lab. As the local walk cools,
-- the same byte colors (especially along gamut boundaries) recur often.
private def memoSlot (key : UInt64) : Nat :=
  (((key * 0x9e3779b1) &&& 0xffffffff) >>> 21).toNat

private def field (d : Float) : String :=
  let s := fixed 2 d
  s ++ spaces (6-s.length)

private def progress (i : Nat) (temp : Float) (m : Model) : String :=
  let num := toString i
  "[" ++ spaces (10-num.length) ++ num ++ "] D_mean = " ++ field m.quality.mean ++
    "; D_min = " ++ field m.quality.least ++ "; T = " ++ fixed 6 temp ++ " " ++
    paletteLine m.xs ++ "\n"

private def anneal (sp : Spaces) (de fine verbose : Bool) (locked : Nat) (seed : UInt64)
    (model : Model) : Model × UInt64 × String := Id.run do
  let denom := (model.xs.size-locked).toUInt64.toFloat
  let blocks := if fine then 200 else 100
  let cooling : Float := if fine then 0.98 else 0.95
  let mut temp : Float := if fine then 0.5 else 3
  let mut m := model
  let mut s := seed
  let mut trace := ""
  let mut memo := if fine then Array.replicate 2048 { (default : Sample) with key := 0x1000000 } else #[]
  for t in [:blocks] do
    for j in [:1000] do
      let w := word (s+increment)
      s := s + increment + increment
      if fine then
        let a := m.quality.left
        let b := m.quality.right
        let useA := b < locked || (a >= locked && w >>> 63 == 0)
        let k := if useA then a else b
        let key := perturb m.xs[k]!.key w
        if key != m.xs[k]!.key then
          let slot := memoSlot key
          let mut p := memo[slot]!
          if p.key != key then
            p := sampleKey sp de key
            memo := memo.set! slot p
          m := fineStep de p k (if useA then b else a) locked denom temp (word s) m
      else
        m := broadStep sp de locked denom temp w (word s) m
      if verbose && j == 0 && t % 5 == 0 then
        trace := trace ++ progress (1000*t) temp m
    temp := temp * cooling
  return (m,s,trace)

def distinct (sp : Spaces) (metric : String) (count seed : Nat) (fixedColors : List Color)
    (verbose : Bool) : List Color × String := Id.run do
  let de := metric == "CIEDE2000"
  let mut xs := ((fixedColors.take count).map fun c => sample sp de c (rgbKey c)).toArray
  let locked := xs.size
  let mut s := seed.toUInt64
  let mut trace := ""
  for _ in [locked:count] do
    s := s + increment
    xs := xs.push (sampleKey sp de (word s &&& 0xffffff))
  if count > 1 && locked < count then
    let m := initialModel de xs locked (count-locked).toUInt64.toFloat
    let (b,r,t1) := anneal sp de false verbose locked s m
    let (f,_,t2) := anneal sp de true verbose locked r b
    xs := f.xs
    trace := t1 ++ t2
  let ordered := spreadOrder de xs
  return (ordered.toList.map (·.color), if verbose then trace ++ matrix de ordered else "")

end Pastel.Generate
