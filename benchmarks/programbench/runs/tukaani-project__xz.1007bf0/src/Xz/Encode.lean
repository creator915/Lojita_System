import Xz.Types
namespace Xz.Encode
open Xz.Types

-- Raw-codec layer. All positions in the input are block-relative and all
-- distances in the parser (including the recent-distance queue) are one-based.
private inductive Finder where
  | hc3 | hc4 | bt2 | bt3 | bt4
  deriving Inhabited

private def Finder.width : Finder → Nat
  | .bt2 => 2
  | .bt3 | .hc3 => 3
  | .bt4 | .hc4 => 4

private def Finder.isTree : Finder → Bool
  | .hc3 | .hc4 => false
  | _ => true

-- A zero depth is a request for automatic tuning, not a zero probe budget.
-- Resolve it *after* applying overrides, using the final finder and nice length.
private structure Tuning where
  finder : Finder
  nice : Nat
  depth : Nat
  fast : Bool

private def presetTuning (level : Nat) (extreme : Bool) : Tuning :=
  if extreme then
    if level = 3 || level = 5 then ⟨.bt4, 192, 0, false⟩
    else ⟨.bt4, 273, 512, false⟩
  else if level < 4 then
    ⟨if level = 0 then .hc3 else .hc4, if level < 2 then 128 else 273,
      #[4, 8, 24, 48][level]!, true⟩
  else ⟨.bt4, if level = 4 then 16 else if level = 5 then 32 else 64, 0, false⟩

private def tuneOne (t : Tuning) (field : String) : Tuning :=
  match field.splitOn "=" with
  | [k, v] =>
    let value := v.trimAscii.toString
    match k.trimAscii.toString with
    | "preset" =>
      let extreme := value.endsWith "e"
      let number := if extreme then (value.dropEnd 1).toString else value
      match number.toNat? with
      | some n => if n <= 9 then presetTuning n extreme else t
      | none => t
    | "mode" =>
      if value == "fast" then { t with fast := true }
      else if value == "normal" then { t with fast := false } else t
    | "mf" =>
      match value with
      | "hc3" => { t with finder := .hc3 }
      | "hc4" => { t with finder := .hc4 }
      | "bt2" => { t with finder := .bt2 }
      | "bt3" => { t with finder := .bt3 }
      | "bt4" => { t with finder := .bt4 }
      | _ => t
    | "nice" =>
      match value.toNat? with
      | some n => if 2 <= n && n <= 273 then { t with nice := n } else t
      | none => t
    | "depth" =>
      match value.toNat? with
      | some n => if n <= 0xffffffff then { t with depth := n } else t
      | none => t
    | _ => t
  | _ => t

private structure Params where
  lc : Nat
  lpMask : Nat
  psMask : Nat
  window : Nat
  nice : Nat
  depth : Nat
  hashBytes : Nat
  treeSearch : Bool
  fast : Bool
  prop : UInt8

-- The caller supplies the effective dictionary and literal/position contexts
-- (also needed in the headers). Only the terminal filter selects the parser.
private def parameters (c : Config) (fs : List Filter) : Params :=
  let lc := min 8 c.lc
  let lp := min 4 c.lp
  let pb := min 4 c.pb
  let base := presetTuning c.preset c.extreme
  let t := match fs.getLast?.map Filter.options with
    | none => base
    | some opts => (opts.splitOn ",").foldl tuneOne base
  let nice := max t.finder.width t.nice
  let treeSearch := t.finder.isTree
  { lc, lpMask := (1 <<< lp) - 1, psMask := (1 <<< pb) - 1,
    window := max 4096 (dictionary c), nice,
    depth := if t.depth != 0 then t.depth
             else if treeSearch then 16 + nice / 2 else 4 + nice / 4,
    hashBytes := t.finder.width, treeSearch, fast := t.fast,
    prop := UInt8.ofNat ((pb * 5 + lp) * 9 + lc) }

private structure RangeEnc where
  low : Nat := 0
  width : Nat := 0xffffffff
  cache : Nat := 0
  pending : Nat := 1
  out : Data := #[]
  deriving Inhabited

-- A leading FF cannot be emitted until we know whether a carry will pass
-- through it. 'cache' and the following pending-1 FF bytes form one group.
private def shiftLow (r : RangeEnc) : RangeEnc := Id.run do
  let carry := r.low >>> 32
  let low := (r.low &&& 0xffffff) <<< 8
  if r.low < 0xff000000 || carry != 0 then
    let mut a := r.out.push (UInt8.ofNat (r.cache + carry))
    for _ in [1:r.pending] do
      a := a.push (UInt8.ofNat (255 + carry))
    return { r with low, cache := (r.low >>> 24) &&& 255, pending := 1, out := a }
  return { r with low, pending := r.pending + 1 }

private def putInterval (r : RangeEnc) (delta width : Nat) : RangeEnc :=
  if width < 0x1000000 then shiftLow { r with low := r.low + delta, width := width <<< 8 }
  else { r with low := r.low + delta, width }

private def finishRange (r : RangeEnc) : Data := Id.run do
  let mut t := r
  for _ in [:5] do t := shiftLow t
  return t.out

-- The model arrays use private offsets; only their context partition, not
-- their storage layout, is part of the wire format.
private def repFlag := 192
private def repGrp0 := 204
private def repGrp1 := 216
private def repGrp2 := 228
private def repLong := 240
private def distSlot := 432
private def distTail := 688
private def alignTree := 1008
private def lenTree := 1024
private def repLenTree := 1540
private def litTree := 2112

private structure Entropy where
  rc : RangeEnc
  probs : Array Nat

private def fresh (p : Params) : Entropy :=
  ⟨{}, Array.replicate (litTree + (768 <<< p.lc) * (p.lpMask + 1)) 1024⟩

private def modelBit (e : Entropy) (i b : Nat) : Entropy :=
  let ⟨r, ps⟩ := e
  let p := ps[i]!
  let split := (r.width >>> 11) * p
  if b = 0 then
    ⟨putInterval r 0 split, ps.set! i (p + ((2048 - p) >>> 5))⟩
  else
    ⟨putInterval r split (r.width - split), ps.set! i (p - (p >>> 5))⟩

private def directBits (e : Entropy) (n x : Nat) : Entropy := Id.run do
  let mut r := e.rc
  for j in [:n] do
    let w := r.width >>> 1
    r := putInterval r (if ((x >>> (n-1-j)) &&& 1) = 0 then 0 else w) w
  return ⟨r, e.probs⟩

-- Emission and price estimation walk the very same model trees.
private structure Bits (S : Type) where
  bit : S → Nat → Nat → S
  direct : S → Nat → Nat → S

private def encoder : Bits Entropy := ⟨modelBit, directBits⟩

private def tree {S : Type} (w : Bits S) (s : S) (base n x : Nat) (rev : Bool := false) : S := Id.run do
  let mut acc := s
  let mut node := 1
  for j in [:n] do
    let b := (x >>> (if rev then j else n-1-j)) &&& 1
    acc := w.bit acc (base + node) b
    node := 2*node + b
  return acc

private def lengthBits {S : Type} (w : Bits S) (s : S) (base ps len : Nat) : S :=
  if len < 10 then tree w (w.bit s base 0) (base + 2 + 8*ps) 3 (len-2)
  else
    let s := w.bit s base 1
    if len < 18 then tree w (w.bit s (base+1) 0) (base + 130 + 8*ps) 3 (len-10)
    else tree w (w.bit s (base+1) 1) (base + 258) 8 (len-18)

private def distanceBits {S : Type} (w : Bits S) (s : S) (len dist : Nat) : S :=
  let d := dist - 1
  let high := d.log2
  let slot := if d < 4 then d else high*2 + ((d >>> (high-1)) &&& 1)
  let s := tree w s (distSlot + 64 * min 3 (len-2)) 6 slot
  if slot < 4 then s else
    let n := slot / 2 - 1
    let tailVal := d - ((2 + slot % 2) <<< n)
    if slot < 14 then tree w s (distTail + 32*(slot-4)) n tailVal true
    else tree w (w.direct s (n-4) (tailVal >>> 4)) alignTree 4 tailVal true

private structure History where
  state : Nat := 0
  r0 : Nat := 1
  r1 : Nat := 1
  r2 : Nat := 1
  r3 : Nat := 1
  deriving Inhabited

private def recent (h : History) (i : Nat) : Nat :=
  if i = 0 then h.r0 else if i = 1 then h.r1 else if i = 2 then h.r2 else h.r3

private inductive Token where
  | lit
  | rep (index length : Nat)
  | copy (distance length : Nat)
  deriving Inhabited

private def Token.size : Token → Nat
  | .lit => 1
  | .rep _ n | .copy _ n => n

private def advance (h : History) (t : Token) : History :=
  match t with
  | .lit =>
    { h with state := if h.state < 4 then 0 else if h.state < 10 then h.state - 3 else h.state - 6 }
  | .copy d _ => ⟨if h.state < 7 then 7 else 10, d, h.r0, h.r1, h.r2⟩
  | .rep i n =>
    let state := if h.state < 7 then (if n = 1 then 9 else 8) else 11
    match i with
    | 0 => { h with state }
    | 1 => { h with state, r0 := h.r1, r1 := h.r0 }
    | 2 => ⟨state, h.r2, h.r0, h.r1, h.r3⟩
    | _ => ⟨state, h.r3, h.r0, h.r1, h.r2⟩

private def literalBits {S : Type} (w : Bits S) (s : S) (p : Params)
    (input : Data) (pos : Nat) (h : History) : S := Id.run do
  let prev := if pos = 0 then 0 else input[pos-1]!.toNat
  let ctx := ((pos &&& p.lpMask) <<< p.lc) + (prev >>> (8-p.lc))
  let base := litTree + 768 * ctx
  let x := input[pos]!.toNat
  let m := if h.state < 7 then 0 else input[pos-h.r0]!.toNat
  let mut same : Bool := h.state >= 7
  let mut node := 1
  let mut acc := s
  for j in [:8] do
    let b := (x >>> (7-j)) &&& 1
    let mb := (m >>> (7-j)) &&& 1
    let extra := if same then 256*(1+mb) else 0
    acc := w.bit acc (base + extra + node) b
    same := same && b == mb
    node := 2*node + b
  return acc

private def repIndexBits {S : Type} (w : Bits S) (s : S) (st ps i n : Nat) : S :=
  if i = 0 then
    w.bit (w.bit s (repGrp0+st) 0) (repLong + st*16 + ps) (if n = 1 then 0 else 1)
  else
    let s := w.bit s (repGrp0+st) 1
    if i = 1 then w.bit s (repGrp1+st) 0
    else w.bit (w.bit s (repGrp1+st) 1) (repGrp2+st) (i-2)

private def emit {S : Type} (w : Bits S) (s : S) (p : Params)
    (input : Data) (pos : Nat) (h : History) (t : Token) : S :=
  let ps := pos &&& p.psMask
  let m := h.state * 16 + ps
  match t with
  | .lit => literalBits w (w.bit s m 0) p input pos h
  | .rep i n =>
    let s := w.bit (w.bit s m 1) (repFlag + h.state) 1
    let s := repIndexBits w s h.state ps i n
    if n = 1 then s else lengthBits w s repLenTree ps n
  | .copy d n =>
    let s := w.bit (w.bit s m 1) (repFlag + h.state) 0
    distanceBits w (lengthBits w s lenTree ps n) n d

-- The parser looks ahead and may query a position again. Index the immutable
-- input once, so a second query observes exactly the same dictionary as the
-- first. Zero is the null link; other links are positions plus one.
private structure Links where
  short : Array Nat        -- packed distances from the fixed prefix tables
  main : Array Nat         -- HC predecessor, or BT record slice start (+ sentinel)
  records : Array Nat      -- BT only: strictly increasing prefix lengths per slice

private def mixTable : Array Nat := Id.run do
  let mut a := Array.mkEmpty 256
  for b in [:256] do
    let mut v := b
    for _ in [:8] do v := (v >>> 1) ^^^ (if v % 2 = 1 then 0xedb88320 else 0)
    a := a.push v
  return a

private def commonFrom (input : Data) (pos src first cap : Nat) : Nat := Id.run do
  for j in [first:cap] do
    if input[pos+j]! != input[src+j]! then return j
  return cap

private def overlap (input : Data) (pos dist cap : Nat) : Nat :=
  if dist = 0 || pos < dist then 0 else commonFrom input pos (pos-dist) 0 cap

private structure TreeIndex where
  sons : Array Nat
  records : Array Nat
  hintDist : Nat
  hintEnd : Nat

-- Split the previous root around the new suffix, accumulating the smaller
-- and greater suffixes in two subtrees. At an equal nice prefix the
-- newer position takes the old one's children. At exhaustion, cut the spine.
private def insertTree (p : Params) (input : Data) (pos root period : Nat)
    (bt : TreeIndex) : TreeIndex := Id.run do
  let cap := min p.nice (input.size-pos)
  let mut lo := 2 * (pos % period)
  let mut hi := lo+1
  let mut nl := 0
  let mut nh := 0
  let mut best := p.hashBytes-1
  let mut link := root
  let ⟨children, pool, hintD, hintEnd⟩ := bt
  let mut sons := children
  let mut records := pool
  let mut rootD := 0
  let mut rootEnd := pos
  for _ in [:p.depth] do
    if link = 0 then break
    let src := link-1
    let d := pos-src
    if d > p.window then break
    -- Reuse only a proved-equal interval at the same distance. In a long
    -- periodic run this avoids rereading 'nice' bytes at every insertion.
    let known := if link = root && hintD = d then min cap (hintEnd-pos) else min nl nh
    let n := commonFrom input pos src known cap
    if link = root then
      rootD := d
      rootEnd := pos+n
    if n > best then
      best := n
      records := records.push ((d <<< 9) + n)
    let child := 2 * (src % period)
    if n = cap then
      let left := sons[child]!
      let right := sons[child+1]!
      return ⟨(sons.set! lo left).set! hi right, records, rootD, rootEnd⟩
    if input[src+n]! < input[pos+n]! then
      sons := sons.set! lo link
      lo := child+1
      nl := n
      link := sons[lo]!
    else
      sons := sons.set! hi link
      hi := child
      nh := n
      link := sons[hi]!
  return ⟨(sons.set! lo 0).set! hi 0, records, rootD, rootEnd⟩

private def bucketBits (p : Params) : Nat :=
  if p.hashBytes = 2 then 16 else
    let n := max 16 (min 31 (p.window-1).log2)
    if n <= 24 then n else if p.hashBytes = 3 then 24 else n-1

private def indexInput (p : Params) (input : Data) : Links := Id.run do
  let count := input.size+1-p.hashBytes
  if count = 0 then return ⟨#[],#[],#[]⟩
  let buckets := 1 <<< bucketBits p
  -- Shared empty pages make a dictionary-sized hash mask cheap on a small
  -- input. Take ownership of a page before changing it.
  let mut pages := Array.replicate (buckets / 256) (Array.replicate 256 0)
  let mut head2 := Array.replicate (if p.hashBytes >= 3 then 1024 else 0) 0
  let mut head3 := Array.replicate (if p.hashBytes = 4 then 65536 else 0) 0
  let mut ss := Array.mkEmpty count
  let mut main := Array.mkEmpty (count+1)
  let period := min count (p.window+1)
  let mut bt : TreeIndex := ⟨Array.replicate (if p.treeSearch then 2*period else 0) 0, #[], 0, 0⟩
  for pos in [:count] do
    let a := input[pos]!.toNat
    let b := input[pos+1]!.toNat
    let mut key := a ||| (b <<< 8)
    let mut d2 := 0
    let mut d3 := 0
    if p.hashBytes >= 3 then
      let k2 := mixTable[a]! ^^^ b
      let i2 := k2 &&& 1023
      let l2 := head2[i2]!
      if l2 != 0 && pos+1-l2 <= p.window then d2 := pos+1-l2
      head2 := head2.set! i2 (pos+1)
      key := k2 ^^^ (input[pos+2]!.toNat <<< 8)
      if p.hashBytes = 4 then
        let i3 := key &&& 65535
        let l3 := head3[i3]!
        if l3 != 0 && pos+1-l3 <= p.window then d3 := pos+1-l3
        head3 := head3.set! i3 (pos+1)
        key := key ^^^ (mixTable[input[pos+3]!.toNat]! <<< 5)
    ss := ss.push ((d3 <<< 32) + d2)
    let ix := key &&& (buckets-1)
    let pi := ix >>> 8
    let j := ix &&& 255
    let (page, rest) := pages.swapAt! pi #[]
    let root := page[j]!
    pages := rest.set! pi (page.set! j (pos+1))
    if p.treeSearch then
      main := main.push bt.records.size
      bt := insertTree p input pos root period bt
    else main := main.push root
  return ⟨ss, main.push bt.records.size, bt.records⟩

private structure Hit where
  dist : Nat := 0
  len : Nat := 0
  deriving Inhabited

private def copies (p : Params) (input : Data) (prev : Links) (pos cap : Nat) : Array Hit := Id.run do
  if input.size - pos < p.hashBytes || cap < 2 then return #[]
  let q := prev.short[pos]!
  let mut hits : Array Hit := #[]
  let mut longest := 1
  for i in [:p.hashBytes-2] do
    let d := if i = 0 then q &&& 0xffffffff else q >>> 32
    if d != 0 then
      let n := overlap input pos d cap
      if n >= min cap (i+2) && n > longest then
        hits := hits.push ⟨d,n⟩
        longest := n
        if n >= p.nice || n = cap then return hits
  if p.treeSearch then
    for j in [prev.main[pos]!:prev.main[pos+1]!] do
      let code := prev.records[j]!
      let n := min cap (code &&& 511)
      if n > longest then
        let d := code >>> 9
        let n := if n = p.nice then commonFrom input pos (pos-d) n cap else n
        hits := hits.push ⟨d,n⟩
        longest := n
        if n >= p.nice || n = cap then break
  else
    let mut link := prev.main[pos]!
    for _ in [:p.depth] do
      if link = 0 then break
      let src := link-1
      let d := pos-src
      if d > p.window then break
      if input[pos+longest]! == input[src+longest]! then
        let n := commonFrom input pos src 0 cap
        if n >= min cap p.hashBytes && n > longest then
          hits := hits.push ⟨d,n⟩
          longest := n
          if n >= p.nice || n = cap then break
      link := prev.main[src]!
  return hits

private structure Choices where
  lens : Array Nat
  bestRep : Nat
  repLength : Nat
  hits : Array Hit
  deriving Inhabited

private def choices (p : Params) (input : Data) (prev : Links)
    (h : History) (pos stop : Nat) : Choices := Id.run do
  let cap := min 273 (stop-pos)
  let mut lens : Array Nat := #[]
  let mut best := 0
  let mut longest := 0
  for i in [:4] do
    let d := recent h i
    let n := if i != 0 && d = h.r0 then lens[0]!
             else if i > 1 && d = h.r1 then lens[1]!
             else if i > 2 && d = h.r2 then lens[2]!
             else overlap input pos d cap
    lens := lens.push n
    if n > longest then
      best := i
      longest := n
  return ⟨lens, best, longest, copies p input prev pos cap⟩

private def lastHit (ch : Choices) : Hit := ch.hits.back?.getD {}

private def niceToken (p : Params) (ch : Choices) : Option Token := Id.run do
  if ch.repLength >= p.nice then
    -- Fast mode accepts the first sufficiently long recent distance. Normal
    -- mode compares all four repeat lengths before taking the shortcut.
    if p.fast then
      for i in [:4] do
        if ch.lens[i]! >= p.nice then return some (.rep i ch.lens[i]!)
    return some (.rep ch.bestRep ch.repLength)
  let h := lastHit ch
  return if h.len >= p.nice then some (.copy h.dist h.len) else none

private def fastToken (p : Params) (input : Data) (prev : Links) (hist : History)
    (pos stop : Nat) (ch : Choices) : Token := Id.run do
  let mut i := ch.hits.size - 1
  let mut m := lastHit ch
  for _ in [:i] do
    let q := ch.hits[i-1]!
    if q.len + 1 != m.len || m.dist <= q.dist*128 then break
    m := q
    i := i-1
  if m.len = 2 && m.dist > 128 then m := {}
  let rl := ch.repLength
  if rl >= 2 && (rl+1 >= m.len || (rl+2 >= m.len && m.dist > 512) ||
      (rl+3 >= m.len && m.dist > 32768)) then
    return .rep ch.bestRep rl
  if m.len < 2 then return .lit
  if pos + 2 < stop then
    let look := choices p input prev hist (pos+1) stop
    let f := lastHit look
    if f.len >= 2 && ((f.len >= m.len && f.dist < m.dist) ||
        (f.len = m.len+1 && f.dist <= 128*m.dist) || f.len > m.len+1 ||
        (f.len+1 >= m.len && m.len >= 3 && m.dist > f.dist*128)) then return .lit
    if look.repLength >= max 2 (m.len-1) then return .lit
  return .copy m.dist m.len

-- Binary information costs, rounded to sixteenths of a bit. Evaluating
-- log2 on the 16th power gives a fixed-point table without floating point.
private def tariffs : Array Nat := Id.run do
  let mut a := #[]
  for i in [:128] do
    a := a.push (176 - ((16*i + 8)^16).log2)
  return a

private def tariff (p b : Nat) : Nat :=
  tariffs[(if b = 0 then p else 2047-p) >>> 4]!

private def charge (probs : Array Nat) : Bits Nat where
  bit := fun cost i b => cost + tariff probs[i]! b
  direct := fun cost n _ => cost + 16*n

private def lengthRow (w : Bits Nat) (base ps limit : Nat) : Array Nat := Id.run do
  let mut row := Array.mkEmpty (limit-1)
  for n in [2:limit+1] do row := row.push (lengthBits w 0 base ps n)
  return row

private def neutralRow : Array Nat :=
  lengthRow ⟨fun cost _ b => cost + tariff 1024 b, fun cost n _ => cost + 16*n⟩ lenTree 0 273

private structure LengthCache where
  rows : Array (Array Nat) := Array.replicate 16 neutralRow
  uses : Array Nat := Array.replicate 16 0

private def updateRow (c : LengthCache) (p : Params) (probs : Array Nat) (base ps : Nat) : LengthCache :=
  let n := c.uses[ps]! + 1
  if n+1 >= p.nice then
    ⟨c.rows.set! ps (lengthRow (charge probs) base ps p.nice), c.uses.set! ps 0⟩
  else { c with uses := c.uses.set! ps n }

private structure PriceBook where
  len : LengthCache := {}
  repLen : LengthCache := {}
  dist : Array Nat
  align : Array Nat
  copies : Nat := 0
  farCopies : Nat := 0

private def bookFrom (ps : Array Nat) : PriceBook := { dist := ps, align := ps }

private def account (b : PriceBook) (p : Params) (probs : Array Nat) (pos : Nat) (t : Token) : PriceBook :=
  let ps := pos &&& p.psMask
  match t with
  | .lit => b
  | .rep _ n =>
    if n = 1 then b else { b with repLen := updateRow b.repLen p probs repLenTree ps }
  | .copy d _ =>
    let k := b.copies + 1
    let f := b.farCopies + (if d > 128 then 1 else 0)
    { b with len := updateRow b.len p probs lenTree ps,
             copies := if k = 128 then 0 else k, dist := if k = 128 then probs else b.dist,
             farCopies := if f = 16 then 0 else f, align := if f = 16 then probs else b.align }

private def distCharges (b : PriceBook) : Bits Nat where
  bit := fun cost i v => cost + tariff (if i < alignTree then b.dist[i]! else b.align[i]!) v
  direct := fun cost n _ => cost + 16*n

private def quoteToken (w wd : Bits Nat) (b : PriceBook) (p : Params) (input : Data)
    (pos : Nat) (h : History) (t : Token) : Nat :=
  let ps := pos &&& p.psMask
  let m := h.state*16 + ps
  match t with
  | .lit => emit w 0 p input pos h .lit
  | .rep i n =>
    let head := repIndexBits w (w.bit (w.bit 0 m 1) (repFlag+h.state) 1) h.state ps i n
    head + (if n = 1 then 0 else b.repLen.rows[ps]![n-2]!)
  | .copy d n =>
    let head := w.bit (w.bit 0 m 1) (repFlag+h.state) 0
    head + b.len.rows[ps]![n-2]! + distanceBits wd 0 n d

private structure Way where
  cost : Nat := 0x3fffffff
  hist : History := {}
  path : List Token := []
  deriving Inhabited

private def hop (v : Way) (t : Token) (price : Nat) : Way :=
  ⟨v.cost+price, advance v.hist t, t :: v.path⟩

private def offer (ways : Array Way) (dest : Nat) (v : Way) (t : Token) (price : Nat)
    (winTie : Bool := false) : Array Way := Id.run do
  if dest < ways.size then
    let candidate := v.cost + price
    let incumbent := ways[dest]!.cost
    if candidate < incumbent || (winTie && candidate == incumbent) then
      return ways.set! dest (hop v t price)
    return ways
  let mut a := ways
  for _ in [ways.size:dest] do a := a.push {}
  return a.push (hop v t price)

-- Preserve a path that returns to its previous match after one differing
-- byte. Merely retaining the cheapest state at that literal can lose the
-- recent distance needed for the second half of this path.
private def bridge (ways : Array Way) (w wd : Bits Nat) (book : PriceBook) (p : Params)
    (input : Data) (start idx lim : Nat) (v : Way) : Array Way := Id.run do
  if idx+3 > lim then return ways
  let pos := start+idx
  let n := overlap input (pos+1) v.hist.r0 (min p.nice (lim-idx-1))
  if n < 2 then return ways
  let first := hop v .lit (quoteToken w wd book p input pos v.hist .lit)
  let t := Token.rep 0 n
  return offer ways (idx+1+n) first t (quoteToken w wd book p input (pos+1) first.hist t)

private def normalPlan (p : Params) (input : Data) (prev : Links) (probs : Array Nat)
    (book : PriceBook) (h : History) (start stop : Nat) (initial : Choices) : List Token := Id.run do
  let w := charge probs
  let wd := distCharges book
  if initial.repLength < 2 && (lastHit initial).len < 2 then
    if initial.lens[0]! != 0 then
      let a := quoteToken w wd book p input start h (.rep 0 1)
      if a < quoteToken w wd book p input start h .lit then return [.rep 0 1]
    return [.lit]
  let lim := min 4095 (stop-start)
  let mut ways : Array Way := #[⟨0,h,[]⟩]
  let mut finish := 0
  for idx in [:lim] do
    if idx != 0 && idx+1 >= ways.size then break
    let pos := start+idx
    let v := ways[idx]!
    let ch := if idx = 0 then initial else choices p input prev v.hist pos stop
    if idx != 0 && (lastHit ch).len >= p.nice then
      finish := idx
      break
    let lp := quoteToken w wd book p input pos v.hist .lit
    let literalWon := idx+1 >= ways.size || v.cost+lp < ways[idx+1]!.cost
    ways := offer ways (idx+1) v .lit lp
    if ch.lens[0]! != 0 then
      let t := Token.rep 0 1
      -- On an interior tie prefer the one-byte rep, but do not split an
      -- existing longer rep0 ending at the same byte.
      let longerRep := match ways[idx+1]!.path with
        | .rep 0 n :: _ => n > 1
        | _ => false
      if idx = 0 || !longerRep then
        ways := offer ways (idx+1) v t (quoteToken w wd book p input pos v.hist t) (idx != 0)
    -- A tied literal that did not win still needs its lit+rep0 probe.
    if idx != 0 && !literalWon && ch.lens[0]! = 0 then
      ways := bridge ways w wd book p input start idx lim v
    -- Longer copies are taken at a plan boundary, not priced out of the
    -- length table. Bound interior repeat lookahead by that same table.
    let remain := min p.nice (lim-idx)
    for i in [:4] do
      let top := min remain ch.lens[i]!
      for n in [2:top+1] do
        let t := Token.rep i n
        ways := offer ways (idx+n) v t (quoteToken w wd book p input pos v.hist t)
      if top >= 2 && idx != 0 && idx+top+3 <= lim then
        let t := Token.rep i top
        ways := bridge ways w wd book p input start (idx+top) lim
          (hop v t (quoteToken w wd book p input pos v.hist t))
    let mut lo := max 2 (ch.lens[0]!+1)
    for m in ch.hits do
      let top := min remain m.len
      for n in [lo:top+1] do
        let t := Token.copy m.dist n
        ways := offer ways (idx+n) v t (quoteToken w wd book p input pos v.hist t)
      if lo <= top && idx != 0 && idx+top+3 <= lim then
        let t := Token.copy m.dist top
        ways := bridge ways w wd book p input start (idx+top) lim
          (hop v t (quoteToken w wd book p input pos v.hist t))
      lo := max lo (top+1)
    finish := ways.size-1
  return ways[finish]!.path.reverse

private def plan (p : Params) (input : Data) (prev : Links) (e : Entropy)
    (book : PriceBook) (h : History) (pos stop : Nat) : List Token :=
  -- With just one unplanned byte there is no match search. A short rep
  -- already selected by a multi-byte plan is unaffected.
  if stop - pos < 2 then [.lit] else
  let ch := choices p input prev h pos stop
  match niceToken p ch with
  | some t => [t]
  | none =>
    if p.fast then [fastToken p input prev h pos stop ch]
    else normalPlan p input prev e.probs book h pos stop ch

private structure Cursor where
  pos : Nat
  e : Entropy
  hist : History
  book : PriceBook

private def restart (p : Params) (pos : Nat) : Cursor :=
  let e := fresh p
  ⟨pos, e, {}, bookFrom e.probs⟩

-- Each iteration commits at least one input byte. The second stop condition
-- in chunk mode leaves space for one whole symbol and the final range flush.
private def segment (p : Params) (input : Data) (prev : Links)
    (start : Cursor) (stop : Nat) (chunk : Bool) : Cursor := Id.run do
  let mut pos := start.pos
  let mut e := start.e
  let mut h := start.hist
  let mut book := start.book
  let mut queue : List Token := []
  for _ in [pos:stop] do
    if pos >= stop then break
    if chunk && e.rc.out.size + e.rc.pending + 4 >= 65504 then break
    if queue.isEmpty then queue := plan p input prev e book h pos stop
    let (t, rest) := match queue with | [] => (.lit, []) | x :: xs => (x, xs)
    queue := rest
    e := emit encoder e p input pos h t
    if !p.fast then book := account book p e.probs pos t
    h := advance h t
    pos := pos+t.size
  return ⟨pos,e,h,book⟩

private def encode1 (p : Params) (input : Data) : Data :=
  let s := segment p input (indexInput p input) (restart p 0) input.size false
  let endCode := emit encoder s.e p input s.pos s.hist (.copy 4294967296 2)
  finishRange endCode.rc

/-- Raw LZMA1 with the reserved distance 2^32 as the end marker. -/
def lzma1WithFilters (c : Config) (fs : List Filter) (input : Data) : Data :=
  encode1 (parameters c fs) input

/-- Encode with the chain carried by the configuration. -/
def lzma1 (c : Config) (input : Data) : Data := lzma1WithFilters c c.filters input

private def be16 (out : Data) (n : Nat) : Data :=
  (out.push (UInt8.ofNat (n >>> 8))).push (UInt8.ofNat n)

private def appendRaw (out input : Data) (lo hi : Nat) : Data := Id.run do
  let mut a := out
  let mut pos := lo
  for _ in [:(hi-lo+65535)/65536] do
    let n := min 65536 (hi-pos)
    a := be16 (a.push (if pos = 0 then 1 else 2)) (n-1)
    for i in [pos:pos+n] do a := a.push input[i]!
    pos := pos+n
  return a

private def encode2 (p : Params) (input : Data) : Data := Id.run do
  if input.isEmpty then return #[0]
  let prev := indexInput p input
  let mut s := restart p 0
  let mut haveProps := false
  let mut needState := true
  let mut out : Data := #[]
  for _ in [:input.size] do
    let start := s.pos
    if start >= input.size then break
    s := segment p input prev s (min input.size (start+2097152)) true
    let n := s.pos-start
    let packed := finishRange s.e.rc
    if packed.size > 65536 || n <= packed.size then
      out := appendRaw out input start s.pos
      s := restart p s.pos
      needState := true
    else
      let flag := if start = 0 then 0xe0 else if !haveProps then 0xc0
                  else if needState then 0xa0 else 0x80
      out := be16 (out.push (UInt8.ofNat (flag + ((n-1) >>> 16)))) (n-1)
      out := be16 out (packed.size-1)
      if !haveProps then out := out.push p.prop
      out := out ++ packed
      haveProps := true
      needState := false
      s := { s with e := { s.e with rc := {} } }
  return out.push 0

/-- A complete raw LZMA2 stream including its zero control byte. Raw chunks
invalidate the coding state but preserve the block's dictionary history. -/
def lzma2WithFilters (c : Config) (fs : List Filter) (input : Data) : Data :=
  encode2 (parameters c fs) input

/-- Encode with the chain carried by the configuration. -/
def lzma2 (c : Config) (input : Data) : Data := lzma2WithFilters c c.filters input

private theorem sameParameters {c c' : Config} {fs gs : List Filter}
    (h : parameters c fs = parameters c' gs) (d : Data) :
    lzma1WithFilters c fs d = lzma1WithFilters c' gs d ∧
    lzma2WithFilters c fs d = lzma2WithFilters c' gs d :=
  ⟨congrArg (fun p => encode1 p d) h, congrArg (fun p => encode2 p d) h⟩

/-- A zero dictionary and the explicit preset dictionary encode identically,
for *any* input and either raw codec, not just for short blocks. -/
theorem defaultDictionary (c : Config) (fs : List Filter) (d : Data) :
    lzma1WithFilters { c with dictSize := 0 } fs d =
      lzma1WithFilters { c with dictSize := presetDict c.preset } fs d ∧
    lzma2WithFilters { c with dictSize := 0 } fs d =
      lzma2WithFilters { c with dictSize := presetDict c.preset } fs d :=
  sameParameters (by simp [parameters, dictionary]) d

/-- At the raw-codec layer earlier filters do not supply parser settings.
Upstream transformations are the caller's responsibility. -/
theorem terminalOptions (c : Config) {fs gs : List Filter}
    (h : fs.getLast?.map Filter.options = gs.getLast?.map Filter.options) (d : Data) :
    lzma1WithFilters c fs d = lzma1WithFilters c gs d ∧
    lzma2WithFilters c fs d = lzma2WithFilters c gs d :=
  sameParameters (by simp only [parameters, h]) d

end Xz.Encode
