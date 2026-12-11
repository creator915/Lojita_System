import Lz.Types
namespace Lz.Block
open Lz.Types

-- Positions in a block use the coordinate space [dictionary | source].
-- Only source bytes enter a literal run; the seam is transparent to a
-- forward match (in particular a match may overlap its own output).
private def tail64 (a : Buf) : Buf :=
  if a.size > 65536 then a.extract (a.size-65536) a.size else a

private def withPrefix (dict src : Buf) : Buf :=
  if dict.isEmpty then src else tail64 dict ++ src

private def putLen (out : Buf) (len : Nat) : Buf := Id.run do
  if len < 15 then return out
  let n := len - 15
  let mut o := out
  for _ in [:n / 255] do o := o.push 255
  return o.push (n % 255).toUInt8

private def putLits (s out : Buf) (lo hi : Nat) : Buf := Id.run do
  let mut o := out
  for i in [lo:hi] do o := o.push s[i]!
  return o

private def seqOut (s out : Buf) (anchor start off len : Nat) : Buf := Id.run do
  let lits := start - anchor
  let code := len - 4
  let o := out.push ((min 15 lits * 16 + min 15 code).toUInt8)
  let o := putLits s (putLen o lits) anchor start
  let o := (o.push off.toUInt8).push ((off >>> 8).toUInt8)
  return putLen o code

private def finish (s out : Buf) (anchor : Nat) : Buf :=
  let lits := s.size - anchor
  putLits s (putLen (out.push ((min 15 lits * 16).toUInt8)) lits) anchor s.size

-- The two fast tables have the same byte budget: 8192 16-bit indices
-- for small independent blocks, or 4096 wider indices hashed on 5 bytes.
@[inline] private def fastHash (small : Bool) (s : Buf) (i : Nat) : Nat :=
  if small then (((u32 s i * p1) >>> 19).toNat)
  else
    let x := (u32 s i).toUInt64 ||| (s[i+4]!.toUInt64 <<< 32)
    (((x <<< 24) * 889523592379) >>> 52).toNat

-- Zero denotes no index; occupied entries are position+1. A fresh small
-- or wide table with no prefix has the implicit first-position candidate.
private def seedFast (s : Buf) (base : Nat) (small : Bool) (dense : Bool := false) : Array Nat := Id.run do
  let mut tab := Array.replicate (if small then 8192 else 4096) (if base == 0 then 1 else 0)
  if base >= 8 then
    for k in [:(base - 8) / 3 + 1] do
      let p := 3*k
      tab := tab.set! (fastHash small s p) (p+1)
    -- A framed preloaded CDict can afford a slower second pass, preserving
    -- sampled candidates and filling otherwise empty buckets.
    if dense then
      for p in [:base-7] do
        let h := fastHash small s p
        if tab[h]! == 0 then tab := tab.set! h (p+1)
  return tab

-- Return the first unmatched position, never comparing a final literal.
private def forward (s : Buf) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | fuel+1, i, j =>
    if s[i]! == s[j]! then forward s fuel (i+1) (j+1) else i

private def backStart (s : Buf) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | fuel+1, i, j =>
    if s[i-1]! == s[j-1]! then backStart s fuel (i-1) (j-1) else i

private def fastLoop (s : Buf) (small ext emit : Bool) (base acc : Nat) :
    Nat → Array Nat → Buf → Nat → Nat → Nat → Nat → Buf × Array Nat
  | 0, tab, out, anchor, _, _, _ => ((if emit then finish s out anchor else out), tab)
  | fuel+1, tab, out, anchor, i, step, scans =>
    if i + step > s.size - 11 then ((if emit then finish s out anchor else out), tab)
    else
      let h := fastHash small s i
      let entry := tab[h]!
      let j := entry - 1
      let tab := tab.set! h (i+1)
      if entry != 0 && j < i && i-j <= 65535 && u32 s j == u32 s i then
        let floor := if ext && j >= base then base else 0
        let start := backStart s (min (i-anchor) (j-floor)) i j
        let stop := forward s (s.size - 5 - (i+4)) (i+4) (j+4)
        let out := if emit then seqOut s out anchor start (i-j) (stop-start) else out
        if stop > s.size - 12 then ((if emit then finish s out stop else out), tab)
        else
          let k := stop - 2
          let tab := tab.set! (fastHash small s k) (k+1)
          fastLoop s small ext emit base acc fuel tab out stop stop 1 (acc*64)
      else if i == anchor then
        fastLoop s small ext emit base acc fuel tab out anchor (i+1) 1 (acc*64)
      else
        fastLoop s small ext emit base acc fuel tab out anchor (i+step) (scans >>> 6) (scans+1)

private def fastAcc (level : Int) : Nat :=
  if level < 0 then min 65537 (1 + level.natAbs) else 1

private def fastRun (s : Buf) (base acc : Nat) (small ext emit : Bool) (tab : Array Nat) :
    Buf × Array Nat :=
  if s.size-base < 13 then ((if emit then finish s #[] base else #[]),tab)
  else
    let tab := tab.set! (fastHash small s base) (base+1)
    fastLoop s small ext emit base acc (s.size-base+1) tab #[] base (base+1) 1 (acc*64)

private def slideFast (tab : Array Nat) (cut : Nat) :=
  if cut == 0 then tab else tab.map (fun entry => entry-cut)

private def compressFast (cfg : Config) (dict src : Buf) : Buf :=
  if src.size < 13 then finish src #[] 0
  else
    let s := withPrefix dict src
    let base := s.size - src.size
    let small := base == 0 && cfg.independent && src.size < 65547
    let acc := fastAcc cfg.level
    -- A complete preceding linked block can supply its actual probe
    -- schedule. A supplied external dictionary instead uses sampled indices.
    let replay := base != 0 && !cfg.independent && cfg.dict.isNone && dict.size == cfg.blockSize
    let tab := if replay then
      slideFast (fastRun dict 0 acc false false false (seedFast dict 0 false)).2 (dict.size-base)
      else seedFast s base small cfg.dict.isSome
    (fastRun s base acc small (cfg.independent || cfg.dict.isSome) true tab).1

-- HC keeps predecessors, not just one candidate per hash. Absolute positions
-- in a ring make wraparound and the 65535-byte distance check independent.
private structure Chain where
  heads : Array Nat
  prev : Array Nat
  next : Nat

private def insertUntil (s : Buf) (c : Chain) (hi : Nat) : Chain := Id.run do
  if hi <= c.next then return c
  let mut heads := c.heads
  let mut prev := c.prev
  for i in [c.next:hi] do
    let h := ((u32 s i * p1) >>> 17).toNat
    let j := heads[h]!
    heads := heads.set! h i
    prev := prev.set! (i &&& 65535) j
  return ⟨heads, prev, hi⟩

private def newChain (s : Buf) (base : Nat) (ext : Bool) : Chain :=
  let c := insertUntil s
    ⟨Array.replicate 32768 s.size, Array.replicate (min s.size 65536) s.size, 0⟩
    (if ext then base-3 else base)
  {c with next := base}

private structure Hit where
  start : Nat := 0
  off : Nat := 0
  len : Nat := 0
  deriving Inhabited

private def Hit.stop (m : Hit) := m.start + m.len

-- Removing the same prefix at both ends of a match leaves its distance alone.
private def Hit.trim (m : Hit) (d : Nat) : Hit :=
  {m with start := m.start + d, len := m.len - d}

private def chase (s : Buf) (links : Array Nat) (base ip low want : Nat) (ext favor : Bool) :
    Nat → Nat → Hit → Hit
  | 0, _, best => best
  | budget+1, j, best => Id.run do
    if j >= ip || ip-j > 65535 then return best
    let limit := s.size - 5
    let need := max want best.len
    if need >= limit-low then return best
    let floor := if j >= base && ext then base else 0
    let back := min (ip-low) (j-floor)
    let testAt := ip-back+need
    let mut found := best
    let runOfOne := ip - j == 2 && (u32 s ip) == (s[ip]!.toUInt32 * 0x01010101)
    let bound := if ext && j < base then min limit (ip+(base-j)) else limit
    if (!favor || ip-j >= 8 || runOfOne) && testAt < bound &&
        (testAt < ip+4 || s[testAt]! == s[j+(testAt-ip)]!) &&
        u32 s ip == u32 s j then
      let start := backStart s back ip j
      let stop := forward s (bound-(ip+4)) (ip+4) (j+4)
      if stop-start > need then
        found := ⟨start, ip-j, stop-start⟩
    let prev := links[j &&& 65535]!
    if prev >= j then return found
    return chase s links base ip low want ext favor budget prev found

private def seek (s : Buf) (c : Chain) (base ip low want attempts : Nat)
    (ext favor : Bool) : Chain × Hit :=
  let c := insertUntil s c (ip+1)
  let h := chase s c.prev base ip low want ext favor attempts c.prev[ip &&& 65535]! {}
  (c,h)

private def putHit (s out : Buf) (anchor : Nat) (m : Hit) : Buf :=
  seqOut s out anchor m.start m.off m.len

private inductive HPhase
  | scan (i : Nat)
  | second (a saved : Hit)
  | third (a b : Hit)

-- For short spacings, prefer a match without a length extension, but
-- reserve at least four bytes in the later (longer) match.
private def spaceSecond (a b : Hit) : Hit :=
  let gap := b.start - a.start
  if gap < 18 then b.trim ((min (min a.len 18) (gap+b.len-4))-gap) else b

private def lazyLoop (s : Buf) (base attempts : Nat) (ext : Bool) :
    Nat → Chain → Buf → Nat → HPhase → Buf
  | 0, _, out, anchor, _ => finish s out anchor
  | f+1, c, out, anchor, .scan i =>
    if i > s.size-12 then finish s out anchor
    else
      let (c,m) := seek s c base i i 3 attempts ext false
      if m.len == 0 then lazyLoop s base attempts ext f c out anchor (.scan (i+1))
      else lazyLoop s base attempts ext f c out anchor (.second m m)
  | f+1, c, out, anchor, .second a saved =>
    let (c,b) := if a.stop <= s.size-12 then
      seek s c base (a.stop-2) a.start a.len attempts ext false
      else (c, ({} : Hit))
    if b.len == 0 then
      lazyLoop s base attempts ext f c (putHit s out anchor a) a.stop (.scan a.stop)
    else
      let a := if saved.start < a.start && b.start < a.start+saved.len then saved else a
      if b.start-a.start < 3 then lazyLoop s base attempts ext f c out anchor (.second b saved)
      else lazyLoop s base attempts ext f c out anchor (.third a b)
  | f+1, c, out, anchor, .third a b =>
    let b := spaceSecond a b
    let (c,d) := if b.stop <= s.size-12 then
      seek s c base (b.stop-3) b.start b.len attempts ext false
      else (c, ({} : Hit))
    if d.len == 0 then
      let a := {a with len := min a.len (b.start-a.start)}
      let (out,anchor) := if a.len >= 4 then (putHit s out anchor a, a.stop) else (out,anchor)
      lazyLoop s base attempts ext f c (putHit s out anchor b) b.stop (.scan b.stop)
    else if d.start < a.stop+3 then
      if d.start >= a.stop then
        let b := b.trim (a.stop-b.start)
        let saved := if b.len < 4 then d else b
        lazyLoop s base attempts ext f c (putHit s out anchor a) a.stop (.second d saved)
      else lazyLoop s base attempts ext f c out anchor (.third a d)
    else
      let a := {a with len := min a.len (b.start-a.start)}
      let (out,anchor) := if a.len >= 4 then (putHit s out anchor a, a.stop) else (out,anchor)
      lazyLoop s base attempts ext f c out anchor (.third b d)

private def compressChain (cfg : Config) (dict src : Buf) : Buf :=
  if src.size < 13 then finish src #[] 0
  else
    let s := withPrefix dict src
    let base := s.size - src.size
    let attempts := 2^(min cfg.level.toNat 9 - 1)
    let ext := cfg.independent || cfg.dict.isSome
    lazyLoop s base attempts ext (src.size*8+8) (newChain s base ext) #[] base (.scan base)

-- The middle level is a direct search too, but keeps a second table for
-- eight-byte repeats. A recent short hit need not hide a longer one.
private structure Mid where
  four : Array Nat
  long : Array Nat

-- An external dictionary has its own candidate history. A newly inserted
-- source position must not overwrite the only record of a dictionary hit.
private structure MidDict where
  newest : Array Nat
  older : Array Nat

@[inline] private def mid4 (s : Buf) (i : Nat) :=
  ((u32 s i * p1) >>> 17).toNat

@[inline] private def midLong (s : Buf) (i : Nat) :=
  let w := (u32 s i).toUInt64 ||| ((u32 s (i+4)).toUInt64 <<< 32)
  -- The eighth byte is shifted out of the key. In particular a run of
  -- seven identical bytes may displace an older eight-byte match.
  (((w <<< 8) * 58295818150454627) >>> 49).toNat

private def midSeed (s : Buf) (base : Nat) (ext : Bool) : Mid × MidDict := Id.run do
  let mut h4 := Array.replicate 32768 0
  let mut hl := Array.replicate 32768 0
  if ext && base >= 4 then
    let mut newest := Array.replicate 32768 0
    let mut older := Array.replicate 32768 0
    for i in [:base-3] do
      let h := mid4 s i
      older := older.set! h newest[h]!
      newest := newest.set! h (i+1)
    return (⟨h4,hl⟩, ⟨newest,older⟩)
  if !ext then
    for i in [:base] do
      h4 := h4.set! (mid4 s i) (i+1)
      hl := hl.set! (midLong s i) (i+1)
  return (⟨h4,hl⟩, ⟨#[],#[]⟩)

private def midHit (s : Buf) (base i entry : Nat) (wide ext : Bool) : Hit := Id.run do
  let j := entry-1
  if entry == 0 || j >= i || i-j > 65535 then return {}
  let room := s.size-5-i
  let n := if ext && j < base then min room (base-j) else room
  if n < 4 || u32 s j != u32 s i then return {}
  if wide && u32 s (j+3) != u32 s (i+3) then return {}
  let stop := forward s (n-4) (i+4) (j+4)
  return ⟨i,i-j,stop-i⟩

private def midDictHit (s : Buf) (d : MidDict) (base i h : Nat) : Hit :=
  if d.newest.isEmpty then {}
  else
    let a := midHit s base i d.newest[h]! false true
    let b := midHit s base i d.older[h]! false true
    if b.len > a.len then b else a

private def midLoop (s : Buf) (base : Nat) (ext : Bool) (d : MidDict) :
    Nat → Mid → Buf → Nat → Nat → Buf
  | 0, _, out, a, _ => finish s out a
  | f+1, t, out, a, i => Id.run do
    if i > s.size-12 then return finish s out a
    let h := midLong s i
    let mut m := midHit s base i t.long[h]! true ext
    let mut hl := t.long.set! h (i+1)
    let mut h4 := t.four
    -- A long hit does not refresh the short bucket. Look one byte ahead
    -- on a short hit before choosing a sequence.
    if m.len == 0 then
      let k := mid4 s i
      m := midHit s base i h4[k]! false ext
      h4 := h4.set! k (i+1)
      if m.len == 0 then
        m := midDictHit s d base i k
      else if i+1 <= s.size-12 then
        let nextH := midLong s (i+1)
        let next := midHit s base (i+1) hl[nextH]! true ext
        if next.len > m.len then
          m := next
          hl := hl.set! nextH (i+2)
    if m.len == 0 then
      return midLoop s base ext d f ⟨h4,hl⟩ out a (i+1+((i-a) >>> 9))
    let j := m.start-m.off
    let low := if ext && j >= base then base else 0
    let start := backStart s (min (m.start-a) (j-low)) m.start j
    let stop := m.stop
    let out := seqOut s out a start m.off (stop-start)
    if stop > s.size-12 then return finish s out stop
    -- Keep bounded samples of the matched region. The latest long bucket
    -- for a uniform run is two bytes behind the next source position.
    hl := hl.set! (midLong s (m.start+1)) (m.start+2)
    if stop >= start+5 then hl := hl.set! (midLong s (stop-5)) (stop-4)
    hl := hl.set! (midLong s (stop-3)) (stop-2)
    hl := hl.set! (midLong s (stop-2)) (stop-1)
    h4 := h4.set! (mid4 s (stop-1)) stop
    return midLoop s base ext d f ⟨h4,hl⟩ out stop stop

private def compressMid (cfg : Config) (dict src : Buf) : Buf :=
  if src.size < 13 then finish src #[] 0
  else
    let s := withPrefix dict src
    let base := s.size-src.size
    let ext := cfg.independent || cfg.dict.isSome
    let (t,d) := midSeed s base ext
    midLoop s base ext d (src.size+1) t #[] base base

-- Bounded optimal parsing for the highest levels. Each price describes a
-- parse *ending* at a position. mel = 1 is one pending literal step;
-- otherwise mel and off describe the last match. Only three literal
-- endpoints beyond the furthest match are needed to bridge a lookahead.
private structure Price where
  bytes : Nat := 0
  mel : Nat := 1
  off : Nat := 0
  lits : Nat := 0
  deriving Inhabited

private def extra (n : Nat) : Nat := if n < 15 then 0 else 1 + (n-15)/255
private def litPrice (n : Nat) := n + extra n

private def trailPrices (p : Array Price) (last : Nat) : Array Price := Id.run do
  let cost := p[last]!.bytes
  let mut p := p
  for i in [1:4] do p := p.set! (last+i) ⟨cost+i, 1, 0, i⟩
  return p

private def pricesFrom (p : Array Price) (lits : Nat) (m : Hit) : Array Price := Id.run do
  let mut p := p
  for n in [:4] do p := p.set! n ⟨litPrice (lits+n), 1, 0, lits+n⟩
  let cost := litPrice lits + 3
  for n in [4:m.len+1] do p := p.set! n ⟨cost+extra (n-4), n, m.off, lits⟩
  return trailPrices p m.len

private def relaxPrices (p : Array Price) (cur last : Nat) (m : Hit) (favor : Bool) :
    Array Price × Nat := Id.run do
  let fromCell := p[cur]!
  let pending := if fromCell.mel == 1 then fromCell.lits else 0
  let before := fromCell.bytes - litPrice pending
  let cost := if fromCell.mel == 1 then
    (if cur > pending then p[cur-pending]!.bytes else 0) + litPrice pending + 3
    else fromCell.bytes+3
  let mut p := p
  for n in [1:4] do
    let lit := pending+n
    let price := before + litPrice lit
    if price < p[cur+n]!.bytes then p := p.set! (cur+n) ⟨price, 1, 0, lit⟩
  let mut furthest := last
  for n in [4:m.len+1] do
    let price := cost + extra (n-4)
    let k := cur+n
    if k > last+3 || price + (if favor then 1 else 0) <= p[k]!.bytes then
      p := p.set! k ⟨price, n, m.off, pending⟩
      if n == m.len then furthest := max furthest k
  return (trailPrices p furthest, furthest)

private def traceHits (p : Array Price) (ip : Nat) : Nat → Nat → List Hit → List Hit
  | 0, _, hits => hits
  | f+1, k, hits =>
    if k == 0 then hits
    else
      let cell := p[k]!
      if cell.mel <= 1 then traceHits p ip f (k-1) hits
      else
        let start := k - cell.mel
        traceHits p ip f start (⟨ip+start, cell.off, cell.mel⟩ :: hits)

private def optSeek (s : Buf) (c : Chain) (base i need attempts : Nat) (ext favor : Bool) :
    Chain × Hit :=
  let (c,m) := seek s c base i i need attempts ext favor
  -- One length byte buys very little in this interval; for fast decoding
  -- the 18-byte sequence can instead use the short-copy path.
  if favor && m.len > 18 && m.len <= 36 then (c, {m with len := 18}) else (c,m)

private def optPlan (s : Buf) (base ip attempts enough : Nat) (ext favor full : Bool) :
    Nat → Chain → Array Price → Nat → Nat → Chain × Array Price × List Hit
  | 0, c, p, _, last => (c,p,traceHits p ip (last+1) last [])
  | f+1, c, p, cur, last =>
    if cur >= last || ip+cur > s.size-12 then (c,p,traceHits p ip (last+1) last [])
    else
      let cost := p[cur]!.bytes
      if p[cur+1]!.bytes <= cost && (!full || p[cur+4]!.bytes < cost+3) then
        optPlan s base ip attempts enough ext favor full f c p (cur+1) last
      else
        let want := if full then 3 else max 3 (last-cur)
        let (c,m) := optSeek s c base (ip+cur) want attempts ext favor
        if m.len == 0 then optPlan s base ip attempts enough ext favor full f c p (cur+1) last
        else if m.len > enough || cur+m.len >= 4096 then
          (c,p,traceHits p ip (cur+1) cur [m])
        else
          let (p,last) := relaxPrices p cur last m favor
          optPlan s base ip attempts enough ext favor full f c p (cur+1) last

private def putHits (s : Buf) : List Hit → Buf → Nat → Buf × Nat
  | [], out, a => (out,a)
  | m :: tail, out, a => putHits s tail (putHit s out a m) m.stop

private def optLoop (s : Buf) (base attempts enough : Nat) (ext favor full : Bool) :
    Nat → Chain → Array Price → Buf → Nat → Nat → Buf
  | 0, _, _, out, a, _ => finish s out a
  | f+1, c, p, out, a, i =>
    if i > s.size-12 then finish s out a
    else
      let (c,m) := optSeek s c base i 3 attempts ext favor
      if m.len == 0 then optLoop s base attempts enough ext favor full f c p out a (i+1)
      else if m.len > enough then
        optLoop s base attempts enough ext favor full f c p (putHit s out a m) m.stop m.stop
      else
        let p := pricesFrom p (i-a) m
        let (c,p,hits) := optPlan s base i attempts enough ext favor full 4096 c p 1 m.len
        let (out,stop) := putHits s hits out a
        optLoop s base attempts enough ext favor full f c p out stop stop

private def compressOptimal (cfg : Config) (dict src : Buf) : Buf :=
  if src.size < 13 then finish src #[] 0
  else
    let s := withPrefix dict src
    let base := s.size - src.size
    let lev := cfg.level
    let (attempts,enough) := if lev == 10 then (96,64) else if lev == 11 then (512,128) else (16384,4095)
    let p := Array.replicate (min (src.size-5) 4095 + 4) ({} : Price)
    let ext := cfg.independent || cfg.dict.isSome
    optLoop s base attempts enough ext cfg.favorDec (lev>=12)
      (src.size+1) (newChain s base ext) p #[] base base

def compress (cfg : Config) (dict src : Buf) : Buf :=
  if cfg.level >= 10 then compressOptimal cfg dict src
  else if cfg.level >= 3 then compressChain cfg dict src
  else if cfg.level == 2 then compressMid cfg dict src
  else compressFast cfg dict src

-- Optional streaming entry: retaining hash slots matters across linked
-- blocks. The same bytes reached by different previous parses can leave
-- different slots, so a byte prefix alone need not identify the next parse.
structure LinkedState where
  history : Buf := #[]
  slots : Array Nat := #[]
  started : Bool := false
  deriving Inhabited

def startLinked (dict : Buf := #[]) : LinkedState := {history := tail64 dict}

def compressLinked (cfg : Config) (st : LinkedState) (src : Buf) (contiguous : Bool := true) :
    Buf × LinkedState :=
  let s := withPrefix st.history src
  let base := s.size - src.size
  let ext := !contiguous || !st.started
  if cfg.level < 2 then
    let tab := if st.slots.size == 4096 then st.slots else seedFast s base false cfg.dict.isSome
    let (out,tab) := fastRun s base (fastAcc cfg.level) false ext true tab
    (out, ⟨tail64 s, slideFast tab (s.size-65536), true⟩)
  else
    let out := compress {cfg with independent := ext, dict := none} st.history src
    (out, ⟨tail64 s, #[], true⟩)

end Lz.Block
