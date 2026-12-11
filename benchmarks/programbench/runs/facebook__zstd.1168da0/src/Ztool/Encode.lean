import Ztool.Types
import Ztool.EncBits
import Ztool.Display
import Ztool.Params
import Ztool.SeqEncode
import Ztool.HuffEnc

namespace Ztool.Encode

open Ztool.Types Ztool.EncBits

structure Recent where
  a : Nat := 1
  b : Nat := 4
  c : Nat := 8
  deriving Repr, Inhabited

def repeatDist (r : Recent) (ll code : Nat) : Nat :=
  match code + (if ll == 0 then 1 else 0) with
  | 1 => r.a
  | 2 => r.b
  | 3 => r.c
  | 4 => r.a-1
  | _ => 0

def updateRecent (r : Recent) (ll value dist : Nat) : Recent :=
  if value > 3 then ⟨dist,r.a,r.b⟩
  else match value + (if ll == 0 then 1 else 0) with
    | 1 => r
    | 2 => ⟨r.b,r.a,r.c⟩
    | 3 => ⟨r.c,r.a,r.b⟩
    | _ => ⟨dist,r.a,r.b⟩

structure Dictionary where
  bytes : Data := #[]
  id : Nat := 0
  recent : Recent := {}
  deriving Inhabited

-- Read just the lengths of the entropy descriptions in a formatted
-- dictionary: our outgoing streams establish their own predefined tables.
def lowBits (d : Data) (p bits : Nat) : Nat :=
  (getLE d (p/8) ((p%8+bits+7)/8) >>> (p%8)) % (1 <<< bits)

def afterNCount (d : Data) (start maxLog symbols : Nat) : Option Nat := Id.run do
  let logN := lowBits d (8*start) 4 + 5
  if start >= d.size || logN > maxLog then return none
  let mut bit := start*8 + 4
  let mut rem := 1 <<< logN
  let mut index := 0
  for _ in [:symbols] do
    let width := (rem+1).log2+1
    let short := (1 <<< width) - (rem+2)
    let low := lowBits d bit (width-1)
    let mut v := low
    bit := bit+width-1
    if low >= short then
      if lowBits d bit 1 != 0 then v := low + (1 <<< (width-1)) - short
      bit := bit+1
    index := index+1
    if v == 1 then
      for _ in [:symbols] do
        let skips := lowBits d bit 2
        bit := bit+2
        index := index+skips
        if skips < 3 || index > symbols then break
    else
      let freq := if v == 0 then 1 else v-1
      if freq > rem then return none
      rem := rem - freq
    if bit > 8*d.size || index > symbols then return none
    if rem == 0 then return some ((bit+7)/8)
  return none

def formattedDict (d : Data) : Option Dictionary := do
  let h := (← d[8]?).toNat
  let hBytes := if h < 128 then h else (h-126)/2
  let oEnd ← afterNCount d (9+hBytes) 8 32
  let mEnd ← afterNCount d oEnd 9 53
  let lEnd ← afterNCount d mEnd 9 36
  if lEnd+12 >= d.size then none else
    let r : Recent := ⟨getLE d lEnd 4, getLE d (lEnd+4) 4, getLE d (lEnd+8) 4⟩
    let content := d.extract (lEnd+12) d.size
    if r.a == 0 || r.b == 0 || r.c == 0 || max (max r.a r.b) r.c > content.size then none
    else some ⟨content, getLE d 4 4, r⟩

def dictionary (d : Data) (raw : Bool) : Dictionary :=
  if d.size < 8 then {}
  else if !raw && getLE d 0 4 == 0xec30a437 then (formattedDict d).getD {}
  else { bytes := d }

def ceilLog (n : Nat) := if n <= 1 then 0 else (n-1).log2+1

def baseWindowLog (level : Int) : Nat :=
  if level <= 1 then 19 else if level == 2 then 20
  else if level < 9 then 21 else if level <= 16 then 22
  else if level < 20 then 23 else min 27 (level.toNat+5)

def windowLog (o : Options) (size dictSize : Nat) (known : Bool) : Nat :=
  let requested := o.longLog.getD (if o.adaptRange.isSome then 23 else baseWindowLog o.level)
  let requested := if o.patch then max requested (ceilLog dictSize) else requested
  let upper := max 10 (min 31 requested)
  if known then max 10 (min upper (ceilLog (size+dictSize))) else upper

def frameHeader (o : Options) (n wLog id : Nat) (known : Bool) : Data := Id.run do
  let hasSize := known && o.contentSize
  let single := hasSize && n <= (1 <<< wLog)
  let fcs := if !hasSize || n < 256 then 0
             else if n < 65792 then 1 else if n < 0x100000000 then 2 else 3
  let idFlag := if id == 0 then 0 else if id < 256 then 1 else if id < 65536 then 2 else 3
  let flags := (fcs <<< 6) + (if single then 32 else 0) + (if o.check then 4 else 0) + idFlag
  let mut h : Data := #[0x28,0xb5,0x2f,0xfd,UInt8.ofNat flags]
  if !single then h := h.push (UInt8.ofNat ((wLog-10) <<< 3))
  if idFlag != 0 then h := h ++ leBytes id (1 <<< (idFlag-1))
  if hasSize then
    let v := if fcs == 1 then n-256 else n
    h := h ++ leBytes v (1 <<< fcs)
  return h

-- Positions are absolute in (searchable dictionary suffix ++ source).
-- Restrict dictionary references separately from regular window references.
structure Search where
  data : Data
  prefixSize : Nat
  window : Nat
  level : Int
  strategy : Nat
  target : Nat
  minimum : Nat
  rowLook : Bool
  hashLog : Nat
  depth : Nat

def Search.visible (s : Search) (p q : Nat) : Bool :=
  q < p && p-q <= 0x1ffffffc &&
    (if q < s.prefixSize then p - s.prefixSize <= s.window else p-q < s.window)

def Search.key (s : Search) (p : Nat) : Nat :=
  let word := (getLE s.data p 4).toUInt32
  (((word ^^^ (word >>> 15)) * 2654435761) >>> (32-s.hashLog).toUInt32).toNat

abbrev Index := Array (List Nat)

def rememberAt (tbl : Index) (key depth pos : Nat) : Index :=
  let older := if depth <= 1 then [] else (tbl[key]?.getD []).take (depth-1)
  tbl.set! key (pos :: older)

def remember (s : Search) (tbl : Index) (pos : Nat) : Index :=
  if pos+4 <= s.data.size then rememberAt tbl (s.key pos) s.depth pos else tbl

def common (data : Data) (p q stop : Nat) : Nat := Id.run do
  for n in [:stop-p] do
    if data[p+n]?.getD 0 != data[q+n]?.getD 0 then return n
  return stop-p

structure Hit where
  pos : Nat := 0
  len : Nat := 0
  dist : Nat := 0
  rep : Bool := false
  deriving Repr, Inhabited

def selectHit (s : Search) (r : Recent) (p ll stop : Nat) (bucket : List Nat) : Hit := Id.run do
  let mut h : Hit := {}
  if s.prefixSize == 0 && s.level < 0 && p <= s.level.natAbs then return h
  let repCount := if s.strategy >= 7 then 3 else 1
  for j in [:repCount] do
    let d := repeatDist r ll (j+1)
    if d > 0 && d <= p && s.visible p (p-d) && (p>d || s.prefixSize>0) then
      let n := common s.data p (p-d) stop
      if n >= 4 && n > h.len then h := ⟨p,n,d,true⟩
      if p+h.len == stop then return h
  for q in bucket do
    if s.visible p q && !(q == 0 && s.prefixSize == 0 && p == r.a && ll != 0 && !(s.strategy == 4 || s.strategy == 5)) then
      let n := common s.data p q stop
      if n >= s.minimum && n > h.len then h := ⟨p,n,p-q,false⟩
      if p+h.len == stop then break
  return h

-- Extend left only across still-pending literals. Repeat codes with zero
-- literal count have different meanings, so we re-select the code afterwards.
def extendLeft (s : Search) (h : Hit) (anchor stop : Nat) : Hit := Id.run do
  if h.len == 0 || (h.rep && s.strategy < 7) then return h
  if s.strategy >= 7 && h.pos+h.len == stop && h.len < max 1 s.target then return h
  let mut p := h.pos
  for _ in [:min (p-anchor) (p-h.dist)] do
    if s.data[p-1]?.getD 0 != s.data[p-1-h.dist]?.getD 0 then break
    if !s.visible (p-1) (p-1-h.dist) then break
    p := p-1
  return {h with pos := p, len := h.len + (h.pos-p)}

def preferRepeat (s : Search) (h : Hit) (r : Recent) (p anchor start stop : Nat) : Hit := Id.run do
  -- A later block can continue the last distance with a single literal.
  if s.strategy < 4 && p == start && p == anchor && start > s.prefixSize && !h.rep &&
      r.a > 0 && r.a <= p+1 && s.visible (p+1) (p+1-r.a) && p+8 < stop then
    let n := common s.data (p+1) (p+1-r.a) stop
    if n+1+p == stop then return ⟨p+1,n,r.a,true⟩
  if h.len == 0 || h.rep || (s.level >= 0 && s.strategy < 7) || h.pos+h.len == stop then return h
  -- Spend a few literals to use the current repeat distance if it removes
  -- a short split match. Cap the search independently of the block size.
  for j in [1:9] do
    let atPos := h.pos+j
    if atPos < p || atPos+8 > stop || r.a == 0 || atPos < r.a then continue
    if s.visible atPos (atPos-r.a) then
      let n := common s.data atPos (atPos-r.a) stop
      if n > h.len+j then return ⟨atPos,n,r.a,true⟩
  return h

def offsetValue (r : Recent) (ll : Nat) (h : Hit) : Nat := Id.run do
  if h.rep then
    for j in [1:4] do
      if repeatDist r ll j == h.dist then return j
  return h.dist+3

def appendRange (dst src : Data) (lo hi : Nat) : Data := Id.run do
  let mut acc := dst
  for i in [lo:hi] do acc := acc.push (src[i]?.getD 0)
  return acc

structure Parsed where
  literals : Data
  seqs : Array Seq
  recent : Recent
  tbl : Index

def parseBlock (s : Search) (start stop : Nat) (tbl₀ : Index) (r₀ : Recent) : Parsed := Id.run do
  let mut tbl := tbl₀
  let mut r := r₀
  let mut qs := #[]
  let mut lits := #[]
  let mut p := start
  let mut anchor := start
  let tail := if s.rowLook then 17 else if s.strategy == 1 then (if s.level < 0 then 9 + min 3 s.level.natAbs else 11) else 8
  for _ in [:stop-start] do
    if p+tail > stop then break
    let key := s.key p
    let bucket := tbl[key]?.getD []
    if p != 0 || (s.strategy >= 4 && s.strategy < 7) then
      tbl := rememberAt tbl key s.depth p
    let raw := selectHit s r p (p-anchor) stop bucket
    let h := preferRepeat s (extendLeft s raw anchor stop) r p anchor start stop
    if h.len == 0 then
      p := p+1
    else
      lits := appendRange lits s.data anchor h.pos
      let ll := h.pos-anchor
      let value := offsetValue r ll h
      qs := qs.push ⟨ll,h.len,value⟩
      r := updateRecent r ll value h.dist
      let next := h.pos+h.len
      if s.depth > 1 then
        -- Long matches need not populate the index at every interior byte.
        let cut := min next (p+257)
        for q in [p+1:cut] do tbl := remember s tbl q
        for q in [max cut (next-64):next] do tbl := remember s tbl q
      else if p+3 < next then
        tbl := remember s (remember s tbl (p+1)) (next-2)
      anchor := next
      p := next
  for q in [p:stop] do tbl := remember s tbl q
  return ⟨appendRange lits s.data anchor stop,qs,r,tbl⟩

def uniform (data : Data) (lo hi : Nat) : Bool := Id.run do
  if lo >= hi then return false
  let b := data[lo]?.getD 0
  for i in [lo+1:hi] do
    if data[i]?.getD 0 != b then return false
  return true

def literalSection (lits : Data) (rle : Bool) : Data :=
  let n := lits.size
  let tag := if rle then 1 else 0
  let h := if n < 32 then leBytes ((n <<< 3)+tag) 1
           else if n < 4096 then leBytes ((n <<< 4)+4+tag) 2
           else leBytes ((n <<< 4)+12+tag) 3
  if rle then h.push (lits[0]?.getD 0) else h ++ lits

def blockHeader (kind size : Nat) (last : Bool) : Data :=
  leBytes ((size <<< 3) + (kind <<< 1) + (if last then 1 else 0)) 3

structure Packed where
  bytes : Data
  history : Index
  recent : Recent
  seqCount : Nat

-- Keep the parse history and repeat-offset state alongside a block. Raw
-- fallbacks still enter history but do not advance the repeat offsets.
def pack (s : Search) (o : Options) (tbl : Index) (r : Recent) (start stop : Nat)
    (later last : Bool) : Packed := Id.run do
  let data := s.data
  let n := stop-start
  if later && n > 1 && uniform data start stop then
    let mut hist := tbl
    for p in [max start (stop-8):stop] do hist := remember s hist p
    return ⟨(blockHeader 1 n last).push (data[start]?.getD 0),hist,r,0⟩
  let parsed := parseBlock s start stop tbl r
  let lits := parsed.literals
  let rle := lits.size >= (if o.level >= 16 then 8 else 64) && uniform lits 0 lits.size
  let hc := if rle || o.args.contains "--no-compress-literals" || (o.level<0 && !o.args.contains "--compress-literals") || lits.size<64 then none else Ztool.HuffEnc.sectionBytes lits
  if parsed.seqs.isEmpty && !rle && hc.isNone then
    return ⟨(blockHeader 0 n last) ++ lits,parsed.tbl,r,0⟩
  let payload := (hc.getD (literalSection lits rle)) ++ Ztool.SeqEncode.sectionData parsed.seqs
  if payload.size + 2 + n/64 >= n then
    return ⟨appendRange (blockHeader 0 n last) data start stop,parsed.tbl,r,0⟩
  return ⟨blockHeader 2 payload.size last ++ payload,parsed.tbl,parsed.recent,parsed.seqs.size⟩

-- 'known' concerns the input length, not whether to *include* that length.
-- Even with --no-content-size a file can use a smaller window than a pipe.
def encode (o : Options) (src dict : Data) (known : Bool) : Data := Id.run do
  let d := dictionary dict o.patch
  let hint := Ztool.Params.bytesParam ((Ztool.Display.optArg o.args "--size-hint").getD "")
  let wLog := if !known && hint>0 then windowLog o hint d.bytes.size true else windowLog o src.size d.bytes.size known
  let single := known && o.contentSize && src.size <= (1 <<< wLog)
  let win := if single then src.size else 1 <<< wLog
  let hist := if d.bytes.size <= 0x1ffffffc then d.bytes else
                d.bytes.extract (d.bytes.size-0x1ffffffc) d.bytes.size
  let base := hist.size
  let data := if hist.isEmpty then src else hist ++ src
  let pars := Ztool.Params.params o.level (if known then src.size+dict.size else hint)
  let strategy := Ztool.Params.overrideValue o.args ["strategy","strat"] (pars[6]?.getD 2)
  let rowLook := strategy >= 3 && strategy <= 5 && !known && !o.args.contains "--no-row-match-finder"
  let s : Search := {
    data := data
    prefixSize := base
    window := win
    level := o.level
    strategy := strategy
    target := Ztool.Params.overrideValue o.args ["tlen","targetLength"] (pars[5]?.getD 0)
    minimum := max 4 (Ztool.Params.overrideValue o.args ["minMatch","mml"] (pars[4]?.getD 4))
    rowLook := rowLook
    hashLog := max 8 (min 17 (ceilLog (min data.size (base+win))))
    depth := if o.level >= 16 then 8 else if o.level >= 7 then 4 else 1
  }
  let id := if o.args.contains "--no-dictID" then 0 else d.id
  let mut out := frameHeader o src.size wLog id known
  let mut tbl : Index := Array.replicate (1 <<< s.hashLog) []
  for p in [:base] do tbl := remember s tbl p
  let mut r := d.recent
  let limit := max 1 (min win 131072)
  let blocks := max 1 ((src.size+limit-1)/limit)
  let aim := Ztool.Params.bytesParam ((Ztool.Display.optArg o.args "--target-compressed-block-size").getD "")
  for k in [:blocks] do
    let start := base+k*limit
    let stop := min (start+limit) data.size
    let last := k+1 == blocks
    if aim == 0 then
      let part := pack s o tbl r start stop (k>0) last
      out := out ++ part.bytes
      tbl := part.history
      r := part.recent
    else
      let pilot := pack s o tbl r start stop (k>0) last
      let target := max 1024 aim
      let pieces := min pilot.seqCount ((pilot.bytes.size+target/2)/target)
      if pieces <= 1 then
        out := out ++ pilot.bytes
        tbl := pilot.history
        r := pilot.recent
      else
        -- The requested size is a compressed-size target, not a bound on
        -- regenerated bytes. Use the measured full-block ratio to split it.
        for j in [:pieces] do
          let lo := start+(stop-start)*j/pieces
          let hi := start+(stop-start)*(j+1)/pieces
          let part := pack s o tbl r lo hi (k+j>0) (last && j+1==pieces)
          out := out ++ part.bytes
          tbl := part.history
          r := part.recent
  if o.check then out := out ++ leBytes (xxh64 src).toNat 4
  return out

end Ztool.Encode
