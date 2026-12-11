import Br.DictData
import Br.Words
import Br.EncodeCommand
import Br.HqMatch
import Br.HqCost
namespace Br.Optimal

open Br.EncodeCommand Br.HqMatch Br.HqCost

@[noinline] private def transformIds (q : Nat) : Array Nat :=
  Br.Words.commonTransforms ++ (if q ≥ 11 then #[12,49,27,23,42] else #[12,49,27])

/-- Explicit reusable index for a multi-file caller. No closed value of type
    Words.Index is constructed when the module is initialized (e.g. CLI help). -/
def indexFor (quality : Nat) : Br.Words.Index :=
  Br.Words.buildIndex Br.DictData.bytes (transformIds quality)

private def inf : Nat := 1 <<< 50
private def bias : Nat := 1 <<< 40

private structure Node where
  cost : Nat := inf
  prev : Nat := 0
  cmd : Command := {insertLen := 0}
  cache : Cache := {}
  deriving Inhabited

-- The path up to an origin ends with a copy (or is the initial empty path).
-- Cost through any subsequent insert is cost + prefix[j] - prefix[i].
private structure Origin where
  idx : Nat
  endPos : Nat
  cost : Nat
  litCost : Nat
  rank : Nat
  h : Cache
  deriving Inhabited

private def offer (os : Array Origin) (o : Origin) (width : Nat) : Array Origin := Id.run do
  if os.size ≥ width && os.back!.rank > o.rank then return os
  let mut a := #[]
  let mut placed := false
  for x in os do
    if !placed && o.rank ≥ x.rank then
      a := a.push o
      placed := true
    if a.size ≥ width then return a
    a := a.push x
    if a.size ≥ width then return a
  if !placed then a := a.push o
  return a

private def eqCache (a b : Cache) : Bool :=
  a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d

private structure From where
  idx : Nat
  ins : Nat
  sym : Nat
  price : Nat
  h : Cache
  deriving Inhabited

-- Merge exactly equivalent prices at this copy start (not merely equal ranks).
private def addFrom (fs : Array From) (o : Origin) (p lp : Nat) : Array From := Id.run do
  let ins := p-o.endPos
  let sym := insSym ins
  let price := o.cost + (lp-o.litCost) + 16*insWidths[sym]!
  let f : From := ⟨o.idx, ins, sym, price, o.h⟩
  for i in [:fs.size] do
    let x := fs[i]!
    if x.sym == sym && eqCache x.h o.h then
      if price < x.price then return fs.set! i f else return fs
  return fs.push f

private def addCacheHit (dict src : Array UInt8) (win p d lim : Nat) (hs : Array Hit) : Array Hit :=
  if lim < 2 || lengthAt dict src win p d 2 != 2 then hs
  else if hs.any (fun m => m.dist == d && m.wire == 0) then hs
  else hs.push ⟨lengthAt dict src win p d (min 128 lim),d,0⟩

private def cacheHits (dict src : Array UInt8) (win p lim : Nat) (h : Cache)
    (hs : Array Hit) : Array Hit :=
  let hs := addCacheHit dict src win p h.a lim hs
  let hs := addCacheHit dict src win p h.b lim hs
  let hs := addCacheHit dict src win p h.c lim hs
  addCacheHit dict src win p h.d lim hs

private def edge (nodes : Array Node) (r : Rates) (j : Nat) (f : From)
    (m : Hit) (dc dp len : Nat) : Array Node := Id.run do
  let cs := copySym (if m.wire == 0 then len else m.wire)
  let symbol := commandSymbol f.sym cs (dc == 0)
  let cost := f.price + r.cmd[symbol]! + copyWidths[cs]!*16 + (if symbol < 128 then 0 else dp)
  let dest := j+len
  if cost ≥ nodes[dest]!.cost then return nodes
  let next := if m.wire != 0 || dc == 0 then f.h else f.h.push m.dist
  let cmd : Command := ⟨f.ins, len, m.dist, if m.wire == 0 then none else some m.wire⟩
  return nodes.set! dest ⟨cost,f.idx,cmd,next⟩

-- Ordinary references may also stop short to expose a better next match.
-- Transformed references however have exactly ONE legal endpoint.
private def relax (nodes : Array Node) (r : Rates) (j step quality : Nat) (f : From)
    (m : Hit) : Array Node := Id.run do
  let dc := if m.wire != 0 then m.dist+15 else f.h.lookup m.dist
  let dp := distanceCost r dc
  if m.wire != 0 then return edge nodes r j f m dc dp m.len
  let lo := max step (if dc < 16 then 2 else 3)
  if lo > m.len then return nodes
  let mut a := nodes
  let short := min m.len (if quality ≥ 11 then 28 else 16)
  for len in [lo:short+1] do a := edge a r j f m dc dp len
  let tail := max lo (max (short+1) (m.len - (if quality ≥ 11 then 7 else 3)))
  if short+1 < tail then
    for k in copyBases do
      if lo ≤ k && short < k && k < tail then a := edge a r j f m dc dp k
      if lo < k && short+1 < k && k ≤ tail then a := edge a r j f m dc dp (k-1)
  for len in [tail:m.len+1] do a := edge a r j f m dc dp len
  return a

private structure Plan where
  cmds : Array Command
  pending : Nat
  cache : Cache
  deriving Inhabited

private def withTail (p : Plan) : Array Command :=
  if p.pending == 0 then p.cmds else p.cmds.push {insertLen := p.pending}

/-- Shortest-path relaxation on a pruned DAG of byte offsets. One winning node
    (including its cache) per endpoint; several candidate insert origins per
    copy start. Never slice a transformed word. -/
private def path (quality win base stop carry : Nat) (initialCache : Cache)
    (dict src : Array UInt8) (g : Block) (r : Rates) : Plan := Id.run do
  let n := stop-base
  let prefixArr := prefixCosts r src base stop
  let width := if quality ≥ 11 then 4 else 2
  let mut nodes := (Array.replicate (n+1) ({} : Node)).set! 0 {cost := 0, cache := initialCache}
  let mut os : Array Origin := #[]
  let mut latest : Origin := ⟨0,base-carry,0,0,bias,initialCache⟩
  let mut j := 0
  for _ in [:n] do
    if j ≥ n then break
    let p := base+j
    let lp := prefixArr[j]!
    let nd := nodes[j]!
    if nd.cost != inf then
      latest := ⟨j, if j == 0 then base-carry else p, nd.cost, lp, bias+lp-nd.cost, nd.cache⟩
      os := offer os latest width
    let ev := g.atPos[j]!
    let best := os[0]!
    let mut hs := cacheHits dict src win p (n-j) best.h ev.hits
    if latest.h.a != best.h.a then hs := addCacheHit dict src win p latest.h.a (n-j) hs
    if quality ≥ 11 && !ev.hits.isEmpty then
      hs := addCacheHit dict src win p (best.h.a-1) (n-j) hs
      hs := addCacheHit dict src win p (best.h.a+1) (n-j) hs
    if n-j ≥ 4 && !hs.isEmpty then
      let mut fs := #[]
      for o in os do fs := addFrom fs o p lp
      if !(os.any (fun o => o.idx == latest.idx)) then fs := addFrom fs latest p lp
      for f in fs do
        for m in hs do nodes := relax nodes r j ev.step quality f m
    j := j + ev.step
  -- Among reachable endpoints, close the parse at the last copy. Any
  -- remaining bytes are an insert carry, not a separate candidate copy.
  -- The node at that endpoint already has the cheapest chain reaching it.
  let mut bestEnd := 0
  for i in [:n+1] do
    if nodes[i]!.cost != inf then bestEnd := i
  let mut rev := #[]
  let mut i := bestEnd
  for _ in [:n] do
    if i == 0 then break
    let nd := nodes[i]!
    rev := rev.push nd.cmd
    i := nd.prev
  return ⟨rev.reverse,n-bestEnd + (if bestEnd == 0 then carry else 0),nodes[bestEnd]!.cache⟩

private def choose (quality win base stop carry : Nat) (h : Cache) (dict src : Array UInt8)
    (g : Block) (r : Rates) : Plan :=
  let first := path quality win base stop carry h dict src g r
  if first.cmds.isEmpty then first else
    let profile := sample src (base-carry) base stop h (withTail first)
    let second := path quality win base stop carry h dict src g (trained r profile)
    let alt := sample src (base-carry) base stop h (withTail second)
    if score alt ≤ score profile then second else first

-- Avoid fragmenting a long periodic run solely because its DP table was tiled.
-- Merging is not valid in general for raw-prefix or transformed references.
private def appendPlan (out : Array Command) (cs : Array Command) (pos win : Nat) : Array Command := Id.run do
  let mut a := out
  for i in [:cs.size] do
    let c := cs[i]!
    if i == 0 && c.insertLen == 0 && c.wordLen.isNone && !a.isEmpty then
      let last := a.back!
      if last.wordLen.isNone && last.distance == c.distance &&
          c.distance ≤ min win (pos-last.copyLen) && last.copyLen+c.copyLen ≤ 0xffffff then
        a := a.set! (a.size-1) {last with copyLen := last.copyLen+c.copyLen}
        continue
    a := a.push c
  return a

-- Distinguish nearly uniform symbol counts from genuinely diverse input:
-- cyclic binary counters, for instance, repeat the same few triples.
private def variedTriples (src : Array UInt8) (lo hi : Nat) : Bool := Id.run do
  let lim := min (hi-2) (lo+1024)
  let mut seen := Array.replicate 4096 false
  let mut n := 0
  for p in [lo:lim] do
    let key := (src[p]!.toNat*997 + src[p+1]!.toNat*173 + src[p+2]!.toNat) % 4096
    unless seen[key]! do
      seen := seen.set! key true
      n := n+1
  return n*10 > (lim-lo)*7

private def parseImpl (provided : Option Br.Words.Index) (quality lgwin : Nat)
    (dictionary src : Array UInt8) : Array Command := Id.run do
  if src.isEmpty then return #[]
  if src.size == 1 then return #[{insertLen := 1}]
  let win := window lgwin
  let raw := rawChain dictionary
  let mut hist := historyChain src win
  let mut ix := provided
  let mut out : Array Command := #[]
  let mut h : Cache := {}
  let mut carry := 0
  let tile := 65536
  for base in [0:src.size:tile] do
    let stop := min src.size (base+tile)
    let counts := countBytes src base stop
    let noise := noiseLike counts (stop-base) && variedTriples src base stop
    if !noise && stop-base ≥ 4 && ix.isNone then ix := some (indexFor quality)
    let (graph, next) := collect quality win base stop dictionary src (if noise then none else ix) raw hist noise
    hist := next
    if noise && graph.longest < 9 && graph.mass*32 < stop-base then
      -- On nearly uniform input a sparse handful of short hits won't amortize
      -- the trees. Keep a literal carry, but NOT a mid-stream insert-only cmd.
      carry := carry + (stop-base)
    else
      let plan := choose quality win base stop carry h dictionary src graph (initial counts (stop-base))
      out := appendPlan out plan.cmds (base-carry) win
      h := plan.cache
      carry := plan.pending
  if carry != 0 then out := out.push {insertLen := carry}
  return out

-- Independent decoder-side replay: check the exact previously produced
-- interval (allowing LZ overlap), raw prefix interval, or transformed bytes.
-- No materialized decoded copy of the stream, DP table, or match index needed.
private def sameSlice (a : Array UInt8) (i : Nat) (b : Array UInt8) (j n : Nat) : Bool := Id.run do
  if i+n > a.size || j+n > b.size then return false
  for k in [:n] do
    if a[i+k]! != b[j+k]! then return false
  return true

private def copyAgrees (raw src : Array UInt8) (win p : Nat) (c : Command) : Bool :=
  let d := c.distance
  let back := min p win
  if d == 0 || d > distanceLimit then false else
    match c.wordLen with
    | some l =>
      if d ≤ back+raw.size then false else
        match Br.Words.lookup l (d-back-raw.size-1) with
        | none => false
        | some w => w.size == c.copyLen && sameSlice w 0 src p c.copyLen
    | none =>
      c.copyLen ≥ 2 && (if d ≤ back then sameSlice src (p-d) src p c.copyLen
        else d ≤ raw.size+back && sameSlice raw (raw.size+back-d) src p c.copyLen)

private def scan (raw src : Array UInt8) (cs : Array Command) (win : Nat) : Nat → Nat → Nat → Bool
  | 0, _, pos => pos == src.size
  | k+1, i, pos =>
    match cs[i]? with
    | none => false
    | some c =>
      let p := pos+c.insertLen
      if c.copyLen == 0 then
        k == 0 && c.insertLen != 0 && c.distance == 0 && c.wordLen.isNone && p == src.size
      else if p+c.copyLen ≤ src.size && copyAgrees raw src win p c then
        scan raw src cs win k (i+1) (p+c.copyLen)
      else false

/-- Coverage of exactly src, at most one insert-only tail, and byte-for-byte
    agreement of every copy with its actual history, raw, or RFC static span. -/
def validSpans (lgwin : Nat) (dictionary src : Array UInt8) (cs : Array Command) : Bool :=
  scan dictionary src cs (window lgwin) cs.size 0 0

private def literalPlan (n : Nat) : Array Command :=
  if n == 0 then #[] else #[{insertLen := n}]

private theorem literalSpans (lgwin : Nat) (raw src : Array UInt8) :
    validSpans lgwin raw src (literalPlan src.size) = true := by
  by_cases h : src.size = 0
  · simp [literalPlan, h, validSpans, scan]
  · simp [literalPlan, h, validSpans, scan]

private def checked (lgwin : Nat) (raw src : Array UInt8) (cs : Array Command) : Array Command :=
  if validSpans lgwin raw src cs then cs else literalPlan src.size

private theorem checked_spans (lgwin : Nat) (raw src : Array UInt8) (cs : Array Command) :
    validSpans lgwin raw src (checked lgwin raw src cs) = true := by
  unfold checked
  split
  · assumption
  · exact literalSpans lgwin raw src

/-- Run using a reusable RFC 7932 index (e.g. build indexFor once for a batch). -/
def parseWithIndex (ix : Br.Words.Index) (quality lgwin : Nat)
    (dictionary src : Array UInt8) : Array Command :=
  checked lgwin dictionary src (parseImpl (some ix) quality lgwin dictionary src)

/-- HQ Brotli command parse. lgwin is the encoded window logarithm, dictionary
    the optional RFC 9841 raw LZ77 dictionary. Positions are from stream start. -/
def parse (quality lgwin : Nat) (dictionary src : Array UInt8) : Array Br.EncodeCommand.Command :=
  checked lgwin dictionary src (parseImpl none quality lgwin dictionary src)

/-- Kernel-checked guarantee independent of the beam, costs and match-finder heuristics. -/
theorem parse_spans (quality lgwin : Nat) (dictionary src : Array UInt8) :
    validSpans lgwin dictionary src (parse quality lgwin dictionary src) = true :=
  checked_spans lgwin dictionary src _

theorem parseWithIndex_spans (ix : Br.Words.Index) (quality lgwin : Nat) (dictionary src : Array UInt8) :
    validSpans lgwin dictionary src (parseWithIndex ix quality lgwin dictionary src) = true :=
  checked_spans lgwin dictionary src _

end Br.Optimal


