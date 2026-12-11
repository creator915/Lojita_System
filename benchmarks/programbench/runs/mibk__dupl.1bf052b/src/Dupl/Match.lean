import Dupl.Types
import Dupl.Order
import Std.Data.HashMap.Basic
namespace Dupl.Match

open Dupl.Types

-- Ranks are shifted by one so zero denotes the end of the suffix stream.
private structure Flat where
  tag : Nat
  file : Nat
  lo : Nat
  hi : Nat
  span : Nat
  deriving Inhabited

mutual
  private def flatten (f : Nat) (n : Node) (entries : Array Flat) : Array Flat :=
    match n with
    | ⟨k,lo,hi,ks⟩ =>
      let i := entries.size
      let tag := (Dupl.Order.kindCode k).toNat + 1
      let a := flattenList f ks (entries.push ⟨tag,f,lo,hi,1⟩)
      let span := a.size - i
      a.modify i (fun x => {x with span})
  private def flattenList (f : Nat) : List Node → Array Flat → Array Flat
    | [], a => a
    | k::ks, a => flattenList f ks (flatten f k a)
end

private def linearize (files : Array (Source × Node)) : Array Flat := Id.run do
  let mut a := #[]
  for i in [:files.size] do a := flatten i files[i]!.2 a
  return a

private abbrev V := Array Nat
private def get0 (xs : V) (i : Nat) : Nat := xs[i]?.getD 0

-- Stable counting sort, used for both halves of a doubling key.
private def counting (xs : V) (bound : Nat) (key : Nat → Nat) : V := Id.run do
  let mut counts := Array.replicate (bound+1) 0
  for i in xs do counts := counts.modify (key i) (· + 1)
  let mut total := 0
  for k in [0:counts.size] do
    let c := counts[k]!
    counts := counts.set! k total
    total := total + c
  let mut out := Array.replicate xs.size 0
  for i in xs do
    let k := key i
    let j := counts[k]!
    out := out.set! j i
    counts := counts.set! k (j+1)
  return out

private structure SuffixIndex where
  sa : V
  ranks : Array V
  lcp : V

private def buildSuffix (xs : V) (needLCP : Bool := true) : SuffixIndex := Id.run do
  let n := xs.size
  let mut r := xs
  let mut bound := xs.foldl max 0
  let mut a := counting (Array.range n) bound (get0 xs)
  let mut levels := #[xs]
  let mut width := 1
  for _ in [0:n.log2+1] do
    if width >= n then break
    a := counting (counting a bound (fun j => get0 r (j+width))) bound (get0 r)
    let mut ranks := Array.replicate n 0
    let mut last := (0,0)
    let mut count := 0
    for i in a do
      let key := (r[i]!, get0 r (i+width))
      if count == 0 || key != last then count := count + 1
      ranks := ranks.set! i count
      last := key
    levels := levels.push ranks
    r := ranks
    bound := count
    width := width * 2
    if count == n then break
  if !needLCP then return ⟨a,levels,#[]⟩
  let mut inv := Array.replicate n 0
  for k in [0:n] do inv := inv.set! a[k]! k
  -- Kasai LCP with the immediately preceding suffix.
  let mut h := 0
  let mut lcp := Array.replicate n 0
  for i in [0:n] do
    let k := inv[i]!
    if k == 0 then h := 0
    else
      let j := a[k-1]!
      for t in [h:n-max i j] do
        if xs[i+t]! != xs[j+t]! then break
        h := h + 1
      lcp := lcp.set! k h
      h := h - 1
  return ⟨a,levels,lcp⟩

-- A pair of overlapping doubling ranks is an exact (collision free) name for
-- a substring of a given length.
private abbrev Key := Nat × Nat × Nat
private def windowKey (s : SuffixIndex) (i n : Nat) : Key :=
  if n == 0 then (0,0,0) else
    let k := min n.log2 (s.ranks.size-1)
    let rs := s.ranks[k]!
    (n, rs[i]!, rs[i+n-(1 <<< k)]!)

private def before (xs : V) (i : Nat) : Nat := if i == 0 then 0 else xs[i-1]!

-- Compact tree of LCP intervals. Children are ordered by the earliest suffix
-- inserted in each branch, independently of the lexicographic alphabet used for sa.
private structure Seg where
  depth : Nat
  low : Nat
  reprPos : Nat
  pmin : Nat
  pmax : Nat
  count : Nat
  kids : List Nat
  deriving Inhabited

private def leaf (xs : V) (p : Nat) : Seg :=
  let b := before xs p
  ⟨xs.size-p, p, p, b,b,1,[]⟩

private def branch (segs : Array Seg) (d : Nat) (ids : List Nat) : Seg := Id.run do
  let kids := ids.mergeSort (fun i j => segs[i]!.low <= segs[j]!.low)
  let first := segs[kids.head!]!
  let mut rep := first.reprPos
  let mut pmin := first.pmin
  let mut pmax := first.pmax
  let mut cnt := 0
  for id in kids do
    let s := segs[id]!
    if s.pmin < pmin then
      pmin := s.pmin
      rep := s.reprPos
    pmax := max pmax s.pmax
    cnt := cnt + s.count
  return ⟨d,first.low,rep,pmin,pmax,cnt,kids⟩

private def intervals (xs : V) (s : SuffixIndex) : Array Seg := Id.run do
  if xs.isEmpty then return #[]
  let mut segs := #[leaf xs s.sa[0]!]
  let mut last := 0
  let mut path : List (Nat × List Nat) := [(0,[])]
  for j in [1:xs.size+1] do
    let dep := get0 s.lcp j
    for _ in [0:xs.size] do
      let (d,acc)::rest := path | break
      if d <= dep then break
      let seg := branch segs d (last::acc)
      last := segs.size
      segs := segs.push seg
      path := rest
    if let (d,acc)::rest := path then
      path := if dep == d then (dep,last::acc)::rest else (dep,[last])::path
    if j < xs.size then
      last := segs.size
      segs := segs.push (leaf xs s.sa[j]!)
  return segs.push (branch segs 0 (path.head!.2))

private structure Query where
  seg : Seg
  start : Nat
  deriving Inhabited

private def leafOrder (tree : Array Seg) (t : Nat) : V × Array Query := Id.run do
  if tree.isEmpty then return (#[],#[])
  let mut out := #[]
  let mut qs := #[]
  let mut todo : List (Nat × Option Nat) := [(tree.size-1,none)]
  for _ in [0:2*tree.size+1] do
    let (i,old)::rest := todo | break
    todo := rest
    let s := tree[i]!
    if let some k := old then qs := qs.push ⟨s,k⟩
    else if s.kids.isEmpty then out := out.push s.low
    else
      if s.depth >= t && s.pmin != s.pmax then todo := (i,some out.size) :: todo
      todo := (s.kids.map (fun j => (j,none))) ++ todo
  return (out,qs)

-- Consecutive complete preorder subtrees can be skipped with binary lifting.
-- first/last are one-based locations of the last contiguous qualifying run;
-- 0 denotes no qualifying tree. A gap only replaces that run once a later
-- qualifying tree is seen (so tiny trailing siblings do not erase the match).
private structure Run where
  stop : Nat := 0
  first : Nat := 0
  last : Nat := 0
  deriving Inhabited

private def joinRun (xs : Array Flat) (a b : Run) : Run :=
  if b.last == 0 then {a with stop := b.stop} else
  if a.last != 0 && a.last + xs[a.last-1]!.span == b.first then {b with first := a.first}
  else b

private def buildHops (xs : Array Flat) (t maxLen : Nat) : Array (Array Run) := Id.run do
  let mut row := Array.emptyWithCapacity xs.size
  for i in [0:xs.size] do
    let n := xs[i]!.span
    let root := if n >= t then i+1 else 0
    row := row.push (⟨i+n,root,root⟩ : Run)
  let mut levels := #[row]
  for _ in [0:maxLen.log2] do
    let mut next := Array.emptyWithCapacity xs.size
    for a in row do
      let v := if a.stop < xs.size then joinRun xs a row[a.stop]! else a
      next := next.push v
    levels := levels.push next
    row := next
  return levels

private def lastRun (xs : Array Flat) (hops : Array (Array Run)) (a limit : Nat) : Run := Id.run do
  let mut cur := a
  let mut run : Run := ⟨a,0,0⟩
  for _ in [a:limit] do
    if cur >= limit then break
    let levels := min hops.size ((limit-cur).log2 + 1)
    for d in [0:levels] do
      if cur == limit then break
      let h := hops[levels-1-d]![cur]!
      if h.stop <= limit then
        run := joinRun xs run h
        cur := h.stop
    -- The next tree protrudes from the common token window. Descend past
    -- its root so that complete children can still participate.
    if cur < limit then cur := cur + 1
  return run

private def uniformSpans (xs : Array Flat) (bound : Nat) : V := Id.run do
  let mut u := Array.replicate (bound+1) (xs.size+1)
  for x in xs do
    let k := u[x.tag]!
    if k == xs.size+1 then u := u.set! x.tag x.span
    else if k != x.span && k != 0 then u := u.set! x.tag 0
  return u

private def isRootBoundary (hops : Array (Array Run)) (i n : Nat) : Bool := Id.run do
  let target := i+n
  let mut p := i
  for k in [0:hops.size] do
    if p >= target then break
    let q := hops[hops.size-1-k]![p]!.stop
    if q <= target then p := q
  return p == target

-- Cycles must match in shape as well as kind. Each candidate period covers a
-- whole number of syntax units. If trimming skipped a prefix, the comparison
-- of the divided windows also looks that far beyond their final roots.
private def hasPeriod (s : SuffixIndex) (shape : Option SuffixIndex)
    (hops : Array (Array Run)) (p n extra d : Nat) : Bool := Id.run do
  if d == 0 || d >= n || n % d != 0 then return false
  let m := n+extra-d
  if windowKey s p m != windowKey s (p+d) m then return false
  if let some sh := shape then
    if windowKey sh p m != windowKey sh (p+d) m then return false
  return isRootBoundary hops p d

private def periodic (s : SuffixIndex) (shape : Option SuffixIndex) (hops : Array (Array Run))
    (p n extra firstSpan : Nat) : Bool := Id.run do
  if hasPeriod s shape hops p n extra firstSpan then return true
  for k in [2:n+1] do
    if k*k > n then break
    if n % k == 0 &&
        (hasPeriod s shape hops p n extra k || hasPeriod s shape hops p n extra (n/k)) then return true
  return false

private structure Bucket where
  origin : Nat
  fragsRev : List Frag
  deriving Inhabited

private structure Collector where
  bins : Std.HashMap Key Bucket := {}
  seen : Std.HashMap (Key × Nat × Nat × Nat) Unit := {}

private def addQuery (xs : Array Flat) (tags : V) (si : SuffixIndex) (hops : Array (Array Run))
    (shape : Option SuffixIndex) (order uniform : V) (q : Query) (c : Collector) : Collector := Id.run do
  let a := q.seg.reprPos
  let n := q.seg.depth
  let mut r := lastRun xs hops a (a+n)
  if r.last == 0 then return c
  -- A matching token prefix can have a longer final tree at some occurrences.
  let z := r.last-1
  if uniform[xs[z]!.tag]! == 0 then
    for j in [q.start:q.start+q.seg.count] do
      if xs[order[j]!+(z-a)]!.span != xs[z]!.span then
        if r.first == r.last then return c
        r := lastRun xs hops (r.first-1) z
        break
  if r.last == 0 then return c
  let left := r.first-1
  let right := r.last-1
  let size := right + xs[right]!.span - left
  let extra := left-a
  if left != right && left+size+extra <= a+n && periodic si shape hops left size extra xs[left]!.span then
    return c
  let key := windowKey si left (size-1)
  let mut positions : List Nat := []
  for j in [q.start:q.start+q.seg.count] do
    let p := order[j]!
    if xs[p+(left-a)]!.file != xs[p+(right-a)]!.file then return c
    positions := p :: positions
  positions := positions.reverse.mergeSort (fun i j => before tags i <= before tags j)
  let bin := c.bins[key]?.getD ⟨left,[]⟩
  let mut rev := bin.fragsRev
  let mut seen := c.seen
  for p in positions do
    let x := xs[p+(left-a)]!
    let y := xs[p+(right-a)]!
    let loc := (key,x.file,x.lo,y.hi)
    if !seen.contains loc then
      seen := seen.insert loc ()
      rev := ⟨x.file,x.lo,y.hi⟩ :: rev
  return ⟨c.bins.insert key {bin with fragsRev := rev}, seen⟩

-- Location order and source-line projection are handled by the renderer.
private def finish (_files : Array (Source × Node)) (tags : V) (c : Collector) : Groups := Id.run do
  let mut results : List (List UInt8 × List Frag) := []
  for (key,bin) in c.bins.toList do
    if bin.fragsRev.length < 2 then continue
    let bs := (tags.extract bin.origin (bin.origin+key.1)).toList.map
      (fun tag => (tag-1).toUInt8)
    results := (Dupl.Order.sha1 bs, bin.fragsRev.reverse) :: results
  return (results.mergeSort (fun x y => Dupl.Order.keyLE x.1 y.1)).map Prod.snd

def groups (files : Array (Source × Node)) (threshold : Int) : Groups := Id.run do
  let xs := linearize files
  let t := max 1 threshold.toNat
  if xs.size <= t then return []
  let tags := xs.map Flat.tag
  let si := buildSuffix tags
  let (order,qs) := leafOrder (intervals tags si) t
  if qs.isEmpty then return []
  let hops := buildHops xs t (qs.foldl (fun m q => max m q.seg.depth) 0)
  let uniform := uniformSpans xs (tags.foldl max 0)
  let shape := if uniform.any (· == 0) then some (buildSuffix (xs.map Flat.span) false) else none
  let mut c := {}
  for q in qs do
    c := addQuery xs tags si hops shape order uniform q c
  return finish files tags c

end Dupl.Match
