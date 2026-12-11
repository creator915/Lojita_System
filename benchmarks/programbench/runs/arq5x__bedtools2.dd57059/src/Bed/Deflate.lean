import Std
import Bed.Inflate
import Bed.Bgz
namespace Bed.Deflate

open Bed.Inflate
open Bed.Bgz (Writer)

/- Huffman construction for the three DEFLATE alphabets. The heap starts in
   symbol order. A tied merge prefers the lower subtree height; during a
   sift a tied parent stays put and a tie between children goes right. -/
private def precedes (freq height : Array Nat) (a b : Nat) : Bool :=
  freq[a]! < freq[b]! || (freq[a]! == freq[b]! && height[a]! <= height[b]!)

private def sift (freq height heap : Array Nat) (size slot key : Nat) : Array Nat := Id.run do
  let mut h := heap
  let mut p := slot
  for _ in [:size] do
    let l := p*2+1
    if l >= size then break
    let c := if l+1 < size && precedes freq height h[l+1]! h[l]! then l+1 else l
    if precedes freq height key h[c]! then break
    h := h.set! p h[c]!
    p := c
  return h.set! p key

/-- Lengths in symbol order with trailing zeros removed. Called with DEFLATE
    alphabet sizes 286, 30 and 19 and respective limits 15, 15 and 7. -/
def codeLengths (freq : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let mut wt := freq
  let mut heap := #[]
  for i in [:freq.size] do
    if freq[i]! != 0 then heap := heap.push i
  -- Even a degenerate alphabet gets a complete two-leaf tree.
  if heap.isEmpty then
    heap := heap.push 0
    wt := wt.set! 0 1
  if heap.size == 1 then
    let s := heap[0]!
    let pad := if s < 2 then s+1 else 0
    heap := heap.push pad
    wt := wt.set! pad 1
  let used := heap.foldl max 0 + 1
  let mut height := Array.replicate wt.size 0
  let mut parent := Array.replicate (2*wt.size) 0
  let mut active := heap.size
  for j in [:active/2] do
    let p := active/2-1-j
    heap := sift wt height heap active p heap[p]!
  let mut removed := #[]
  for _ in [:active-1] do
    let a := heap[0]!
    active := active-1
    heap := sift wt height heap active 0 heap[active]!
    let b := heap[0]!
    let node := wt.size
    wt := wt.push (wt[a]! + wt[b]!)
    height := height.push (max height[a]! height[b]! + 1)
    parent := (parent.set! a node).set! b node
    removed := (removed.push a).push b
    heap := sift wt height heap active 0 node
  let mut depth := Array.replicate wt.size 0
  let mut lens := Array.replicate used 0
  let mut counts := Array.replicate (limit+1) 0
  let mut clipped := false
  for k in [:removed.size] do
    let s := removed[removed.size-1-k]!
    let d := depth[parent[s]!]! + 1
    depth := depth.set! s d
    if s < freq.size then
      let l := min limit d
      lens := lens.set! s l
      counts := counts.modify l (· + 1)
      if d > limit then clipped := true
  if clipped then
    -- At the bottom level there should be exactly 2^limit slots.
    -- Split a shorter leaf, then retire one bottom leaf per excess slot.
    let mut slots := 0
    for l in [1:limit+1] do slots := slots + (counts[l]! <<< (limit-l))
    for _ in [:slots-2^limit] do
      let mut l := limit-1
      for _ in [:l] do
        if counts[l]! != 0 then break
        l := l-1
      counts := ((counts.modify l (· - 1)).modify (l+1) (· + 2)).modify limit (· - 1)
    -- Preserve merge order among equal weights, longest lengths first.
    let mut l := limit
    for s in removed do
      if s >= freq.size then continue
      for _ in [:l] do
        if counts[l]! != 0 then break
        l := l-1
      lens := lens.set! s l
      counts := counts.modify l (· - 1)
  return lens

/-- Each pair is a code-length symbol and its unsigned extra-bit value. -/
def lengthRuns (lens : Array Nat) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  for _ in [:lens.size] do
    if i == lens.size then break
    let s := lens[i]!
    let mut n := 1
    for j in [i+1:lens.size] do
      if lens[j]! != s then break
      n := n+1
    i := i+n
    if s != 0 then
      out := out.push (s,0)
      n := n-1
    for _ in [:n] do
      if n == 0 then break
      if n < 3 then
        out := out.push (s,0)
        n := n-1
      else if s != 0 then
        let r := min n 6
        out := out.push (16,r-3)
        n := n-r
      else if n <= 10 then
        out := out.push (17,n-3)
        n := 0
      else
        let r := min n 138
        out := out.push (18,r-11)
        n := n-r
  return out

/- Level-six lazy parsing. Keep a byte pending until the next position has
   had the chance to improve its match. Chains are over 15-bit hashes, so an
   unsuccessful collision still consumes one unit of the search budget. -/
private structure Dictionary where
  head : Array Nat
  prev : Array Nat

private def insertAt (x : ByteArray) (i : Nat) (d : Dictionary) : Nat × Dictionary :=
  if i == 0 || i+2 >= x.size then (0,d)
  else
    let k := ((byte x i <<< 10) ^^^ (byte x (i+1) <<< 5) ^^^ byte x (i+2)) &&& 32767
    let first := d.head[k]!
    (first, ⟨d.head.set! k i, d.prev.set! i first⟩)

private def improve (x : ByteArray) (i first lower : Nat) (prev : Array Nat) : Nat × Nat := Id.run do
  let cap := min 258 (x.size-i)
  if lower >= cap || first == 0 then return (2,0)
  let mut top := lower
  let mut dist := 0
  let mut p := first
  for t in [:(if lower >= 8 then 32 else 128)] do
    let delta := i-p
    if p == 0 || delta > 32506 || (delta == 32506 && (t != 0 || p == 32768)) then break
    if byte x (p+top) == byte x (i+top) && byte x p == byte x i &&
        byte x (p+1) == byte x (i+1) && byte x (p+2) == byte x (i+2) then
      let mut n := 3
      for j in [3:cap] do
        if byte x (p+j) != byte x (i+j) then break
        n := j+1
      if n > top then
        top := n
        dist := delta
        if top >= min 128 cap then break
    p := prev[p]!
  if dist == 0 || (top == 3 && dist > 4096) then return (2,0)
  return (top,dist)

private inductive Token where
  | lit (s : Nat)
  | copy (lc lx dc dx : Nat)
  deriving Inhabited

private def lengthClass : Array Nat := (Array.range 259).map fun len =>
  (lenBase.toList.takeWhile (· <= len)).length-1

private def copyToken (len distance : Nat) : Token :=
  let lc := lengthClass[len]!
  let d := distance-1
  let dc := if d < 4 then d else
    let k := d.log2
    2*k + ((d >>> (k-1)) % 2)
  .copy lc (len-lenBase[lc]!) dc (distance-distBase dc)

private def parse (x : ByteArray) : Array Token := Id.run do
  let mut dict : Dictionary := ⟨Array.replicate 32768 0, Array.replicate x.size 0⟩
  let mut out := #[]
  let mut i := 0
  let mut pending := false
  let mut oldLen := 2
  let mut oldDist := 0
  for _ in [:x.size] do
    if i >= x.size then break
    let (first,d) := insertAt x i dict
    dict := d
    let (n,delta) := if oldLen < 16 then improve x i first oldLen dict.prev else (2,0)
    if oldLen >= 3 && n <= oldLen then
      out := out.push (copyToken oldLen oldDist)
      let stop := i-1+oldLen
      for j in [i+1:stop] do dict := (insertAt x j dict).2
      i := stop
      pending := false
      oldLen := 2
      oldDist := 0
    else
      if pending then out := out.push (.lit (byte x (i-1)))
      i := i+1
      pending := true
      oldLen := n
      oldDist := delta
  if pending then out := out.push (.lit (byte x (i-1)))
  return out

private structure Stats where
  lit : Array Nat
  dist : Array Nat
  extra : Nat
  span : Nat

private def tally (ts : Array Token) : Stats := Id.run do
  let mut lit := (Array.replicate 286 0).set! 256 1
  let mut dist := Array.replicate 30 0
  let mut extra := 0
  let mut span := 0
  for t in ts do
    match t with
    | .lit s =>
      lit := lit.modify s (· + 1)
      span := span+1
    | .copy l x d _ =>
      lit := lit.modify (257+l) (· + 1)
      dist := dist.modify d (· + 1)
      extra := extra + lenExt l + distExt d
      span := span + lenBase[l]! + x
  return ⟨lit,dist,extra,span⟩

private def weighted (freq lens : Array Nat) : Nat := Id.run do
  let mut bits := 0
  for i in [:min freq.size lens.size] do bits := bits + freq[i]! * lens[i]!
  return bits

private def runExtra : Nat → Nat
  | 16 => 2
  | 17 => 3
  | 18 => 7
  | _ => 0

private structure Dynamic where
  ll : Array Nat
  dl : Array Nat
  cl : Array Nat
  runs : Array (Nat × Nat)
  nc : Nat
  bits : Nat

private def plan (s : Stats) : Dynamic := Id.run do
  let ll := codeLengths s.lit 15
  let dl := codeLengths s.dist 15
  -- Run-code each alphabet separately, then use one codebook for both.
  let runs := lengthRuns ll ++ lengthRuns dl
  let mut rf := Array.replicate 19 0
  let mut extra := s.extra
  for (c,_) in runs do
    rf := rf.modify c (· + 1)
    extra := extra + runExtra c
  let cl := codeLengths rf 7
  let mut nc := 4
  for i in [4:19] do
    if cl[order[i]!]?.getD 0 != 0 then nc := i+1
  let bits := 17 + 3*nc + weighted rf cl + extra + weighted s.lit ll + weighted s.dist dl
  return ⟨ll,dl,cl,runs,nc,bits⟩

private structure Book where
  lens : Array Nat
  vals : Array Nat

private def book (lens : Array Nat) : Book := ⟨lens, codes lens⟩
private def Book.send (b : Book) (w : Writer) (sym : Nat) : Writer :=
  w.put b.lens[sym]! b.vals[sym]!
private def fixedL : Book := ⟨fixedLitLens,Bed.Bgz.litCodes⟩
private def fixedD : Book := book fixedDistLens

private def header (p : Dynamic) (w0 : Writer) : Writer := Id.run do
  let mut w := ((w0.put 5 (p.ll.size-257)).put 5 (p.dl.size-1)).put 4 (p.nc-4)
  for i in [:p.nc] do w := w.put 3 (p.cl[order[i]!]?.getD 0)
  let cl := book p.cl
  for (s,x) in p.runs do w := (cl.send w s).put (runExtra s) x
  return w

private def payload (w0 : Writer) (ts : Array Token) (l d : Book) : Writer := Id.run do
  let mut w := w0
  for t in ts do
    match t with
    | .lit s => w := l.send w s
    | .copy lc lx dc dx =>
      w := (l.send w (257+lc)).put (lenExt lc) lx
      w := (d.send w dc).put (distExt dc) dx
  return l.send w 256

private def flush (w : Writer) (x : ByteArray) (pos : Nat) (ts : Array Token)
    (last : Bool) : Writer × Nat :=
  let finalBit := if last then 1 else 0
  let s := tally ts
  let p := plan s
  let fixedBytes := (3 + weighted s.lit fixedLitLens + weighted s.dist fixedDistLens + s.extra + 7)/8
  let dynBytes := (p.bits+7)/8
  let stop := pos+s.span
  -- Compare byte-rounded coded costs. A stored block has four LEN/NLEN
  -- bytes beyond its aligned header; fixed wins a tie between coded modes.
  if s.span <= 65535 && s.span+4 <= min fixedBytes dynBytes then
    let data := (w.put 3 finalBit).finish ++ Bed.Bgz.little 2 s.span ++
        Bed.Bgz.little 2 (65535-s.span) ++ x.extract pos stop
    (⟨data,0,0⟩,stop)
  else if fixedBytes <= dynBytes then
    (payload (w.put 3 (2+finalBit)) ts fixedL fixedD,stop)
  else
    (payload (header p (w.put 3 (4+finalBit))) ts (book p.ll) (book p.dl),stop)

/-- Raw DEFLATE for one BGZF member. Token-buffer flushes keep the dictionary
    and the bit cursor; only member boundaries reset both. -/
def raw (x : ByteArray) : ByteArray := Id.run do
  let ts := parse x
  let capacity := 16383
  let mut w : Writer := default
  let mut pos := 0
  for i in [:ts.size/capacity+1] do
    let start := i*capacity
    let stop := min ts.size (start+capacity)
    let part := ts.extract start stop
    -- A pending last literal is drained at finish. A copy which fills the
    -- buffer has already flushed and needs an empty final block.
    let lastLit := match part.back? with | some (.lit _) => true | _ => false
    let last := stop == ts.size && (part.size < capacity || lastLit)
    let (w',pos') := flush w x pos part last
    w := w'
    pos := pos'
    if last then break
  return w.finish

private def member (x : ByteArray) : ByteArray :=
  let dat := raw x
  let h : ByteArray := ⟨#[31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0]⟩
  h ++ Bed.Bgz.little 2 (25+dat.size) ++ dat ++ Bed.Bgz.little 4 (Bed.Bgz.crc x) ++ Bed.Bgz.little 4 x.size

/-- BGZF data members, without an implicit end marker. -/
def chunks (ba : ByteArray) : ByteArray := Id.run do
  let mut dst := ByteArray.empty
  for i in [:(ba.size+65279)/65280] do
    dst := dst ++ member (ba.extract (i*65280) ((i+1)*65280))
  return dst

def eof : ByteArray := Bed.Bgz.eof

end Bed.Deflate

