import Pig.Types
namespace Pig.Match

open Pig.Types

/-- One payload block. A sync boundary comes after this block, before the next
    block's header. Empty final payload blocks are significant. -/
structure Block where
  start : Nat
  len : Nat
  tokens : Array Token
  sync : Bool := false
  deriving Inhabited, Repr

private structure Acc where
  blocks : Array Block := #[]
  start : Nat := 0
  tokens : Array Token := #[]

private def emit (s : Acc) (t : Token) (after : Nat) (checkFull : Bool := true) : Acc :=
  let a := s.tokens.push t
  if checkFull && a.size == 16383 then
    ⟨s.blocks.push ⟨s.start, after - s.start, a, false⟩, after, #[]⟩
  else ⟨s.blocks, s.start, a⟩

private def endPiece (s : Acc) (stop : Nat) (last : Bool) : Acc :=
  if !s.tokens.isEmpty || last then
    ⟨s.blocks.push ⟨s.start, stop - s.start, s.tokens, !last⟩, stop, #[]⟩
  else
    let i := s.blocks.size - 1
    let b := s.blocks[i]!
    ⟨s.blocks.set! i {b with sync := true}, stop, #[]⟩

private structure Tune where
  good : Nat
  lazyLimit : Nat
  nice : Nat
  chain : Nat

private def tuning : Nat → Tune
  | 1 => ⟨4,4,8,4⟩
  | 2 => ⟨4,5,16,8⟩
  | 3 => ⟨4,6,32,32⟩
  | 4 => ⟨4,4,16,16⟩
  | 5 => ⟨8,16,32,32⟩
  | 6 => ⟨8,16,128,128⟩
  | 7 => ⟨8,32,128,256⟩
  | 8 => ⟨32,128,258,1024⟩
  | _ => ⟨32,258,258,4096⟩

/-- Absolute positions in a 15-bit three-byte hash chain, with a ring of
    predecessor links. The absolute coordinates avoid copying on a window slide. -/
private structure Dict where
  heads : Array Nat
  links : Array Nat

private def emptyDict (n : Nat) : Dict :=
  ⟨Array.replicate 32768 0, Array.replicate (min n 32768) 0⟩

private def hashAt (a : ByteArray) (p : Nat) : Nat :=
  ((a[p]!.toNat <<< 10) ^^^ (a[p+1]!.toNat <<< 5) ^^^ a[p+2]!.toNat) &&& 32767

private def enter (a : ByteArray) (p : Nat) (d : Dict) : Nat × Dict :=
  let h := hashAt a p
  let old := d.heads[h]!
  (old, ⟨d.heads.set! h p, d.links.set! (p &&& 32767) old⟩)

private def enterRange (a : ByteArray) (lo hi : Nat) (d : Dict) : Dict := Id.run do
  let mut dic := d
  for j in [lo:hi] do
    dic := (enter a j dic).2
  return dic

private def common (a : ByteArray) (x y : Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    if a[x+i]! == a[y+i]! then common a x y n (i+1) else i

/-- Closest match first; equal-length ties retain the first candidate. The
    oldest permissible distance is inclusive only for the initial hash head. -/
private def chase (a : ByteArray) (links : Array Nat) (p lower top nice : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, best, found => (best,found)
  | n+1, q, best, found =>
    let k := if best < top && a[q+best]! == a[p+best]! &&
                  a[q+best-1]! == a[p+best-1]! && a[q]! == a[p]! && a[q+1]! == a[p+1]! then
                common a p q (top-2) 2 else 0
    let found' := if k > best then q else found
    let best' := max k best
    if k >= nice || n == 0 || best' >= top then (best',found')
    else
      let next := links[q &&& 32767]!
      if next <= lower then (best',found')
      else chase a links p lower top nice n next best' found'

private def longest (a : ByteArray) (links : Array Nat) (t : Tune)
    (origin stop p q prev : Nat) : Nat × Nat :=
  if q <= origin || p-q > 32506 || q >= p || stop < p+3 ||
      (p-q == 32506 && ((q-origin) &&& 32767) == 0 && stop-p < 262) then (2,0)
  else
    let count := if prev >= t.good then t.chain / 4 else t.chain
    let top := min 258 (stop-p)
    chase a links p (max origin (p-32506)) top (min t.nice top) count q prev 0

private def fastLoop (a : ByteArray) (t : Tune) (origin stop : Nat) :
    Nat → Nat → Dict → Acc → Dict × Acc
  | 0, _, d, s => (d,s)
  | n+1, p, d, s =>
    if p >= stop then (d,s) else
    let (q,d) := if p+3 <= stop then enter a p d else (0,d)
    let (k,m) := longest a d.links t origin stop p q 2
    if k < 3 then
      fastLoop a t origin stop n (p+1) d (emit s (.lit a[p]!.toNat) (p+1))
    else
      let next := p+k
      let d := if k <= t.lazyLimit && next+3 <= stop then enterRange a (p+1) next d else d
      fastLoop a t origin stop n next d (emit s (.copy k (p-m)) next)

private def drainLiteral (a : ByteArray) (stop : Nat) (pending : Bool) (s : Acc) : Acc :=
  if pending then emit s (.lit a[stop-1]!.toNat) stop false else s

/-- Lazy parsing carries a one-byte pending decision. Once that byte has a
    match, the next candidate must strictly improve it or the older match wins. -/
private def slowLoop (a : ByteArray) (t : Tune) (origin stop : Nat) :
    Nat → Nat → Bool → Nat → Nat → Dict → Acc → Dict × Acc
  | 0, _, ready, _, _, d, s => (d, drainLiteral a stop ready s)
  | n+1, p, ready, prev, prevAt, d, s =>
    if p >= stop then (d, drainLiteral a stop ready s) else
    let (q,d) := if p+3 <= stop then enter a p d else (0,d)
    let (k,m) := if prev < t.lazyLimit then longest a d.links t origin stop p q prev else (2,0)
    let k := if k == 3 && p-m > 4096 then 2 else k
    if prev >= 3 && k <= prev then
      let next := p+prev-1
      let d := enterRange a (p+1) (min next (stop-2)) d
      slowLoop a t origin stop n next false 2 0 d (emit s (.copy prev (p-1-prevAt)) next)
    else
      let s := if ready then emit s (.lit a[p-1]!.toNat) p else s
      slowLoop a t origin stop n (p+1) true k m d s

private def literalPiece (a : ByteArray) (start stop : Nat) (s : Acc) : Acc := Id.run do
  let mut out := s
  for p in [start:stop] do
    out := emit out (.lit a[p]!.toNat) (p+1)
  return out

private def runLoop (a : ByteArray) (origin stop : Nat) : Nat → Nat → Acc → Acc
  | 0, _, s => s
  | n+1, p, s =>
    if p >= stop then s else
    let k := if p > origin && p+3 <= stop && a[p-1]! == a[p]! then
               common a p (p-1) (min 258 (stop-p) - 1) 1 else 0
    if k >= 3 then runLoop a origin stop n (p+k) (emit s (.copy k 1) (p+k))
    else runLoop a origin stop n (p+1) (emit s (.lit a[p]!.toNat) (p+1))

/-- Cuts for Z_BLOCK flushing. A random-data RSYNC hit occurs on average once
    per 4096 bytes; a run without hits still respects the configured maximum. -/
private def cuts (cfg : Opts) (a : ByteArray) (cap : Nat) : Array Nat := Id.run do
  if a.size == 0 then return #[0]
  let mut ends := #[]
  if cfg.rsyncable then
    let mut h := 2047
    let mut last := 0
    for i in [0:a.size] do
      h := ((h <<< 1) ^^^ a[i]!.toNat) &&& 4095
      let e := i+1
      if h == 2047 || e-last == cap || e == a.size then
        ends := ends.push e
        last := e
  else
    for j in [0:((a.size+cap-1)/cap)] do
      ends := ends.push (min ((j+1)*cap) a.size)
  return ends

def tokenize (cfg : Opts) (input : ByteArray) : Array Block := Id.run do
  let cap := max 1 (cfg.blockKiB*1024)
  let t := tuning cfg.level
  let mut job := 0
  let mut start := 0
  let mut origin := 0
  let mut d := emptyDict input.size
  let mut out : Acc := {}
  for stop in cuts cfg input cap do
    let newJob := stop-job > cap
    if newJob then job := start
    let reset := cfg.independent || (newJob && cfg.processes != 1)
    let oldOrigin := origin
    if reset then origin := if cfg.independent then start else start-32768
    if cfg.strategy == .huffman || cfg.level == 0 then
      out := literalPiece input start stop out
    else if cfg.strategy == .rle then
      out := runLoop input origin stop (stop-start) start out
    else
      let lo := if reset then origin else max oldOrigin (start-2)
      if reset && !cfg.independent then d := {d with heads := Array.replicate 32768 0}
      d := enterRange input lo (min start (stop-2)) d
      let pair := if cfg.level <= 3 then
                    fastLoop input t origin stop (stop-start) start d out
                  else slowLoop input t origin stop (stop-start) start false 2 0 d out
      d := pair.1
      out := pair.2
    out := endPiece out stop (stop == input.size)
    start := stop
  return out.blocks

def cutPositions (cfg : Opts) (input : ByteArray) : Array Nat :=
  cuts cfg input (max 1 (cfg.blockKiB*1024))

/-- One independent compression job: its history before the input slice
    comes entirely from the preset dictionary. -/
def tokenizeJob (cfg : Opts) (input : ByteArray) (jobStart : Nat) (stops : Array Nat) : Array Block := Id.run do
  let t := tuning cfg.level
  let mut start := jobStart
  let mut origin := if cfg.independent then jobStart else jobStart-32768
  let mut d := emptyDict input.size
  let mut out : Acc := { start := jobStart }
  for stop in stops do
    if cfg.independent then origin := start
    if cfg.strategy == .huffman || cfg.level == 0 then
      out := literalPiece input start stop out
    else if cfg.strategy == .rle then
      out := runLoop input origin stop (stop-start) start out
    else
      let lo := if start == jobStart then origin else max origin (start-2)
      d := enterRange input lo (min start (stop-2)) d
      let pair := if cfg.level <= 3 then
                    fastLoop input t origin stop (stop-start) start d out
                  else slowLoop input t origin stop (stop-start) start false 2 0 d out
      d := pair.1
      out := pair.2
    out := endPiece out stop (stop == input.size)
    start := stop
  return out.blocks

end Pig.Match
