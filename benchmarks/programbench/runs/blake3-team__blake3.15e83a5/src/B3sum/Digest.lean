import Std.Tactic
import B3sum.Parallel
namespace B3sum.Digest

-- Four consecutive little-endian words. Named lanes let the compression loop
-- use fixed projections, without allocating and updating an array per G.
structure Quad where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

structure CV where
  lo : Quad
  hi : Quad

structure Block where
  r0 : Quad
  r1 : Quad
  r2 : Quad
  r3 : Quad

private def iv : CV :=
  ⟨⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A⟩,
   ⟨0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩⟩

private def chunkStart : UInt32 := 1
private def chunkEnd : UInt32 := 2
private def parentNode : UInt32 := 4
private def rootNode : UInt32 := 8
private def keyedHash : UInt32 := 16
private def deriveContext : UInt32 := 32
private def deriveMaterial : UInt32 := 64

@[inline] private def pack (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

@[inline] private def load32 (bs : ByteArray) (i : Nat) (h : i + 4 ≤ bs.size) : UInt32 :=
  pack (bs.get i (by omega)) (bs.get (i+1) (by omega))
       (bs.get (i+2) (by omega)) (bs.get (i+3) (by omega))

private def byteOrZero (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs.get i h else 0

private def padded32 (bs : ByteArray) (i : Nat) : UInt32 :=
  pack (byteOrZero bs i) (byteOrZero bs (i+1))
       (byteOrZero bs (i+2)) (byteOrZero bs (i+3))

private def loadQuad (bs : ByteArray) (i : Nat) : Quad :=
  if h : i + 16 ≤ bs.size then
    ⟨load32 bs i (by omega), load32 bs (i+4) (by omega),
     load32 bs (i+8) (by omega), load32 bs (i+12) (by omega)⟩
  else if i < bs.size then
    ⟨padded32 bs i, padded32 bs (i+4), padded32 bs (i+8), padded32 bs (i+12)⟩
  else ⟨0, 0, 0, 0⟩

private def loadBlock (bs : ByteArray) (i : Nat) : Block :=
  ⟨loadQuad bs i, loadQuad bs (i+16), loadQuad bs (i+32), loadQuad bs (i+48)⟩

@[inline] private def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32-n))

@[inline] private def mix (a b c d x y : UInt32) : Quad :=
  let a := a + b + x
  let d := rotr (d ^^^ a) 16
  let c := c + d
  let b := rotr (b ^^^ c) 12
  let a := a + b + y
  let d := rotr (d ^^^ a) 8
  let c := c + d
  let b := rotr (b ^^^ c) 7
  ⟨a, b, c, d⟩

private def round (v m : Block) : Block :=
  let p := mix v.r0.a v.r1.a v.r2.a v.r3.a m.r0.a m.r0.b
  let q := mix v.r0.b v.r1.b v.r2.b v.r3.b m.r0.c m.r0.d
  let r := mix v.r0.c v.r1.c v.r2.c v.r3.c m.r1.a m.r1.b
  let s := mix v.r0.d v.r1.d v.r2.d v.r3.d m.r1.c m.r1.d
  let i := mix p.a q.b r.c s.d m.r2.a m.r2.b
  let j := mix q.a r.b s.c p.d m.r2.c m.r2.d
  let k := mix r.a s.b p.c q.d m.r3.a m.r3.b
  let l := mix s.a p.b q.c r.d m.r3.c m.r3.d
  ⟨⟨i.a, j.a, k.a, l.a⟩, ⟨l.b, i.b, j.b, k.b⟩,
   ⟨k.c, l.c, i.c, j.c⟩, ⟨j.d, k.d, l.d, i.d⟩⟩

private def permute (m : Block) : Block :=
  ⟨⟨m.r0.c, m.r1.c, m.r0.d, m.r2.c⟩, ⟨m.r1.d, m.r0.a, m.r1.a, m.r3.b⟩,
   ⟨m.r0.b, m.r2.d, m.r3.a, m.r1.b⟩, ⟨m.r2.b, m.r3.c, m.r3.d, m.r2.a⟩⟩

-- n further permutations after the first round.
private def rounds (v m : Block) : Nat → Block
  | 0 => round v m
  | n+1 => rounds (round v m) (permute m) n

structure Params where
  key : CV
  flags : UInt32

def normal : Params := ⟨iv, 0⟩

/-- BLAKE3 keyed mode takes an exactly 32-byte key. Check the length before
    calling this constructor on external input. -/
def keyed (key : ByteArray) : Params :=
  ⟨⟨loadQuad key 0, loadQuad key 16⟩, keyedHash⟩

/-- The input to a node's final compression, *not* just its chaining value.
    Root output must be able to substitute an output counter and set ROOT. -/
structure Output where
  cv : CV
  block : Block
  counter : UInt64
  blockLen : UInt32
  flags : UInt32

private def compress (o : Output) (counter : UInt64) (flags : UInt32) : Block :=
  let v : Block := ⟨o.cv.lo, o.cv.hi, iv.lo,
    ⟨counter.toUInt32, (counter >>> 32).toUInt32, o.blockLen, flags⟩⟩
  rounds v o.block 6

@[inline] private def xor4 (x y : Quad) : Quad :=
  ⟨x.a ^^^ y.a, x.b ^^^ y.b, x.c ^^^ y.c, x.d ^^^ y.d⟩

private def lowCV (v : Block) : CV := ⟨xor4 v.r0 v.r2, xor4 v.r1 v.r3⟩

private def chaining (o : Output) : CV := lowCV (compress o o.counter o.flags)

private def rootBlock (o : Output) (counter : UInt64) : Block :=
  let v := compress o counter (o.flags ||| rootNode)
  ⟨xor4 v.r0 v.r2, xor4 v.r1 v.r3, xor4 v.r2 o.cv.lo, xor4 v.r3 o.cv.hi⟩

private def parent (p : Params) (left right : CV) : Output :=
  ⟨p.key, ⟨left.lo, left.hi, right.lo, right.hi⟩, 0, 64, p.flags ||| parentNode⟩

structure Hasher where
  params : Params
  chunk : UInt64
  cv : CV
  blocks : Nat
  tail : ByteArray
  -- Completed left subtrees, newest/smallest first.
  stack : List CV

def init (p : Params) : Hasher := ⟨p, 0, p.key, 0, ByteArray.empty, []⟩

private def leafFlags (s : Hasher) : UInt32 :=
  if s.blocks == 0 then s.params.flags ||| chunkStart else s.params.flags

-- count is the number of completed chunks *including* the new right child.
-- Carries in the binary chunk count identify exactly the pending left siblings.
private def pushCV (p : Params) (count : UInt64) (right : CV) : List CV → List CV
  | [] => [right]
  | left :: rest =>
    if count &&& 1 == 0 then
      pushCV p (count >>> 1) (chaining (parent p left right)) rest
    else right :: left :: rest

-- A following input byte is known to exist, so this full block is not the root.
private def advance (s : Hasher) (b : Block) : Hasher :=
  if s.blocks == 15 then
    let cv := chaining ⟨s.cv, b, s.chunk, 64, leafFlags s ||| chunkEnd⟩
    let count := s.chunk + 1
    ⟨s.params, count, s.params.key, 0, ByteArray.empty, pushCV s.params count cv s.stack⟩
  else
    let cv := chaining ⟨s.cv, b, s.chunk, 64, leafFlags s⟩
    {s with blocks := s.blocks + 1, cv := cv, tail := ByteArray.empty}

-- Direct packed input, with no slice or intermediate byte list per block.
private def absorb (data : ByteArray) (s : Hasher) (off : Nat) : Nat → Hasher
  | 0 => {s with tail := data.extract off data.size}
  | n+1 => absorb data (advance s (loadBlock data off)) (off+64) n

private def fromOffset (s : Hasher) (data : ByteArray) (off : Nat) : Hasher :=
  absorb data s off ((data.size - off - 1) / 64)

/-- Consume any fragmentation of the input. Only a last block (1..64 bytes
    after nonempty input) is held back, even at exact chunk boundaries. -/
def update (s : Hasher) (data : ByteArray) : Hasher :=
  if data.size == 0 then s
  else if s.tail.size == 0 then fromOffset s data 0
  else
    let need := 64 - s.tail.size
    if data.size ≤ need then {s with tail := s.tail ++ data}
    else
      let filled := s.tail ++ data.extract 0 need
      fromOffset (advance s (loadBlock filled 0)) data need

def finish (s : Hasher) : Output :=
  let last : Output :=
    ⟨s.cv, loadBlock s.tail 0, s.chunk, s.tail.size.toUInt32, leafFlags s ||| chunkEnd⟩
  s.stack.foldl (fun right left => parent s.params left (chaining right)) last

/-- The first 32 root bytes of the UTF-8 context hash are already in the
    little-endian word representation needed for the material key. -/
def derivation (ctx : String) : Params :=
  let s := update (init ⟨iv, deriveContext⟩) ctx.toUTF8
  let o := finish s
  ⟨lowCV (compress o 0 (o.flags ||| rootNode)), deriveMaterial⟩

private def outputByte (b : Block) (i : Nat) : UInt8 :=
  let q := match i / 16 with
    | 0 => b.r0 | 1 => b.r1 | 2 => b.r2 | _ => b.r3
  let w := match (i / 4) % 4 with
    | 0 => q.a | 1 => q.b | 2 => q.c | _ => q.d
  (w >>> (8 * (i % 4)).toUInt32).toUInt8

private def prependBytes (b : Block) (skip : Nat) (later : List UInt8) : Nat → List UInt8
  | 0 => later
  | n+1 => prependBytes b skip (outputByte b (skip+n) :: later) n

-- Walk the requested interval backwards to build the result with cons alone.
-- The recursion count is the number of earlier blocks intersecting it.
private def readBack (o : Output) (skip : Nat) (counter : UInt64) (stop : Nat)
    (later : List UInt8) : Nat → List UInt8
  | 0 => prependBytes (rootBlock o counter) skip later (stop - skip)
  | n+1 =>
    readBack o skip (counter-1) 64 (prependBytes (rootBlock o counter) 0 later stop) n

/-- Random access in root output. Divide the byte offset before narrowing the
    block counter, and never generate the prefix before the requested range. -/
def xof (o : Output) (seek len : Nat) : List UInt8 :=
  match len with
  | 0 => []
  | n+1 =>
    let skip := seek % 64
    let last := skip + n
    let blocks := last / 64
    readBack o skip (seek / 64 + blocks).toUInt64 (last % 64 + 1) [] blocks

-- The driver may have more than one chunk available in a packed read.
-- Independent, definitely non-final chunks can be evaluated on separate CPU
-- tasks. The stack itself has a single owner and is updated in input order.
private def interior (p : Params) (data : ByteArray) (ctr : UInt64) (off : Nat) (cv : CV) :
    Nat → CV
  | 0 => chaining ⟨cv, loadBlock data off, ctr, 64, p.flags ||| chunkEnd⟩
  | n+1 =>
    interior p data ctr (off+64) (chaining ⟨cv, loadBlock data off, ctr, 64, p.flags⟩) n

private def wholeChunk (p : Params) (data : ByteArray) (ctr : UInt64) (off : Nat) : CV :=
  let cv := chaining ⟨p.key, loadBlock data off, ctr, 64, p.flags ||| chunkStart⟩
  interior p data ctr (off+64) cv 14

private def chunkRun (p : Params) (data : ByteArray) (ctr : UInt64) (off : Nat)
    (acc : List CV) : Nat → List CV
  | 0 => acc.reverse
  | n+1 => chunkRun p data (ctr+1) (off+1024) (wholeChunk p data ctr off :: acc) n

private def addRun (p : Params) (old : UInt64 × List CV) (run : List CV) : UInt64 × List CV :=
  run.foldl (fun (ctr, stack) cv =>
    let total := ctr + 1
    (total, pushCV p total cv stack)) old

def updateParallel (lanes : Nat) (s : Hasher) (data : ByteArray) : Hasher := Id.run do
  if lanes ≤ 1 || data.size ≤ 16384 then return update s data
  let buffered := s.blocks * 64 + s.tail.size
  let lead := if buffered == 0 then 0 else 1024 - buffered
  -- Keep a final (possibly full) chunk for finish, which needs root material.
  let full := (data.size - lead - 1) / 1024
  let groups := min lanes (full / 8)
  if groups < 2 then return update s data
  let start := if buffered == 0 then s else
    let ready := update s (data.extract 0 lead)
    advance ready (loadBlock ready.tail 0)
  let p := start.params
  let runs := Parallel.mapGroups (fun i =>
      let first := i * full / groups
      let stop := (i + 1) * full / groups
      chunkRun p data (start.chunk + first.toUInt64) (lead + first*1024) [] (stop-first))
    (List.range groups)
  let (ctr, stack) := runs.foldl (addRun p) (start.chunk, start.stack)
  return fromOffset ⟨p, ctr, p.key, 0, ByteArray.empty, stack⟩ data (lead + full*1024)

@[simp] theorem update_empty (s : Hasher) : update s ByteArray.empty = s := rfl

private theorem prependBytes_length (b : Block) (skip : Nat) (later : List UInt8) (n : Nat) :
    (prependBytes b skip later n).length = n + later.length := by
  induction n generalizing later with
  | zero => simp [prependBytes]
  | succ n ih =>
    rw [prependBytes, ih, List.length_cons]
    omega

private theorem readBack_length (o : Output) (skip : Nat) (h : skip ≤ 64) (counter : UInt64)
    (stop : Nat) (later : List UInt8) (n : Nat) :
    (readBack o skip counter stop later n).length = stop + 64 * n - skip + later.length := by
  induction n generalizing counter stop later with
  | zero => simp [readBack, prependBytes_length]
  | succ n ih =>
    rw [readBack, ih, prependBytes_length]
    omega

theorem xof_length (o : Output) (seek len : Nat) : (xof o seek len).length = len := by
  cases len with
  | zero => rfl
  | succ n =>
    have bound : seek % 64 ≤ 64 := by omega
    unfold xof
    rw [readBack_length _ _ bound]
    simp only [List.length_nil, Nat.add_zero]
    omega

end B3sum.Digest
