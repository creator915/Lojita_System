import Br.Types

namespace Br.Entropy

open Br.Types

/-- The symbols at each positive depth form one interval of canonical codes. -/
structure Tree where
  singleton : Option Nat
  counts : Array Nat
  ordered : Array Nat
  deriving Inhabited

private def decodeLevel (t : Tree) : Nat → Nat → Nat → Nat → BM Nat
  | 0, _, _, _ => badWith .huffmanSpace
  | fuel + 1, depth, residual, offset => do
    let code := 2 * residual + (← getBits 1)
    let count := t.counts[depth]?.getD 0
    if code < count then
      match t.ordered[offset + code]? with
      | some v => return v
      | none => badWith .huffmanSpace
    else
      decodeLevel t fuel (depth + 1) (code - count) (offset + count)

/-- Read one prefix codeword, consuming no bits for a one-symbol tree. -/
def symbol (t : Tree) : BM Nat :=
  match t.singleton with
  | some v => pure v
  | none => decodeLevel t 15 1 0 0

private def single (v : Nat) : Tree := ⟨some v, #[], #[]⟩

-- Place symbols stably into depth buckets: ties receive codes in symbol order.
private def canonical (lengths : Array Nat) : Tree := Id.run do
  let mut groups := Array.replicate 16 (#[] : Array Nat)
  for i in [:lengths.size] do
    let d := lengths[i]!
    if d != 0 then groups := groups.modify d (·.push i)
  let mut ordered := #[]
  let mut counts := #[]
  for g in groups do
    counts := counts.push g.size
    ordered := ordered ++ g
  return ⟨none, counts, ordered⟩

private def simpleTree (width limit : Nat) : BM Tree := do
  let n := (← getBits 2) + 1
  let mut syms : Array Nat := #[]
  for _ in [:n] do
    let v ← getBits width
    if v >= limit then return ← badWith .simpleAlphabet
    if syms.contains v then return ← badWith .simpleSame
    syms := syms.push v
  if n == 1 then return single syms[0]!
  let select ← if n == 4 then getBits 1 else pure 0
  let (counts, fixedPrefix) :=
    if n == 2 then (#[0, 2], 0)
    else if n == 3 then (#[0, 1, 2], 1)
    else if select == 0 then (#[0, 0, 4], 0)
    else (#[0, 1, 1, 2], 2)
  let tailSyms := (syms.extract fixedPrefix n).qsort (· < ·)
  return ⟨none, counts, syms.extract 0 fixedPrefix ++ tailSyms⟩

private def lengthOrder : Array Nat :=
  #[1, 2, 3, 4, 0, 5, 17, 6, 16, 7, 8, 9, 10, 11, 12, 13, 14, 15]

private def readSmallLength : BM Nat := do
  match ← getBits 2 with
  | 0 => return 0
  | 1 => return 4
  | 2 => return 3
  | _ =>
    if (← getBits 1) == 0 then return 2
    if (← getBits 1) == 0 then return 1
    return 5

private def codeLengthTree (skip : Nat) : BM Tree := do
  let mut space := 32
  let mut used := 0
  let mut last := 0
  let mut lengths := Array.replicate 18 0
  for i in [skip:18] do
    let d ← readSmallLength
    if d != 0 then
      let weight := 32 >>> d
      if weight > space then return ← badWith .clSpace
      space := space - weight
      used := used + 1
      last := lengthOrder[i]!
      lengths := lengths.set! last d
      if space == 0 then break
  if space == 0 then return canonical lengths
  if used == 1 then return single last
  badWith .clSpace

private def pushCopies {α : Type} (a : Array α) (n : Nat) (v : α) : Array α := Id.run do
  let mut result := a
  for _ in [:n] do result := result.push v
  return result

private def complexTree (skip limit : Nat) : BM Tree := do
  let code ← codeLengthTree skip
  let mut lengths : Array Nat := #[]
  let mut space := 32768
  let mut prevLen := 8
  let mut prevTag := 0
  let mut prevRun := 0
  for _ in [:limit] do
    let tag ← symbol code
    let d := if tag < 16 then tag else if tag == 16 then prevLen else 0
    let mut n := 1
    if tag >= 16 then
      let w := if tag == 16 then 2 else 3
      let prior := if tag == prevTag then prevRun else 0
      let total := ((prior - 2) <<< w) + 3 + (← getBits w)
      -- A consecutive repeat extends the prior run; only append its increment.
      n := total - prior
      prevRun := total
    prevTag := tag
    if lengths.size + n > limit then return ← badWith .huffmanSpace
    if d != 0 then
      let weight := n * (32768 >>> d)
      if weight > space then return ← badWith .huffmanSpace
      space := space - weight
      prevLen := d
    lengths := pushCopies lengths n d
    if space == 0 then return canonical lengths
    if lengths.size == limit then break
  badWith .huffmanSpace

/-- Read a Brotli prefix code. The simple representation uses the width of the
    full alphabet; no symbol (in either representation) may reach `limit`. -/
def readTreeLimited (alphabet limit : Nat) : BM Tree := do
  if limit == 0 || limit > alphabet then return ← bad
  let h ← getBits 2
  if h == 1 then
    let width := if alphabet <= 1 then 0 else (alphabet - 1).log2 + 1
    simpleTree width limit
  else complexTree h limit

/-- RFC 7932 §§3.4–3.5. The bit cursor stops exactly at the end of the tree. -/
def readTree (alphabet : Nat) : BM Tree := readTreeLimited alphabet alphabet

/-- RFC variable-length block-type / tree count, in the range 1 through 256. -/
def readCount : BM Nat := do
  if (← getBits 1) == 0 then return 1
  let w ← getBits 3
  return 1 + (1 <<< w) + (← getBits w)

-- (first count, extra width), indexed by the block count symbol.
private def countRanges : Array (Nat × Nat) := #[
  (1,2), (5,2), (9,2), (13,2), (17,3), (25,3), (33,3), (41,3),
  (49,4), (65,4), (81,4), (97,4), (113,5), (145,5), (177,5), (209,5),
  (241,6), (305,6), (369,7), (497,8), (753,9), (1265,10), (2289,11),
  (4337,12), (8433,13), (16625,24) ]

def readBlockCount (t : Tree) : BM Nat := do
  let code ← symbol t
  let some (base, width) := countRanges[code]? | bad
  return base + (← getBits width)

/-- Independent switch history and outstanding count for one block category. -/
structure BlockState where
  numTypes : Nat := 1
  typeTree : Tree := single 0
  countTree : Tree := single 0
  previous : Nat := 1
  current : Nat := 0
  remaining : Nat := 16777216
  deriving Inhabited

/-- The first type is implicit zero; only multi-type categories have count bits. -/
def readBlock : BM BlockState := do
  let n ← readCount
  if n == 1 then return {}
  let t ← readTree (n + 2)
  let c ← readTree 26
  let k ← readBlockCount c
  return { numTypes := n, typeTree := t, countTree := c, remaining := k }

/-- Charge one symbol to its category, switching first if necessary. The returned
    `current` selects the block type for *this* symbol. -/
def nextBlock (s : BlockState) : BM BlockState := do
  if s.remaining != 0 then return { s with remaining := s.remaining - 1 }
  if s.numTypes < 2 then return ← bad
  let code ← symbol s.typeTree
  let nextType := if code == 0 then s.previous
    else if code == 1 then (s.current + 1) % s.numTypes else code - 2
  if nextType >= s.numTypes then return ← bad
  let n ← readBlockCount s.countTree
  return { s with previous := s.current, current := nextType, remaining := n - 1 }

-- RFC 7932 §7.1. Build the three byte-indexed LUTs once from their ranges.
private def recentClass (p : Nat) : Nat :=
  if p < 32 then (if p == 9 || p == 10 || p == 13 then 4 else 0)
  else if p < 48 then #[8,12,16,12,12,20,12,16,24,28,12,12,32,12,36,12][p-32]!
  else if p < 58 then 44
  else if p < 65 then #[32,32,24,40,28,12,12][p-58]!
  else if p < 91 || (p >= 97 && p < 123) then
    let u := p % 32
    let v := u == 1 || u == 5 || u == 9 || u == 15 || u == 21
    (if p < 91 then 48 else 56) + (if v then 0 else 4)
  else if p < 127 then #[24,12,28,12,12,12][(p-91) % 32]!
  else if p == 127 then 0
  else (if p < 192 then 0 else 2) + p % 2

private def olderClass (p : Nat) : Nat :=
  if p <= 32 || (p >= 127 && p < 224) then 0
  else if (p >= 48 && p <= 57) || (p >= 65 && p <= 90) || p >= 224 then 2
  else if p >= 97 && p <= 122 then 3
  else 1

private def signedClass (p : Nat) : Nat :=
  if p == 0 then 0 else if p < 16 then 1 else if p < 64 then 2
  else if p < 128 then 3 else if p < 192 then 4 else if p < 240 then 5
  else if p < 255 then 6 else 7

def lut0 : Array Nat := (Array.range 256).map recentClass
def lut1 : Array Nat := (Array.range 256).map olderClass
def lut2 : Array Nat := (Array.range 256).map signedClass

/-- Literal context ID. `p1` is most recent; both history bytes start at zero. -/
def literalContext (mode : Nat) (p1 p2 : UInt8) : Nat :=
  match mode with
  | 0 => p1.toNat % 64
  | 1 => p1.toNat >>> 2
  | 2 => lut0[p1.toNat]! ||| lut1[p2.toNat]!
  | _ => (lut2[p1.toNat]! <<< 3) ||| lut2[p2.toNat]!

def distanceContext (copyLength : Nat) : Nat := min (copyLength - 2) 3

private def inverseMtf (values : Array Nat) (numTrees : Nat) : Array Nat := Id.run do
  let mut mtf := Array.range numTrees
  let mut result := Array.emptyWithCapacity values.size
  for rank in values do
    let v := mtf[rank]!
    if rank != 0 then
      for i in [:rank] do
        let j := rank - i
        mtf := mtf.set! j mtf[j-1]!
      mtf := mtf.set! 0 v
    result := result.push v
  return result

/-- Read NTREES and its (block-major) context map. No RLE, tree, or IMTF bits
    exist for NTREES = 1. For multiple trees, check coverage *after* IMTF. -/
def readContextMap (size : Nat) : BM (Nat × Array Nat) := do
  let n ← readCount
  -- Check tree coverage only on the complete map, not on a short prefix.
  if size == 0 || size > 64 * 256 then return ← badWith .contextCoverage
  if n == 1 then return (1, Array.replicate size 0)
  let hasRuns ← getBits 1
  let rle ← if hasRuns == 0 then pure 0 else (· + 1) <$> getBits 4
  let t ← readTree (n + rle)
  let mut a := Array.emptyWithCapacity size
  for _ in [:size] do
    let x ← symbol t
    if x != 0 && x <= rle then
      let k := (1 <<< x) + (← getBits x)
      if a.size + k > size then return ← badWith .contextRepeat
      a := pushCopies a k 0
    else
      a := a.push (x - rle)
    if a.size == size then break
  let imtf ← getBits 1
  let entries := if imtf == 0 then a else inverseMtf a n
  let seen := entries.foldl (fun s v => s.set! v true) (Array.replicate n false)
  if seen.contains false then return ← badWith .contextCoverage
  return (n, entries)

/-- Decode WBITS and report whether the extension marker was actually present.
    RFC 7932 is the default. If enabled, the large-window extension uses the
    10..30 WBITS profile (RFC 9841 §6); the flag is not inferred from WBITS. -/
def readWindow (allowLarge : Bool := false) : BM (Nat × Bool) := do
  if (← getBits 1) == 0 then return (16, false)
  let a ← getBits 3
  if a != 0 then return (17 + a, false)
  let b ← getBits 3
  if b == 0 then return (17, false)
  if b != 1 then return (8 + b, false)
  if !allowLarge then return ← badWith .windowBits
  if (← getBits 1) != 0 then return ← badWith .windowBits
  let w ← getBits 6
  if w < 10 || w > 30 then return ← badWith .windowBits
  return (w, true)

inductive MetaHeader where
  | empty
  | metadata (last : Bool) (length : Nat)
  | uncompressed (length : Nat)
  | compressed (last : Bool) (length : Nat)
  deriving BEq, Inhabited, Repr

/-- Read the outer meta-block fields, not the body. Raw/metadata payloads
    start at the returned byte-aligned cursor. For `.compressed`, continue
    at the returned bit cursor with `readHeader`. -/
def readMetaHeader : BM MetaHeader := do
  let last := (← getBits 1) != 0
  if last then
    if (← getBits 1) != 0 then
      padByte
      return .empty
  let mn ← getBits 2
  if mn == 3 then
    if (← getBits 1) != 0 then return ← badWith .reserved
    let n ← getBits 2
    let raw ← getBits (8 * n)
    if n > 1 && (raw >>> (8 * (n - 1))) == 0 then return ← badWith .exuberantMetaNibble
    padByteAs .padding1
    return .metadata last (if n == 0 then 0 else raw + 1)
  let n := mn + 4
  let raw ← getBits (4 * n)
  if n > 4 && (raw >>> (4 * (n - 1))) == 0 then return ← badWith .exuberantNibble
  if !last then
    if (← getBits 1) != 0 then
      padByteAs .padding1
      return .uncompressed (raw + 1)
  return .compressed last (raw + 1)

/-- Entropy data for a compressed meta-block, including the three *independent*
    block switch states. NPOSTFIX is a bit count; NDIRECT is already shifted. -/
structure Header where
  literalBlock : BlockState
  commandBlock : BlockState
  distanceBlock : BlockState
  npostfix : Nat
  ndirect : Nat
  modes : Array Nat
  literalMap : Array Nat
  distanceMap : Array Nat
  literalTrees : Array Tree
  commandTrees : Array Tree
  distanceTrees : Array Tree
  deriving Inhabited

private def readArray {α : Type} (count : Nat) (entry : BM α) : BM (Array α) := do
  let mut entries := Array.emptyWithCapacity count
  for _ in [:count] do entries := entries.push (← entry)
  return entries

-- Extension trees use the full alphabet's simple-symbol width, but may not
-- contain a group that could represent a distance beyond the 32-bit profile.
private def distanceSizes (large : Bool) (p d : Nat) : Nat × Nat := Id.run do
  let first := 16 + d
  if !large then
    let n := first + (48 <<< p)
    return (n, n)
  let full := first + (124 <<< p)
  for group in [:124] do
    let nbits := group / 2 + 1
    let maxDist := ((((3 + group % 2) <<< nbits) - 4) <<< p) + d
    if maxDist > 0x7ffffffc then return (full, first + (group <<< p))
  return (full, full)

/-- Read the compressed portion of the meta-block header (NBLTYPESL through
    the last distance tree). Pass the marker flag returned by `readWindow`. -/
def readHeader (largeWindow : Bool := false) : BM Header := do
  let lb ← readBlock
  let cb ← readBlock
  let db ← readBlock
  let p ← getBits 2
  let d := (← getBits 4) <<< p
  let modes ← readArray lb.numTypes (getBits 2)
  let (nl, lm) ← readContextMap (64 * lb.numTypes)
  let (nd, dm) ← readContextMap (4 * db.numTypes)
  let (full, limit) := distanceSizes largeWindow p d
  let lt ← readArray nl (readTree 256)
  let ct ← readArray cb.numTypes (readTree 704)
  let dt ← readArray nd (readTreeLimited full limit)
  return ⟨lb, cb, db, p, d, modes, lm, dm, lt, ct, dt⟩

private def atIndex {α : Type} (a : Array α) (i : Nat) : BM α :=
  match a[i]? with
  | none => bad
  | some v => pure v

/-- Read just the insert-and-copy symbol; its extra bits follow it. -/
def nextCommand (h : Header) : BM (Nat × Header) := do
  let b ← nextBlock h.commandBlock
  let t ← atIndex h.commandTrees b.current
  let v ← symbol t
  return (v, { h with commandBlock := b })

/-- Read one literal using the last two *output* bytes, regardless of origin. -/
def nextLiteral (h : Header) (p1 p2 : UInt8) : BM (UInt8 × Header) := do
  let b ← nextBlock h.literalBlock
  let m ← atIndex h.modes b.current
  let idx ← atIndex h.literalMap (64 * b.current + literalContext m p1 p2)
  let t ← atIndex h.literalTrees idx
  let v ← symbol t
  return (v.toUInt8, { h with literalBlock := b })

/-- Explicit distance symbol only; do not call for an implicit last-distance
    command. Its extra bits and history interpretation belong to the caller. -/
def nextDistance (h : Header) (copyLength : Nat) : BM (Nat × Header) := do
  let b ← nextBlock h.distanceBlock
  let idx ← atIndex h.distanceMap (4 * b.current + distanceContext copyLength)
  let t ← atIndex h.distanceTrees idx
  let v ← symbol t
  return (v, { h with distanceBlock := b })

end Br.Entropy

