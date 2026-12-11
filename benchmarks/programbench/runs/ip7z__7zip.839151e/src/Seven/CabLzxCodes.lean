import Seven.CabMeta
import Seven.CabBlocks
namespace Seven.CabLzxCodes
open Seven.CabMeta Seven.CabBlocks

-- A logical MSB-first stream in physically little-endian 16-bit words.
-- Byte-stream (raw block) transitions can rebase p; no speculative read
-- can commit even one bit beyond the supplied CFDATA slice.
structure Cursor where
  a : Array UInt8
  p : Nat := 0
  used : Nat := 0

abbrev Read := StateT Cursor (Except String)

private def peek16 (c : Cursor) : Nat :=
  let w := u16 c.a c.p
  if c.used == 0 then w else
    ((w <<< c.used) &&& 65535) ||| (u16 c.a (c.p+2) >>> (16-c.used))

private def advance (c : Cursor) (n : Nat) : Read Unit := do
  let k := c.used + n
  if c.p + 2*((k+15)/16) > c.a.size then throw dataError
  set { c with p := c.p + 2*(k/16), used := k%16 }

def bits (n : Nat) : Read Nat := do
  if n > 16 then throw dataError
  let c ← get
  let x := peek16 c >>> (16-n)
  advance c n
  return x

def field (n : Nat) : Read Nat := do
  if n ≤ 16 then bits n else
    let a ← bits (n-16)
    let b ← bits 16
    return a <<< 16 ||| b

structure Tree where
  counts : Array Nat := #[]
  first : Array Nat := #[]
  offsets : Array Nat := #[]
  symbols : Array Nat := #[]
  quick : Array Nat := #[]
  width : Nat := 0
  deriving Inhabited

-- Counting by depth gives both the first code and the slice of the
-- symbol ordering for that depth. Short codes have a compact direct
-- table; long codes do not require a 2^16 sized allocation.
def makeTree (lens : Array Nat) : Except String Tree := do
  let mut cnt := Array.replicate 17 0
  let mut maxLen := 0
  for d in lens do
    if d > 16 then throw dataError
    if d > 0 then
      cnt := cnt.set! d (cnt[d]!+1)
      maxLen := max maxLen d
  if maxLen == 0 then return {}
  let mut code := 0
  let mut off := 0
  let mut first := #[0]
  let mut offsets := #[0]
  for d in [1:17] do
    code := 2 * code
    first := first.push code
    offsets := offsets.push off
    off := off + cnt[d]!
    code := code + cnt[d]!
    if code > 1 <<< d then throw dataError
  if code != 65536 then throw dataError
  let w := min 9 maxLen
  let mut quick := Array.replicate (1 <<< w) 0
  let mut syms := Array.replicate off 0
  let mut next := offsets
  for i in [0:lens.size] do
    let d := lens[i]!
    if d > 0 then
      let idx := next[d]!
      next := next.set! d (idx+1)
      syms := syms.set! idx i
      if d ≤ w then
        let start := (first[d]! + idx - offsets[d]!) <<< (w-d)
        for j in [start:start+(1 <<< (w-d))] do
          quick := quick.set! j ((i <<< 5) ||| d)
  return ⟨cnt, first, offsets, syms, quick, w⟩

def symbol (t : Tree) : Read Nat := do
  if t.width == 0 then throw dataError
  let c ← get
  let head := peek16 c
  let fast := t.quick[head >>> (16-t.width)]!
  if fast != 0 then
    advance c (fast &&& 31)
    return fast >>> 5
  for d in [t.width+1:17] do
    let code := head >>> (16-d)
    let base := t.first[d]!
    if base ≤ code && code < base+t.counts[d]! then
      advance c d
      return t.symbols[t.offsets[d]! + code - base]!
  throw dataError

def directTree (count width : Nat) : Read Tree := do
  let mut lens := #[]
  for _ in [0:count] do lens := lens.push (← bits width)
  let t ← makeTree lens
  return t

-- Each length segment starts with its own freshly encoded pretree.
-- RLE 19 predicts a common length from the first previous length of
-- the run, not independently from each old length.
def lengthSegment (lens : Array Nat) (start stop : Nat) : Read (Array Nat) := do
  if start > stop || stop > lens.size then throw dataError
  let pre ← directTree 20 4
  let mut a := lens
  let mut i := start
  for _ in [start:stop] do
    if i == stop then break
    let d ← symbol pre
    let (n, v) ← match d with
      | 17 => pure (4 + (← bits 4), 0)
      | 18 => pure (20 + (← bits 5), 0)
      | 19 => do
        let n := 4 + (← bits 1)
        let delta ← symbol pre
        if delta > 16 then throw dataError
        pure (n, (17 + a[i]! - delta) % 17)
      | delta => pure (1, (17 + a[i]! - delta) % 17)
    if i+n > stop then throw dataError
    for j in [i:i+n] do a := a.set! j v
    i := i+n
  return a

end Seven.CabLzxCodes
