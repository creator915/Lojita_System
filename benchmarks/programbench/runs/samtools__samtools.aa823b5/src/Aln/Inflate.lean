import LojitaCtx.Posix.Types
import Aln.Core
namespace Aln.Inflate
open LojitaCtx.Posix
open Aln.Core

private abbrev Buf := Array UInt8
private abbrev Lens := Array Nat

private def byte (a : Buf) (i : Nat) := (a[i]?.getD 0).toNat

-- Lookahead is zero-padded; check actual consumption before emitting.
private def bits (a : Buf) (p n : Nat) :=
  let i := p / 8
  let v := byte a i + 256 * byte a (i+1) + 65536 * byte a (i+2)
  (v >>> (p%8)) &&& ((1 <<< n) - 1)

private structure Tree where
  counts : Lens
  syms : Lens

-- Canonical order: increasing code length, then increasing symbol.
private def tree (lens : Lens) : Tree := Id.run do
  let mut counts := #[0]
  let mut syms := #[]
  let mut room := 1
  for w in [1:16] do
    let start := syms.size
    for i in [0:lens.size] do
      if lens[i]?.getD 0 == w then syms := syms.push i
    let n := syms.size - start
    if n > room*2 then return ⟨#[], #[]⟩
    room := room*2 - n
    counts := counts.push n
  return ⟨counts, syms⟩

private def readSym (a : Buf) (p : Nat) (t : Tree) : Option (Nat × Nat) := Id.run do
  let v := bits a p 15
  let mut rank := 0
  let mut base := 0
  for w in [1:t.counts.size] do
    rank := rank*2 + ((v >>> (w-1)) &&& 1)
    let n := t.counts[w]?.getD 0
    if rank < n then
      if p+w > a.size*8 then return none
      return some (t.syms[base+rank]?.getD 999, p+w)
    rank := rank - n
    base := base+n
  return none

private def fixed : Tree × Tree :=
  (tree ((Array.replicate 144 8) ++ Array.replicate 112 9 ++
    Array.replicate 24 7 ++ Array.replicate 8 8), tree (Array.replicate 32 5))

private def dynamic (a : Buf) (start : Nat) : Option (Tree × Tree × Nat) := do
  let nl := bits a start 5 + 257
  let nd := bits a (start+5) 5 + 1
  let nc := bits a (start+10) 4 + 4
  guard (nl <= 286)
  let order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
  let mut p := start+14
  let mut cl := Array.replicate 19 0
  for i in [0:nc] do
    cl := cl.setIfInBounds (order[i]?.getD 0) (bits a p 3)
    p := p+3
  let ct := tree cl
  let mut ls : Lens := #[]
  for _ in [0:nl+nd] do
    if ls.size >= nl+nd then break
    let (s,q) ← readSym a p ct
    p := q
    if s < 16 then ls := ls.push s
    else
      guard (s != 16 || !ls.isEmpty)
      let w := if s == 16 then 2 else if s == 17 then 3 else 7
      let n := bits a p w + (if s == 18 then 11 else 3)
      let val := if s == 16 then ls.back?.getD 0 else 0
      p := p+w
      for _ in [0:n] do ls := ls.push val
  guard (ls.size == nl+nd && ls[256]?.getD 0 != 0 && p <= a.size*8)
  return (tree (ls.extract 0 nl), tree (ls.extract nl ls.size), p)

-- Length and distance codes come in groups of 4 and 2 respectively.
private def expand (a : Buf) (p x group offset : Nat) : Nat × Nat :=
  let w := x / group - 1
  let hi := if w == 0 then x else (group + x%group) <<< w
  (offset + hi + bits a p w, p+w)

private def limit : Nat := 32 * 1024 * 1024

-- A missing next position signals failure, retaining the complete prefix.
private def compressed (a : Buf) (start floor : Nat) (lit dist : Tree)
    (acc : Buf) : Buf × Option Nat := Id.run do
  let mut out := acc
  let mut p := start
  for _ in [start:a.size*8] do
    let some (s,q) := readSym a p lit | return (out, none)
    p := q
    if s == 256 then return (out, some p)
    if s > 285 || out.size >= limit then return (out, none)
    if s < 256 then out := out.push (UInt8.ofNat s)
    else
      let (len,r) := if s == 285 then (258,p) else expand a p (s-257) 4 3
      let some (d,k) := readSym a r dist | return (out, none)
      if d >= 30 then return (out, none)
      let (back,z) := expand a k d 2 1
      if z > a.size*8 || back > out.size-floor || out.size+len > limit then
        return (out, none)
      p := z
      -- Re-index after every push for overlapping matches.
      for _ in [0:len] do out := out.push (out[out.size-back]?.getD 0)
  return (out, none)

private def block (a : Buf) (start floor : Nat) (acc : Buf) : Buf × Option Nat := Id.run do
  let t := bits a (start+1) 2
  let p := start+3
  if t == 0 then
    let i := (p+7)/8
    let n := bits a (i*8) 16
    if i+4 > a.size || n + bits a ((i+2)*8) 16 != 65535 then return (acc, none)
    let stop := min (min (i+4+n) a.size) (i+4+(limit-acc.size))
    let mut out := acc
    for j in [i+4:stop] do out := out.push (a[j]?.getD 0)
    return (out, if stop == i+4+n then some (stop*8) else none)
  if t == 1 then return compressed a p floor fixed.1 fixed.2 acc
  if t == 2 then
    let some (l,d,q) := dynamic a p | return (acc, none)
    return compressed a q floor l d acc
  return (acc, none)

private def header (a : Buf) (i : Nat) : Option Nat := do
  guard (i+10 <= a.size && byte a i == 31 && byte a (i+1) == 139 && byte a (i+2) == 8)
  let flags := byte a (i+3)
  guard (flags < 32)
  let mut j := i+10
  if bit flags 4 then j := j+2+bits a (j*8) 16
  for f in [8,16] do
    if bit flags f then
      for k in [j:a.size] do
        j := k+1
        if byte a k == 0 then break
  if bit flags 2 then j := j+2
  guard (j < a.size)
  return j*8

-- Non-gzip input passes through. Ignore trailer checksums and retain
-- complete tokens on truncation. Bound total expansion to 32 MiB.
def gunzip (bs : Bytes) : Bytes := Id.run do
  let 31 :: 139 :: _ := bs | return bs
  let a := bs.toArray
  let mut out : Buf := #[]
  let mut i := 0
  for _ in [0:a.size] do
    let some start := header a i | break
    let floor := out.size
    let mut p := start
    for _ in [start:a.size*8] do
      let last := bits a p 1
      let (next,q) := block a p floor out
      out := next
      let some pos := q | return out.toList
      p := pos
      if last == 1 then break
    i := (p+7)/8 + 8
    if i >= a.size || out.size >= limit then break
  return out.toList

end Aln.Inflate
