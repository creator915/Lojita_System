import LojitaCtx.Posix.Types
import Br.EncodeBits
import Br.EncodeHuffman
import Br.ContextBook
namespace Br.ContextMap

open Br.EncodeBits Br.EncodeHuffman

/-- Factored lookup tables for RFC 7932 §7.1. -/
private def recentClass (n : Nat) : Nat :=
  if n < 32 then (if n == 9 || n == 10 || n == 13 then 4 else 0)
  else if n < 48 then (#[8,12,16,12,12,20,12,16,24,28,12,12,32,12,36,12] : Array Nat)[n-32]!
  else if n < 58 then 44
  else if n < 64 then (#[32,32,24,40,28,12] : Array Nat)[n-58]!
  else if n == 127 then 0
  else if n < 127 then
    let l := n%32
    if l == 0 then 12
    else if l > 26 then (#[24,12,28,12,12] : Array Nat)[l-27]!
    else (if n < 96 then 48 else 56) +
         (if l == 1 || l == 5 || l == 9 || l == 15 || l == 21 then 0 else 4)
  else (if n < 192 then 0 else 2) + n%2

private def olderClass (n : Nat) : Nat :=
  if n < 33 then 0 else if n < 48 then 1 else if n < 58 then 2
  else if n < 65 then 1 else if n < 91 then 2 else if n < 97 then 1
  else if n < 123 then 3 else if n < 127 then 1 else if n < 224 then 0 else 2

private def signedClass (n : Nat) : Nat :=
  if n == 0 then 0 else if n < 16 then 1 else if n < 64 then 2 else if n < 128 then 3
  else if n < 192 then 4 else if n < 240 then 5 else if n < 255 then 6 else 7

private def lut0 := (Array.range 256).map recentClass
private def lut1 := (Array.range 256).map olderClass
private def lut2 := (Array.range 256).map signedClass

def literalContext (mode : Nat) (p1 p2 : UInt8) : Nat :=
  if mode == 0 then p1.toNat % 64 else if mode == 1 then p1.toNat / 4
  else if mode == 2 then lut0[p1.toNat]! ||| lut1[p2.toNat]!
  else (lut2[p1.toNat]! <<< 3) + lut2[p2.toNat]!

private def treeCount (w : Writer) (n : Nat) : Writer :=
  if n ≤ 1 then w.bits 1 0 else
    let k := (n-1).log2
    (w.bits 4 (1 + 2*k)).bits k ((n-1) - (1 <<< k))

private def mtf (cm : Array Nat) (books : Nat) : Array Nat := Id.run do
  let mut order := Array.range books
  let mut out := #[]
  for id in cm do
    let index := order.idxOf id
    out := out.push index
    if index != 0 then
      for j in [0:index] do
        let k := index-j
        order := order.set! k order[k-1]!
      order := order.set! 0 id
  return out

private def longestZeros (a : Array Nat) : Nat := Id.run do
  let mut n := 0
  let mut high := 0
  for x in a do
    n := if x == 0 then n+1 else 0
    high := max high n
  return high

private structure Item where
  sym : Nat
  extra : Nat := 0
  deriving Inhabited

private def flushZeros (a : Array Item) (num top : Nat) : Array Item := Id.run do
  let mut n := num
  let mut a := a
  let limit := (1 <<< (top+1)) - 1
  for _ in [0:num] do
    if n == 0 then break
    let take := min n limit
    let d := take.log2
    a := a.push ⟨d, take - (1 <<< d)⟩
    n := n-take
  return a

/-- Emit NTREES, then (if needed) RLEMAX, the map book, the symbol stream
    with its zero-run suffix bits, and the inverse-MTF flag (§§7.3, 9.2).
    Just NTREES is sent for a one-book context map. -/
def writeMap (w : Writer) (cm : Array Nat) (books : Nat) : Writer := Id.run do
  let mut w := treeCount w books
  if books ≤ 1 then return w
  let ranks := mtf cm books
  let top := min 16 (longestZeros ranks).log2
  w := if top == 0 then w.bits 1 0 else w.bits 5 (1+2*(top-1))
  let mut items := #[]
  let mut n := 0
  for x in ranks do
    if x == 0 then n := n+1
    else
      items := (flushZeros items n top).push ⟨x+top,0⟩
      n := 0
  items := flushZeros items n top
  let counts := items.foldl (fun h t => bump h t.sym) (Array.replicate (books+top) 0)
  let (wb,b) := Br.ContextBook.store w counts
  w := wb
  for t in items do
    w := b.write w t.sym
    if t.sym ≤ top then w := w.bits t.sym t.extra
  return w.bits 1 1

end Br.ContextMap

