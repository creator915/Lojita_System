import Ztool.Types
import Ztool.HuffBits
import Ztool.HuffTree
import Ztool.HuffFse

namespace Ztool.HuffEnc
open Ztool.Types Ztool.HuffBits Ztool.HuffTree

private def stream (lits : Data) (b : Book) (first stop : Nat) : Data := Id.run do
  let mut w : Writer := { bytes := Array.emptyWithCapacity (stop - first + 1) }
  for back in [:stop-first] do
    let sym := lits[stop - (back+1)]!.toNat
    let word := b.words[sym]!
    w := put w word.bits word.len
  return close w

private def candidate (literals : Data) : Option Data := Id.run do
  let n := literals.size
  if n < 2 || n > 131072 then return none
  let some b := book literals | return none
  -- Size format 0 carries one stream; larger sizes require four streams.
  let (fmt, width, hlen) :=
    if n < 1024 then (0, 10, 3) else if n < 16384 then (2, 14, 4) else (3, 18, 5)
  let jumps := if fmt == 0 then 0 else 6
  let lowerBound := hlen + jumps + b.cost / 8 + 1
  if lowerBound + 2 >= n then return none
  let some desc := HuffFse.describe b.weights | return none
  if lowerBound + desc.size >= n then return none
  let mut payload := desc
  if fmt == 0 then
    payload := payload ++ stream literals b 0 n
  else
    let q := (n + 3) / 4
    let s1 := stream literals b 0 q
    let s2 := stream literals b q (2*q)
    let s3 := stream literals b (2*q) (3*q)
    let s4 := stream literals b (3*q) n
    if max s1.size (max s2.size s3.size) >= 65536 then return none
    payload := payload ++ leBytes s1.size 2 ++ leBytes s2.size 2 ++ leBytes s3.size 2
    payload := payload ++ s1 ++ s2 ++ s3 ++ s4
  if payload.size >= (1 <<< width) then return none
  let header := 2 ||| (fmt <<< 2) ||| (n <<< 4) ||| (payload.size <<< (4 + width))
  return some (leBytes header hlen ++ payload)

/-- A complete self-contained compressed literals section, without an outer
block header or sequences section. A success is smaller even than the bare
input bytes, without credit for replacing a raw-literals header. -/
def sectionBytes (literals : Data) : Option Data :=
  match candidate literals with
  | some sectionData => if sectionData.size < literals.size then some sectionData else none
  | none => none

theorem sectionBytes_gain {literals out : Data} (h : sectionBytes literals = some out) :
    out.size < literals.size := by
  unfold sectionBytes at h
  split at h
  · split at h
    · cases h
      assumption
    · contradiction
  · contradiction

theorem sectionBytes_outsideBlock {literals : Data}
    (h : literals.size < 2 ∨ 131072 < literals.size) : sectionBytes literals = none := by
  rcases h with h | h <;> simp [sectionBytes, candidate, h, Id.run] <;> rfl

end Ztool.HuffEnc
