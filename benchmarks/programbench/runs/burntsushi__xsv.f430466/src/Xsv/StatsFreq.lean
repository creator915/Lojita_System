import Xsv.Types
import LojitaCtx.Posix.Types
namespace Xsv.StatsFreq

open Xsv.Types

-- Frequency ties expose hash-table traversal order, not a comparison of CSV
-- values. Model byte-keyed tables explicitly so that the closed command has a
-- valid representative of that order (also at a limit inside a tie).
private structure HashState where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

private def rot (x n : UInt64) := (x <<< n) ||| (x >>> (64 - n))

private def round (s : HashState) : HashState :=
  let a := s.v0 + s.v1
  let b := rot s.v1 13 ^^^ a
  let c := s.v2 + s.v3
  let d := rot s.v3 16 ^^^ c
  let a := rot a 32 + d
  let d := rot d 21 ^^^ a
  let c := c + b
  ⟨a, rot b 17 ^^^ c, rot c 32, d⟩

private def block (s : HashState) (w : UInt64) : HashState :=
  let r := round { s with v3 := s.v3 ^^^ w }
  { r with v0 := r.v0 ^^^ w }

private def payload (last : UInt64) : Field → UInt64 → UInt64 → HashState → HashState
  | [], w, _, s => block s (w ||| last)
  | x :: xs, w, shift, s =>
    let w := w ||| (x.toUInt64 <<< shift)
    if shift == 56 then payload last xs 0 0 (block s w)
    else payload last xs w (shift + 8) s

-- SipHash-1-3 of the length-prefixed bytes. No decoding of the key is involved.
private def fieldHash (seed : UInt64) (key : Field) : UInt64 :=
  let s : HashState := ⟨seed ^^^ 0x736f6d6570736575, 0x646f72616e646f6d,
                        seed ^^^ 0x6c7967656e657261, 0x7465646279746573⟩
  let n := UInt64.ofNat key.length
  let s := payload ((8 + n) <<< 56) key 0 0 (block s n)
  let s := round (round (round { s with v2 := s.v2 ^^^ 255 }))
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

structure Entry where
  h : UInt64
  key : Field
  count : Nat
  deriving Inhabited

abbrev Slots := Array (Option Entry)

structure Table where
  seed : UInt64
  used : Nat := 0
  slots : Slots := #[]
  deriving Inhabited

def fresh (salt fieldIdx : Nat) : Table :=
  {seed := UInt64.ofNat (salt + fieldIdx)}

private def place (arr : Slots) (h : UInt64) (key : Field) : Nat :=
  let sz := arr.size
  let rec probe : Nat → Nat → Nat
    | 0, i => i
    | k+1, i =>
      match arr[i]?.join with
      | none => i
      | some e =>
        if e.h == h && e.key == key then i
        else probe k (if i+1 == sz then 0 else i+1)
  probe sz (h.toNat % sz)

private def grow (ss : Slots) : Slots := Id.run do
  let mut ns := Array.replicate (max 4 (2 * ss.size)) (none : Option Entry)
  for cell in ss do
    if let some e := cell then
      let i := place ns e.h e.key
      ns := ns.set! i (some e)
  return ns

def addCount (t : Table) (v : Field) (n : Nat) : Table := Id.run do
  let h := fieldHash t.seed v
  let i := place t.slots h v
  if let some e := t.slots[i]?.join then
    return {t with slots := t.slots.set! i (some {e with count := e.count + n})}
  let e := some (Entry.mk h v n)
  if t.used + 1 > t.slots.size * 7 / 8 then
    let ss := grow t.slots
    let j := place ss h v
    return {t with used := t.used + 1, slots := ss.set! j e}
  return {t with used := t.used + 1, slots := t.slots.set! i e}

def rows (asc : Bool) (limit : Nat) (label : Field) (t : Table) : Rows :=
  let all := t.slots.toList.filterMap id
  let ordered := all.mergeSort (fun x y => if asc then x.count <= y.count else y.count <= x.count)
  (if limit == 0 then ordered else ordered.take limit).map fun e =>
    [label, if e.key.isEmpty then b "(NULL)" else e.key, b (toString e.count)]

end Xsv.StatsFreq
