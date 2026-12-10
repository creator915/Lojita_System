import LojitaCtx.Posix.Types
import Diffr.Types
namespace Diffr.Numbers
open LojitaCtx.Posix Diffr.Types

private structure Range where
  start : UInt64
  count : UInt64

private def white (x : UInt8) : Bool :=
  x == 32 || x == 9 || x == 10 || x == 12 || x == 13

private def decimal (ds : Bytes) : Option UInt64 := do
  guard (!ds.isEmpty)
  let n ← ds.foldlM (init := 0) fun (acc : Nat) x => do
    guard (48 ≤ x ∧ x ≤ 57)
    let v := acc * 10 + (x.toNat - 48)
    guard (v < UInt64.size)
    pure v
  return n.toUInt64

private def rangeBody (word : Bytes) : Option Range := do
  let (digits, tailBytes) := word.span (· != 44)
  let start ← decimal digits
  match tailBytes with
  | [] => return ⟨start, 1⟩
  | _ :: cs => return ⟨start, ← decimal cs⟩

-- Commit each signed range only at whitespace. The closer needs no suffix check.
private def ranges : Bytes → Bytes → Option Range → Option Range → Option (Range × Range)
  | [], _, _, _ => none
  | x :: xs, revWord, oldR, newR =>
    if x == 64 then do
      guard revWord.isEmpty
      return (← oldR, ← newR)
    else if white x then
      match revWord.reverse with
      | [] => ranges xs [] oldR newR
      | sign :: body => do
        guard newR.isNone
        let r ← rangeBody body
        if sign == 45 then ranges xs [] (some r) none
        else if sign == 43 && oldR.isSome then ranges xs [] oldR (some r)
        else none
    else ranges xs (x :: revWord) oldR newR

private def parseHeader (header : Bytes) : Option (Range × Range) := do
  let 64 :: rest := header | none
  let sep :: words := rest.dropWhile (· == 64) | none
  guard (white sep)
  ranges words [] none none

structure Counter where
  style : NumStyle
  oldLine : UInt64
  newLine : UInt64
  width : Nat
  capacity : Nat
  deriving Inhabited

def init (style : NumStyle) (header : Bytes) : Counter :=
  match parseHeader header with
  | none => ⟨style, 0, 0, 1, 0⟩
  | some (o, n) =>
    let high := max (o.start + o.count) (n.start + n.count)
    let digits := if high == 0 then 0 else (toString high).length
    let w := if style == .fixed then max 3 digits else digits
    let cap := if o.start == 0 || n.start == 0 then w else 2*w + 1
    ⟨style, o.start, n.start, max 1 w, cap⟩

private def spaces (n : Nat) : Bytes := List.replicate n 32

private def field (w : Nat) (n : UInt64) : Bytes :=
  let ds := b (toString n)
  spaces (w - ds.length) ++ ds

private def tab (c : Counter) : Bytes :=
  if c.style == .aligned && c.capacity % 8 != 0 then [9] else []

-- Capacity applies to the raw numeric field, not its color escapes or tab.
private def changed (c : Counter) (body color : Bytes) (next : Counter) :
    Option (Bytes × Counter) :=
  if body.length > c.capacity then none
  else some (paint color (body ++ List.replicate (c.capacity-body.length) 0) ++ tab c, next)

def step (c : Counter) (lineKind : UInt8) (colors : Colors) : Option (Bytes × Counter) :=
  match lineKind with
  | 45 =>
    let gap := if c.newLine == 0 then [] else spaces (c.width + 1)
    changed c (field c.width c.oldLine ++ gap) colors.removed { c with oldLine := c.oldLine + 1 }
  | 43 =>
    let gap := if c.oldLine == 0 then [] else spaces (c.width + 1)
    changed c (gap ++ field c.width c.newLine) colors.added { c with newLine := c.newLine + 1 }
  | 32 =>
    let lhs := if c.oldLine == c.newLine then spaces c.width else field c.width c.oldLine
    let body := lhs ++ [32] ++ field c.width c.newLine
    some (body ++ tab c, { c with oldLine := c.oldLine + 1, newLine := c.newLine + 1 })
  | _ => none

end Diffr.Numbers
