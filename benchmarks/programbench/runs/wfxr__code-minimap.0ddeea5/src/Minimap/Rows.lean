import Minimap.Types
namespace Minimap.Rows
open Minimap.Types

/-- Saturating truncation of a scaled line index. Comparing successive
    indices, rather than outputting their difference many times, is essential:
    enlarging vertically does not synthesize extra source lines. -/
def bucket (factor : Float) (lineNo : Nat) : Nat :=
  let x := lineNo.toFloat * factor
  if x > 0.0 then
    if x >= 18446744073709551616.0 then 18446744073709551615
    else x.toUInt64.toNat
  else 0

def hull : Span → Span → Span
  | none, b => b
  | a, none => a
  | some (a,b), some (x,y) => some (min a x, max b y)

/-- Carry between input chunks. A row with no ink can still be occupied by
    blank source lines, hence occupied and current are distinct fields. -/
structure Group where
  lineNo : Nat := 0
  key : Nat := 0
  ready : Array Span := #[]
  current : Span := none
  occupied : Bool := false
  deriving Inhabited

def Group.add (factor : Float) (g : Group) (line : Span) : Group :=
  let nextLine := g.lineNo + 1
  let key := bucket factor nextLine
  let cur := hull g.current line
  if key == g.key then {g with lineNo := nextLine, current := cur, occupied := true}
  else {lineNo := nextLine, key, ready := g.ready.push cur}

def Group.take (g : Group) (finish : Bool) : Array Span × Group :=
  let rs := if finish && g.occupied then g.ready.push g.current else g.ready
  let n := if finish then rs.size else rs.size - rs.size % 4
  let keep := {g with ready := rs.extract n rs.size}
  (rs.extract 0 n, if finish then {keep with current := none, occupied := false} else keep)

/-- After flushing a non-final batch, less than one braille block is retained. -/
theorem Group.take_remainder (g : Group) : (g.take false).2.ready.size < 4 := by
  simp [Group.take]
  omega

end Minimap.Rows
