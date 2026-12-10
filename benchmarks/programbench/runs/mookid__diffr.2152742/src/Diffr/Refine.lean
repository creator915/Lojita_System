import LojitaCtx.Posix.Types
import Std.Data.HashMap.Basic
import Diffr.Types
import Diffr.Tokens
namespace Diffr.Refine
open LojitaCtx.Posix Diffr.Types

-- A physical line may lack its last LF. When present it stays outside SGR.
def paintEnd (style xs : Bytes) : Bytes :=
  if xs.getLast? == some 10 then paint style xs.dropLast ++ [10]
  else paint style xs

private def redBg : Bytes := b "\x1b[41m"

private structure Interned where
  table : Std.HashMap Bytes Nat := {}
  ids : Array Nat := #[]

private def encode (lines : List Tokens.Line) (initial : Std.HashMap Bytes Nat) : Interned := Id.run do
  let mut s : Interned := ⟨initial, #[]⟩
  for line in lines do
    for w in line.words do
      match s.table.get? w with
      | some n => s := {s with ids := s.ids.push n}
      | none =>
        let n := s.table.size
        s := ⟨s.table.insert w n, s.ids.push n⟩
  return s

private structure Runs where
  index : Nat
  color : Bool := false
  revPieces : List Bytes := []
  revRuns : List (Bool × Bytes) := []

private def Runs.close (r : Runs) : List (Bool × Bytes) :=
  if r.revPieces.isEmpty then r.revRuns else (r.color, r.revPieces.reverse.flatten) :: r.revRuns

private def addWord (mask : Array Bool) (r : Runs) (w : Bytes) : Runs :=
  let color := mask[r.index]?.getD false
  if color == r.color then {r with index := r.index+1, revPieces := w :: r.revPieces}
  else ⟨r.index+1, color, [w], r.close⟩

private def showRuns (base unique : Bytes) (rs : List (Bool × Bytes)) : Bytes :=
  (go rs []).reverse.flatten
where
  go : List (Bool × Bytes) → List Bytes → List Bytes
    | [], acc => acc
    | (c, s) :: tl, acc =>
      let nextLF := match tl with | [(_, [10])] => true | _ => false
      let style := if nextLF && s.all Tokens.asciiWhite then redBg else if c then base else unique
      go tl ((if tl.isEmpty then paintEnd style s else paint style s) :: acc)

private def showSide (base unique : Bytes) (sign : UInt8) (mask : Array Bool)
    (lines : List Tokens.Line) : List Bytes := Id.run do
  let mut idx := 0
  let mut rev := []
  for line in lines do
    let margin := paint base (sign :: line.indent)
    match line.blank with
    | some bs => rev := (if bs.isEmpty then margin else margin ++ paintEnd redBg bs) :: rev
    | none =>
      let r := line.words.foldl (addWord mask) {index := idx}
      idx := r.index
      rev := (margin ++ showRuns base unique r.close.reverse) :: rev
  return rev.reverse

abbrev Sequence := Array Nat → Array Nat → Nat → Array Nat
abbrev Project := Array Nat → Array Nat → Array Bool

structure Prepared where
  left : List Tokens.Line
  right : List Tokens.Line
  xs : Array Nat
  ys : Array Nat

def prepare (old new : List Bytes) : Prepared :=
  let left := old.map Tokens.line
  let right := new.map Tokens.line
  let x := encode left {}
  let y := encode right x.table
  ⟨left, right, x.ids, y.ids⟩

def draw (colors : Colors) (p : Prepared) (oldMask newMask : Array Bool) : List Bytes × List Bytes :=
  (showSide colors.removed colors.refineRemoved 45 oldMask p.left,
   showSide colors.added colors.refineAdded 43 newMask p.right)

def render (choose : Sequence) (project : Project) (colors : Colors) (threshold : Nat)
    (old new : List Bytes) : List Bytes × List Bytes :=
  let p := prepare old new
  let common := choose p.xs p.ys threshold
  draw colors p (project p.xs common) (project p.ys common)

end Diffr.Refine
