import Ag.Types
import Ag.AggDate
namespace Ag.AggOrder

open Ag.Types

/-- Scalar comparison and lexicographic comparison of nested aggregate keys
    are kept separate from expression evaluation: sorting never reports a
    missing-field error, and a string key stays a string. -/
private def rank : V → Nat
  | .null => 0
  | .bool _ => 1
  | .int _ | .flt _ => 2
  | .str _ => 3
  | .arr _ => 4
  | .obj _ => 5
  | .date _ => 6
  | .dur _ => 7

private def cmpFloat (x y : Float) : Ordering :=
  if x < y then .lt else if x > y then .gt else if x.isNaN then
    if y.isNaN then .eq else .lt
  else if y.isNaN then .gt else .eq

/-- Do not round the integer before comparison: above 2^53, two different
    integers can round to the same float and would otherwise split or merge
    groups depending on which key was encountered first. -/
private def cmpIntFloat (x : Int) (y : Float) : Ordering :=
  if y.isNaN then .gt else if !y.isFinite then (if y > 0 then .lt else .gt)
  else
    let bottom := y.floor
    match compare x (floatInt bottom) with
    | .eq => if bottom == y then .eq else .lt
    | c => c

private def cmpDate (x y : String) : Ordering :=
  if x == y then .eq else
  match AggDate.readStamp x, AggDate.readStamp y with
  | some a, some b => compare a b
  | none, none => compare x y
  | none, some _ => .lt
  | some _, none => .gt

def cmpList {α} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | x::xs, y::ys =>
    match cmp x y with
    | .eq => cmpList cmp xs ys
    | c => c

private def byName (fs : Fields) := fs.mergeSort (fun x y => x.1 ≤ y.1)

mutual
  private def depth : V → Nat
    | .arr xs => 1 + arrayDepth xs
    | .obj xs => 1 + objDepth xs
    | _ => 1
  private def arrayDepth : List V → Nat
    | [] => 0
    | x::xs => max (depth x) (arrayDepth xs)
  private def objDepth : Fields → Nat
    | [] => 0
    | (_, x)::xs => max (depth x) (objDepth xs)
end

private def cmpAt : Nat → V → V → Ordering
  | 0, _, _ => .eq
  | _+1, .null, .null => .eq
  | _+1, .bool x, .bool y => compare x y
  | _+1, .int x, .int y => compare x y
  | _+1, .int x, .flt y => cmpIntFloat x y
  | _+1, .flt x, .int y => (cmpIntFloat y x).swap
  | _+1, .flt x, .flt y => cmpFloat x y
  | _+1, .str x, .str y => compare x y
  | _+1, .date x, .date y => cmpDate x y
  | _+1, .dur x, .dur y => compare x y
  | n+1, .arr xs, .arr ys => cmpList (cmpAt n) xs ys
  | n+1, .obj xs, .obj ys => cmpList (fun a b =>
      match compare a.1 b.1 with
      | .eq => cmpAt n a.2 b.2
      | c => c) (byName xs) (byName ys)
  | _+1, x, y => compare (rank x) (rank y)

def cmpV (a b : V) : Ordering := cmpAt (depth a) a b
def cmpKey := cmpList cmpV
def leKey (a b : List V) := cmpKey a b != .gt

def evalOrNull (f : Eval) (r : Row) : V :=
  match f r with | .ok v => v | .error _ => .null

def lookupKey (cols : List String) (r : Row) : List V :=
  cols.map fun c => (r.get? c).getD .null

end Ag.AggOrder
