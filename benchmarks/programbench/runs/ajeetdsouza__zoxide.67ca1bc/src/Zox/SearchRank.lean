import Zox.Types
namespace Zox.SearchRank
open Zox.Types

def frecency (now : Nat) (e : Entry) : Float :=
  let age := now - e.time
  e.rank * (if age < 3600 then 4 else if age < 86400 then 2 else if age < 604800 then 0.5 else 0.25)

-- Round the binary64 value itself (not the result of a floating multiplication
-- by 10): an exactly halfway last digit goes to the even tenth.
private def tenths (x : Float) : Nat :=
  let bits := x.toBits.toNat
  let exp := bits / 2^52 % 2048
  let m := bits % 2^52 + (if exp == 0 then 0 else 2^52)
  let d := 2^(1075 - max exp 1)
  let q := 10 * m / d
  let r := (10 * m % d) * 2
  if r < d then q else if r > d then q+1 else q + q%2

def scoreText (x : Float) : String :=
  let raw :=
    if x.isNaN then "NaN"
    else if x < 0 then "0.0"
    else if x.toBits == 0x8000000000000000 then "-0.0"
    else if x >= 9999 then "9999.0"
    else
      let t := tenths x
      toString (t/10) ++ "." ++ toString (t%10)
  String.ofList (List.replicate (6 - raw.length) ' ') ++ raw

private def key (x : Float) : UInt64 :=
  let b := x.toBits
  if b >= 0x8000000000000000 then ~~~b else b ^^^ 0x8000000000000000

private structure Row where
  val : Entry
  k : UInt64
  deriving Inhabited

private abbrev Rows := Array Row

private def row (a : Rows) (i : Nat) : Row := a[i]?.getD default

private def swapRows (a : Rows) (i j : Nat) : Rows :=
  let x := row a i
  let y := row a j
  (a.setIfInBounds i y).setIfInBounds j x

private def median (a : Rows) (x y z : Nat) : Nat :=
  let i := (row a x).k
  let j := (row a y).k
  let k := (row a z).k
  if i < j then
    if j < k then y else if i < k then z else x
  else
    if i < k then x else if j < k then z else y

-- Probe-observable tie order: long, non-monotone databases partition first;
-- short partitions sort stably. Each recursive median samples three eighths.
private def pivotAt (a : Rows) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, x, y, z, _ => median a x y z
  | fuel+1, x, y, z, s =>
    if s < 8 then median a x y z else
    let q := s / 8
    let next := fun i => pivotAt a fuel i (i + q*4) (i + q*7) q
    median a (next x) (next y) (next z)

private def partitionRows (xs : Rows) (pi : Nat) (equals : Bool) : Rows × Nat := Id.run do
  let n := xs.size
  let pivotKey := (row xs pi).k
  let lt := fun (v : Row) => if equals then decide (v.k ≤ pivotKey) else decide (v.k < pivotKey)
  let mut a := swapRows xs 0 pi
  let first := row a 1
  let mut lo := 1
  let mut gap := 1
  for i in [2:n] do
    let v := row a i
    let w := row a lo
    a := (a.setIfInBounds gap w).setIfInBounds lo v
    gap := i
    if lt v then lo := lo+1
  let w := row a lo
  a := (a.setIfInBounds gap w).setIfInBounds lo first
  let pos := if lt first then lo else lo-1
  return (swapRows a 0 pos, pos)

private def smallSort (a : Rows) : List Row :=
  a.toList.mergeSort (fun x y => x.k <= y.k)

private def orderAux : Nat → Rows → Option UInt64 → List Row
  | 0, a, _ => smallSort a
  | fuel+1, a, pred =>
    let n := a.size
    if n <= 32 then smallSort a else
    let s := n/8
    let pi := pivotAt a n.log2 0 (s*4) (s*7) s
    let piv := row a pi
    let same := pred == some piv.k
    let (part, m) := partitionRows a pi same
    let l := part.extract 0 m
    let r := part.extract (m+1) n
    let left := if same then l.toList else orderAux fuel l pred
    let right := orderAux fuel r (if same then none else some piv.k)
    left ++ (piv :: right)

private def direction (a : Rows) : Bool × Bool := Id.run do
  let mut asc := true
  let mut desc := true
  for i in [1:a.size] do
    let x := (row a (i-1)).k
    let y := (row a i).k
    if x <= y then desc := false else asc := false
    if !asc && !desc then break
  return (asc, desc)

def sorted (now : Nat) (db : Db) : Db :=
  let rows := db.map (fun e => Row.mk e (key (frecency now e)))
  let a := rows.toArray
  let (asc, desc) := direction a
  if asc then db else if desc then db.reverse
  else (orderAux (2 * a.size.log2 + 4) a none).map Row.val

end Zox.SearchRank
