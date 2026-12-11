import Ag.Types
import Ag.AggOrder
namespace Ag.AggData

open Ag.Types Ag.AggOrder

inductive Metric where
  | count (pred? : Option Eval)
  | sum (f : Eval)
  | minimum (f : Eval)
  | maximum (f : Eval)
  | average (f : Eval)
  | percentile (q : Float) (f : Eval)
  | distinct (f : Eval)

abbrev Measures := List (String × Metric)
abbrev KeyColumns := List (String × Eval)

def number? (f : Eval) (r : Row) : Option Float := (f r).toOption.bind V.asFloat?

private def extreme (smaller : Bool) (f : Eval) (rows : List Row) : V := Id.run do
  let m := rows.foldl (init := (none : Option Float)) fun a r =>
    match number? f r, a with
    | none, _ => a
    | some x, none => some x
    | some x, some v => if (if smaller then x < v else x > v) then some x else a
  return (m.map V.num).getD .null

private def distinctCount (f : Eval) (rows : List Row) : Nat :=
  let vs := (rows.filterMap fun r => (f r).toOption).mergeSort (fun a b => cmpV a b != .gt)
  let p := vs.foldl (init := ((none : Option V), 0)) fun (prev, n) v =>
    let same := prev.any (fun u => cmpV v u == .eq)
    (some v, if same then n else n+1)
  p.2

def Metric.value (m : Metric) (rows : List Row) : V :=
  match m with
  | .count none => .int rows.length
  | .count (some pred) => .int (rows.countP fun r =>
      match pred r with | .ok (.bool true) => true | _ => false)
  | .sum f => V.num (rows.foldl (fun s r => s + (number? f r).getD 0) 0)
  | .minimum f => extreme true f rows
  | .maximum f => extreme false f rows
  | .average f =>
    let (s,n) := rows.foldl (init := ((0 : Float), (0 : Nat))) fun acc r =>
      match number? f r with
      | some v => (acc.1 + v, acc.2 + 1)
      | none => acc
    if n == 0 then .null else V.num (s / natFloat n)
  | .percentile q f =>
    let vs := (rows.filterMap (number? f)).mergeSort (fun a b => a ≤ b)
    let rank := if q == q.floor then (vs.length * (floatInt q).toNat + 50) / 100
      else (floatInt ((q / 100 * natFloat vs.length).ceil)).toNat
    let i := rank - 1
    (vs[i]?.map V.num).getD .null
  | .distinct f => .int (distinctCount f rows)

abbrev Group := List V × List Row

/-- Sort keyed records before partitioning. Keys are evaluated once per
    record, and the original order is preserved within each group. -/
private def groups (keys : KeyColumns) (rows : List Row) : List Group :=
  if keys.isEmpty then if rows.isEmpty then [] else [([], rows)] else
  let tagged := rows.map fun r => (keys.map (fun p => evalOrNull p.2 r), r)
  let sorted := tagged.mergeSort (fun a b => leKey a.1 b.1)
  let rev := sorted.foldl (init := ([] : List Group)) fun acc (k,r) =>
    match acc with
    | (prev,rs)::more =>
      if cmpKey prev k == .eq then (prev,r::rs)::more else (k,[r])::acc
    | [] => [(k,[r])]
  rev.reverse.map fun (k,rs) => (k,rs.reverse)

def aggregate (measures : Measures) (keys : KeyColumns) (rows : List Row) : Batch :=
  let kNames := keys.map Prod.fst
  let mNames := measures.map Prod.fst
  let tagged := (groups keys rows).map fun (key,rs) =>
    let r : Row := { fields := kNames.zip key, samples := (rs.headD {}).samples }
    let r := measures.foldl (fun (a : Row) (name,m) => a.put name (Metric.value m rs)) r
    (lookupKey mNames r, key, r)
  let sorted := tagged.mergeSort fun a b =>
    match cmpKey a.1 b.1 with
    | .lt => false
    | .gt => true
    | .eq => leKey a.2.1 b.2.1
  { rows := sorted.map (fun t => t.2.2), cols := some (kNames ++ mNames) }

/-- Raw tables discover columns row-by-row. New names from a single row
    are appended in alphabetical order, not globally sorted at EOF. -/
private def columnNames (rows : List Row) : List String :=
  let revNames := rows.foldl (init := ([] : List String)) fun seen r =>
    let newNames := (r.fields.map Prod.fst).filter (fun k => !seen.contains k)
    (newNames.mergeSort (· ≤ ·)).foldl (fun acc k => if acc.contains k then acc else k::acc) seen
  revNames.reverse

private def cmpSlot : Option V → Option V → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some x, some y => cmpV x y

private structure SortItem where
  key : List V
  slots : List (Option V)
  row : Row

private structure Runs where
  before : List Row := []
  orderedRev : List SortItem := []
  afterRev : List Row := []

def sortedBatch (fs : List Eval) (descending : Bool) (inCols : Option (List String))
    (rows : List Row) : Batch :=
  let cols := match inCols with | some cs => cs | none => columnNames rows
  let runs := rows.foldl (init := ({} : Runs)) fun acc r =>
    -- Failed key evaluation is not a sortable null. Such rows occupy the
    -- two ends of the traversal, which exchange direction on each input.
    -- A successful null, on the other hand, stays in the ordered run.
    let key := fs.mapM fun f => (f r).toOption
    match key with
    | none => ⟨acc.afterRev, acc.orderedRev, r :: acc.before⟩
    | some vs =>
      let item : SortItem := ⟨vs, cols.map r.get?, r⟩
      ⟨acc.afterRev, item :: acc.orderedRev, acc.before⟩
  let sorted := runs.orderedRev.reverse.mergeSort fun a b =>
    match cmpKey a.key b.key with
    | .eq => cmpList cmpSlot a.slots b.slots != .gt
    | .gt => descending
    | .lt => !descending
  { cols := some cols, rows := runs.before ++ sorted.map SortItem.row ++ runs.afterRev.reverse }

end Ag.AggData
