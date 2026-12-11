import Xsv.Types
import Xsv.RowNumeric
import Xsv.RowRandom
import LojitaCtx.Posix.Types
namespace Xsv.Rows
open Xsv.Types

private def countRows (a : Args) (d : Data) : Output :=
  if d.err.isEmpty then {out := b (toString (d.body a).length ++ "\n")}
  else fail d.err

private def reverseRows (a : Args) (d : Data) : Output :=
  if d.err.isEmpty then {out := csv (d.pre a ++ (d.body a).reverse)}
  else fail d.err

-- The range uses unsigned machine-word arguments, and is half open.
private def unsigned? (s : String) : Option Nat := do
  let digits := if s.startsWith "+" then (s.drop 1).toString else s
  let n ← digits.toNat?
  if n ≤ 0xffffffffffffffff then some n else none

private def natError (key value : String) : String :=
  "Could not deserialize '" ++ value ++ "' to a non-negative integer for '" ++ key ++ "'."

private def optNat (a : Args) (key : String) : Except String (Option Nat) :=
  if !a.has key then .ok none
  else match unsigned? (a.val key) with
       | some n => .ok (some n)
       | none => .error (natError ("--" ++ key) (a.val key))

private def sliceRows (a : Args) (d : Data) : Output := Id.run do
  let .ok s := optNat a "start" | return fail (natError "--start" (a.val "start"))
  let .ok e := optNat a "end" | return fail (natError "--end" (a.val "end"))
  let .ok l := optNat a "len" | return fail (natError "--len" (a.val "len"))
  let .ok i := optNat a "index" | return fail (natError "--index" (a.val "index"))
  let pre := d.pre a
  if i.isSome && (s.isSome || e.isSome || l.isSome) then
    return fail "--index cannot be used with --start, --end or --len" (csv pre)
  if e.isSome && l.isSome then
    return fail "--end and --len cannot be used at the same time." (csv pre)
  let start := i.getD (s.getD 0)
  if let some «end» := e then
    if «end» < start then
      return fail ("The end of the range (" ++ toString «end» ++ ") must be greater than or\n" ++
                   "equal to the start of the range (" ++ toString start ++ ").") (csv pre)
  let len := if i.isSome then some 1 else e.elim l (fun stop => some (stop-start))
  if len == some 0 then return {out := csv pre}
  let rows := d.body a
  if d.indexed && start >= rows.length && d.err.isEmpty then
    return fail ("invalid record index " ++ toString start ++ " (there are " ++
      toString rows.length ++ " records)") (csv pre)
  let tail := rows.drop start
  let taken := len.elim tail (fun n => tail.take n)
  let out := csv (pre ++ taken)
  if !d.err.isEmpty && len.elim true (fun n => n > tail.length) then return fail d.err out
  return {out}

private def keyCmp {κ : Type} (stop : κ → κ → Bool) (cmp : κ → κ → Ordering) : List κ → List κ → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | x::xs, y::ys =>
    if stop x y then .eq else match cmp x y with
    | .eq => keyCmp stop cmp xs ys
    | other => other

-- Stable insertion scans the sorted prefix from right to left. This also
-- fixes which comparisons are made on short inputs containing NaN.
private def ordered {α : Type} (lt : α → α → Bool) (xs : List α) : List α :=
  if xs.length ≤ 20 then
    (xs.foldl (fun rev x =>
      let (crossed, keep) := rev.span (lt x)
      crossed ++ x :: keep) []).reverse
  else xs.mergeSort (fun x y => !lt y x)

private def byFields {κ : Type} (read : Field → κ) (cmp : κ → κ → Ordering)
    (keys : List Nat) (rev : Bool) (rows : Xsv.Types.Rows) (stop : κ → κ → Bool := fun _ _ => false) : Xsv.Types.Rows :=
  let entries := rows.map fun r => ((project keys r).map read, r)
  let sorted := ordered (fun x y => (keyCmp stop cmp x.1 y.1) == (if rev then .gt else .lt)) entries
  sorted.map Prod.snd

private def sortRows (sel : Selector) (a : Args) (d : Data) : Output := Id.run do
  let keys := if a.has "select" then sel (a.val "select") d.header a.noHead
              else .ok (List.range d.header.length)
  match keys with
  | .error msg => return fail msg
  | .ok ks =>
    let pre := d.pre a
    if !d.err.isEmpty then return fail d.err
    let rev := a.has "reverse"
    let rows := d.body a
    let sorted := if a.has "numeric" then byFields RowNumeric.parse RowNumeric.cmp ks rev rows (fun x y => (x matches .invalid) && (y matches .invalid))
                  else byFields id compare ks rev rows
    return {out := csv (pre ++ sorted)}

-- Partial Fisher-Yates on record numbers; the record payloads are never
-- shuffled/copied. Read the requested positions in sampling order.
private def indexedSample (seed : UInt64) (n k : Nat) (rows : Xsv.Types.Rows) : Xsv.Types.Rows := Id.run do
  let pop := rows.toArray
  let mut perm := (List.range n).toArray
  let mut g := RowRandom.seeded seed
  let mut out := #[]
  for i in [0:min k n] do
    let (offset, g') := RowRandom.uniform g (n-i)
    g := g'
    let j := i + offset
    let a := perm[i]?.getD i
    let b := perm[j]?.getD j
    perm := perm.setIfInBounds j a
    out := out.push (pop[b]?.getD [])
  return out.toList

private def sampleRows (a : Args) (d : Data) : Output := Id.run do
  let arg := a.pos.headD ""
  let some k := unsigned? arg | return fail (natError "<sample-size>" arg)
  let .ok os := optNat a "seed" | return fail (natError "--seed" (a.val "seed"))
  let seed := UInt64.ofNat (os.getD 0)
  let pre := d.pre a
  if !d.err.isEmpty then return fail d.err (csv pre)
  let rows := d.body a
  let picked := if k == 0 then []
    else if d.indexed && k*10 < rows.length then indexedSample seed rows.length k rows
    else RowRandom.reservoir seed k rows
  return {out := csv (pre ++ picked)}

def run (sel : Selector) (a : Args) (d : Data) : Output :=
  match a.cmd with
  | "count" => countRows a d
  | "slice" => sliceRows a d
  | "sample" => sampleRows a d
  | "sort" => sortRows sel a d
  | "reverse" => reverseRows a d
  | _ => fail ("Unknown row command: " ++ a.cmd)

end Xsv.Rows
