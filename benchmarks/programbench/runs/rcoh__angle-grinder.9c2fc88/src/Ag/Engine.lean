import Ag.Types
import Ag.Query
namespace Ag.Engine
open Ag.Types Ag.Query

def streaming : Step → Bool
  | .tally _ | .batch _ => false
  | .limit n => n ≥ 0
  | _ => true

/-- Update the state of each streaming operator exactly once per row reaching it. -/
def pushRow (r : Row) : List Step → List Step × Except String (Option Row)
  | [] => ([], .ok (some r))
  | op::ops =>
    let (op', res) := match op with
      | .row f => (op, f r)
      | .scan v f => let (v', out) := f v r; (.scan v' f, out)
      | .limit n => (.limit (max 0 (n-1)), .ok (if n > 0 then some r else none))
      | .tally _ | .batch _ => (op,.ok (some r))
    match res with
    | .ok (some r') => let (st,out) := pushRow r' ops; (op'::st,out)
    | o => (op'::ops,o)

def pushMany (st : List Step) (rs : List Row) : List Step × List Row × List String :=
  let (st',out,err) := rs.foldl (fun (steps,out,err) r =>
    match pushRow r steps with
    | (next, .ok (some a)) => (next,a::out,err)
    | (next, .ok none) => (next,out,err)
    | (next, .error m) => (next,out,m::err)) (st,[],[])
  (st',out.reverse,err.reverse)

def headerAfter (hs : List String) (out : List Row) : List String :=
  let keys := out.foldl (fun ks row => row.fields.foldl
    (fun acc (k,_) => if acc.contains k then acc else k :: acc) ks) []
  hs.filter keys.contains ++ (keys.filter (fun k => !hs.contains k)).mergeSort (· ≤ ·)

def countBatch (k : String) (n : Nat) (stamps : Array Nat := #[]) : Batch :=
  let result : Row := {fields := [(k,.int n)], samples := stamps}
  {rows := if n == 0 then [] else [result],cols := some [k]}

def batchPipe (input : Batch) : List Step → Batch
  | [] => input
  | .tally k :: more => batchPipe {(countBatch k input.rows.length (input.rows.getLastD {}).samples) with errors := input.errors} more
  | .batch f :: more =>
    let next := f input.cols input.rows
    batchPipe {next with errors := input.errors ++ next.errors} more
  | .limit n :: more =>
    let rows := if n < 0 then input.rows.drop (input.rows.length-n.natAbs) else input.rows.take n.toNat
    batchPipe {input with rows} more
  | op :: more =>
    let (_,out,errs) := pushMany [op] input.rows
    let hdr := input.cols.map (fun hs => headerAfter hs out)
    let err := if input.cols.isSome then input.errors else input.errors ++ errs
    batchPipe {rows := out, errors := err, cols := hdr} more

structure Flow where
  front : List Step
  back : List Step
  savedRev : List Row := []
  count : Nat := 0
  lastSamples : Array Nat := #[]
  deriving Inhabited

def initFlow (ops : List Step) : Flow := ⟨ops.takeWhile streaming, ops.dropWhile streaming, [],0,#[]⟩

abbrev Frame := String × Array Nat

def consume (plan : Plan) (st : Flow) (lines : List Frame) : Flow × List Row × List String :=
  let rs := lines.filterMap (fun (s,t) => if plan.acceptLine s then some ({raw := s, samples := t} : Row) else none)
  let (front, rows, err) := pushMany st.front rs
  if st.back.isEmpty then ({st with front},rows,err)
  else match st.back with
    | .tally _ :: _ => ({st with front,count := st.count+rows.length, lastSamples :=
          if plan.clockCount == 0 || rows.isEmpty then st.lastSamples else (rows.getLastD {}).samples},[],err)
    | .limit n :: _ => ({st with front,savedRev := (rows.reverse ++ st.savedRev).take n.natAbs},[],err)
    | _ => ({st with front,savedRev := rows.reverse ++ st.savedRev},[],err)

def finish (st : Flow) : Batch :=
  match st.back with
  | .tally k :: rest => batchPipe (countBatch k st.count st.lastSamples) rest
  | _ => batchPipe {rows := st.savedRev.reverse} st.back

def errorLines (ms : List String) := String.join (ms.map ("error: " ++ · ++ "\n"))

end Ag.Engine
