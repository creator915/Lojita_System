import Ag.Types
import Ag.RenderValue
import Ag.RenderFormat
namespace Ag.Render

open Ag.Types Ag.RenderValue Ag.RenderFormat

def checkFormat (fmt : String) : Option String :=
  match parse fmt with
  | .error msg => some msg
  | .ok _ => none

private abbrev Widths := List (String × Nat)
private abbrev Strings := List (String × String)

structure StreamState where
  mode : Mode
  widths : List (String × Nat) := []
  deriving Inhabited

/- Compile the mode (including custom templates) once. -/
def initStream (fmt : String) : Except String StreamState := do
  return { mode := ← parse fmt }

private def margin := 8

private def spaces (n : Nat) := pad ' ' n

private def rightPad (s : String) (n : Nat) := s ++ spaces (n - s.length)

private def endSpace (c : Char) :=
  let n := c.toNat
  n == 32 || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

private def trimEnd (s : String) := (s.dropEndWhile endSpace).toString

private def streamWidths (old : Widths) (sorted : Strings) : Widths :=
  let updated := old.map fun (k, w) =>
    let need := (sorted.lookup k).map String.utf8ByteSize |>.getD 0
    (k, if w < need then need + margin else w)
  let fresh := sorted.filterMap fun (k, s) =>
    if (old.lookup k).isSome then none
    else some (k, max k.utf8ByteSize s.utf8ByteSize + margin)
  updated ++ fresh

private def legacyLine (old : Widths) (r : Row) : Widths × String :=
  let ss := sortedPairs (entries .text r.fields)
  let widths := streamWidths old ss
  if widths.isEmpty then (widths, trimEnd r.raw)
  else
    let s := widths.foldl (init := "") fun out (k, w) =>
      let fieldWidth := k.utf8ByteSize + 3 + w
      match ss.lookup k with
      | some s => out ++ rightPad ("[" ++ k ++ "=" ++ s ++ "]") fieldWidth
      | none => if out.isEmpty then "" else out ++ spaces fieldWidth
    (widths, trimEnd s)

private def logLine (r : Row) : String :=
  String.intercalate " " ((sortedPairs (entries .text r.fields)).map fun (k,v) => k ++ "=" ++ v)

/- Render exactly one streaming record. The result already ends in newline. -/
def renderRow (st : StreamState) (r : Row) : StreamState × String :=
  match st.mode with
  | .legacy =>
    let (w, s) := legacyLine st.widths r
    ({st with widths := w}, s ++ "\n")
  | .json => (st, jsonObject (sortedPairs (entries .rowJson r.fields)) ++ "\n")
  | .logfmt => (st, logLine r ++ "\n")
  | .custom p => (st, line p r ++ "\n")

private def writeRow (acc : StreamState × String) (r : Row) : StreamState × String :=
  let (next, s) := renderRow acc.1 r
  (next, acc.2 ++ s)

/- The same renderer works on any partition into chunks. Width history
   resides in the state, not in the chunk's accumulated text. -/
def renderChunk (st : StreamState) (rows : List Row) : StreamState × String :=
  rows.foldl writeRow (st, "")

private theorem foldPrefix (rows : List Row) (st : StreamState) (pre s : String) :
    rows.foldl writeRow (st, pre ++ s) =
      (let next := rows.foldl writeRow (st, s); (next.1, pre ++ next.2)) := by
  induction rows generalizing st s with
  | nil => rfl
  | cons r rs ih =>
    cases eqn : renderRow st r with
    | mk n t =>
      simp only [List.foldl_cons, writeRow, eqn, String.append_assoc]
      exact ih n (s ++ t)

theorem renderChunk_append (st : StreamState) (xs ys : List Row) :
    renderChunk st (xs ++ ys) =
      (let first := renderChunk st xs
       let next := renderChunk first.1 ys
       (next.1, first.2 ++ next.2)) := by
  simp only [renderChunk, List.foldl_append]
  cases eqn : xs.foldl writeRow (st, "") with
  | mk n t => simpa only [String.append_empty] using foldPrefix ys n t ""

private def tableWidths (cols : List String) (rows : List Strings) : Widths :=
  cols.map fun k =>
    let w := rows.foldl (init := none) fun w ss =>
      match ss.lookup k with
      | none => w
      | some s =>
        let need := max k.utf8ByteSize s.utf8ByteSize
        some (match w with
          | none => need + margin
          | some saved => if saved ≤ need then need + margin else saved)
    (k, w.getD (k.utf8ByteSize + margin))

private def tableLine (widths : Widths) (f : String → String) :=
  let s := String.join (widths.map fun (k,w) => rightPad (f k) w)
  trimEnd ((s.dropWhile endSpace).toString) ++ "\n"

private def legacyTable (cols : List String) (rows : List Row) : String :=
  if rows.isEmpty then "No data\n"
  else
    let ss := rows.map (fun r => entries .text r.fields)
    let widths := tableWidths cols ss
    let header := tableLine widths id
    let rule := pad '-' ((widths.map Prod.snd).sum)
    let body := ss.map fun fs => tableLine widths (fun k => (fs.lookup k).getD "None")
    header ++ rule ++ "\n" ++ String.join body

private def jsonTable (cols : List String) (rows : List Row) : String :=
  let objects := rows.map fun r => jsonObject (cols.map fun k =>
    (k, value .tableJson ((r.get? k).getD .null)))
  "[" ++ String.intercalate "," objects ++ "]\n"

private def logTable (cols : List String) (rows : List Row) : String :=
  let keys := cols.mergeSort (· ≤ ·)
  String.join (rows.map fun r =>
    String.intercalate " " (keys.map fun k => k ++ "=" ++ value .text ((r.get? k).getD .null)) ++ "\n")

def render (fmt : String) (cols : Option (List String)) (rows : List Row) : String :=
  match initStream fmt with
  | .error _ => ""
  | .ok st => match cols, st.mode with
    | some ks, .legacy => legacyTable ks rows
    | some ks, .json => jsonTable ks rows
    | some ks, .logfmt => logTable ks rows
    | _, _ => (renderChunk st rows).2

end Ag.Render
