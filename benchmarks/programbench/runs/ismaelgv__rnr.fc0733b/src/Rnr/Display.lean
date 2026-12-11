import Rnr.Types
namespace Rnr.Display

open Rnr.Types

def paths (op : Op) : String × String := (op.source, op.target)

private def paint (enabled : Bool) (sgr s : String) : String :=
  if enabled && !s.isEmpty then "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m" else s

private def pathPanic (site : String) : String :=
  "\nthread 'main' (7) panicked at src/output.rs:" ++ site ++ ":\n" ++
  "called `Option::unwrap()` on a `None` value\n" ++
  "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

-- Rust's Path::parent strips trailing separators and current-dir components,
-- but preserves their spelling in the *interior* of the resulting parent.
private def pathParts (path parentSite nameSite : String) : Except String (String × String) :=
  let skip := fun (s : String) => s.isEmpty || s == "."
  let absolute := path.startsWith "/"
  match ((path.splitOn "/").reverse.dropWhile skip) with
  | [] =>
    .error (pathPanic (if absolute || path.isEmpty then parentSite else nameSite))
  | name :: parents =>
    if name == ".." then .error (pathPanic nameSite)
    else
      let dir := match parents.dropWhile skip with
        | [] => if absolute then "/" else if path.startsWith "./" then "." else ""
        | p :: ps => "/".intercalate ((p :: ps).reverse)
      .ok (if dir.isEmpty then "" else dir ++ "/", name)

private def lengthRows (a b : Array Char) : Array (Array Nat) := Id.run do
  let mut prev := Array.replicate (b.size + 1) 0
  let mut rows := #[prev]
  for x in a do
    let mut j := 0
    let mut row := #[0]
    for y in b do
      let v := if x == y then (prev[j]?).getD 0 + 1
        else max ((prev[j+1]?).getD 0) ((row[j]?).getD 0)
      row := row.push v
      j := j + 1
    rows := rows.push row
    prev := row
  return rows

-- Recover the common character sequence by walking backwards. On a tie
-- discard from the source. At the first target column the observed
-- comparison uses the preceding row's final value, not a zero sentinel.
private def commonAux (a b : Array Char) (rows : Array (Array Nat))
    (i j : Nat) (acc : List Char) : List Char :=
  match i, j with
  | n+1, m+1 =>
    let x := (a[n]?).getD '\x00'
    let y := (b[m]?).getD '\x00'
    if x == y then commonAux a b rows n m (x :: acc)
    else
      let upper := (rows[n]?).getD #[]
      let up := (upper[m+1]?).getD 0
      let left := if m == 0 then (upper[b.size]?).getD 0
        else (((rows[n+1]?).getD #[])[m]?).getD 0
      if up >= left then commonAux a b rows n (m+1) acc
      else commonAux a b rows (n+1) m acc
  | _, _ => acc
termination_by i + j
decreasing_by all_goals omega

private def addChunk (sgr : String) (cs : List Char) (out : List String) : List String :=
  if cs.isEmpty then out else paint true sgr (String.ofList cs) :: out

-- Align the chosen characters at their first remaining occurrence in each
-- string. Source-only deletions end a green run even with no red text.
private def colorChunks (src tgt : List Char) (common revGreen : List Char)
    (out : List String) : String :=
  match common with
  | [] =>
    let out := addChunk "32" revGreen.reverse out
    let out := addChunk "1;31" tgt out
    "".intercalate out.reverse
  | c :: cs =>
    let skip := fun x => x != c
    let ins := tgt.takeWhile skip
    let boundary := !ins.isEmpty || src.head? != some c
    let (revGreen, out) :=
      if boundary then ([], addChunk "1;31" ins (addChunk "32" revGreen.reverse out))
      else (revGreen, out)
    colorChunks ((src.dropWhile skip).drop 1) ((tgt.dropWhile skip).drop 1)
      cs (c :: revGreen) out

private def diffName (src tgt : String) : String :=
  if src == tgt then paint true "32" tgt else
    let xs := src.toList
    let ys := tgt.toList
    let a := xs.toArray
    let b := ys.toArray
    let common := commonAux a b (lengthRows a b) a.size b.size []
    colorChunks xs ys common [] []

def line (color : Bool) (op : Op) : Except String String := do
  let (sd, sn) ← pathParts op.source "120:49" "121:50"
  let (td, tn) ← pathParts op.target "122:49" "123:50"
  let before := paint color "38;5;8" sd ++ paint color "38;5;8" sn
  let after := paint color "32" td ++ (if color then diffName sn tn else tn)
  return before ++ " -> " ++ after ++ "\n"

def backup (color : Bool) (source target : String) : String :=
  paint color "1" "Info: " ++ " Backup created - " ++
    paint color "38;5;8" (source ++ " -> " ++ target) ++ "\n"

end Rnr.Display
