import Rhit.Types
namespace Rhit.TableLayout

open Rhit.Types

inductive Align | left | center | right
  deriving Inhabited

inductive Ink | plain | caption | border | head | selected
  deriving Inhabited

inductive Fit | fixed | label | days | softHeader
  deriving BEq, Inhabited

structure Column where
  title : String
  body : Align := .right
  head : Align := .center
  ink : Ink := .plain
  fit : Fit := .fixed
  deriving Inhabited

private def esc := String.singleton (Char.ofNat 27) ++ "["

private def paint (c : Config) (ink : Ink) (s : String) : String :=
  if !(c.colored || c.color == "yes") then s else
  match ink with
  | .plain => s
  | .caption => esc ++ "38;5;178m" ++ s ++ esc ++ "39m"
  | .border => esc ++ "38;5;239m" ++ s ++ esc ++ "39m"
  | .head => esc ++ "38;5;11m" ++ esc ++ "1m" ++ s ++ esc ++ "0m"
  | .selected => esc ++ "38;5;204m" ++ s ++ esc ++ "39m"

private def copies (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

-- Count columns before adding SGR. In particular a spark block is one column,
-- not the number of bytes in its UTF-8 encoding.
private def charColumns (c : Char) : Nat :=
  let x := c.toNat
  if (x >= 0x300 && x <= 0x36f) || (x >= 0xfe00 && x <= 0xfe0f) || x == 0x200d then 0
  else if (x >= 0x1100 && x <= 0x115f) || (x >= 0x2e80 && x < 0xa4d0) ||
      (x >= 0xac00 && x <= 0xd7a3) || (x >= 0xf900 && x <= 0xfaff) ||
      (x >= 0xff01 && x <= 0xff60) || (x >= 0x1f300 && x <= 0x1faff) ||
      (x >= 0x20000 && x <= 0x3fffd) then 2 else 1

private def columns (s : String) : Nat :=
  s.toList.foldl (fun n ch => n + charColumns ch) 0

private def lineWidth (s : String) : Nat :=
  (s.splitOn "\n").foldl (fun w line => max w (columns line)) 0

private structure Chunks where
  doneRev : List String := []
  charsRev : List Char := []
  used : Nat := 0

private def hardSplit (w : Nat) (s : String) : List String :=
  if columns s <= w then [s] else
  let st := s.toList.foldl (init := ({} : Chunks)) fun acc ch =>
    let len := charColumns ch
    if acc.used + len > w && !acc.charsRev.isEmpty then
      {doneRev := String.ofList acc.charsRev.reverse :: acc.doneRev, charsRev := [ch], used := len}
    else {acc with charsRev := ch :: acc.charsRev, used := acc.used + len}
  (String.ofList st.charsRev.reverse :: st.doneRev).reverse

private def wordPieces (s : String) : List String :=
  ((s.splitOn " ").intersperse " ").filter (fun t => !t.isEmpty)

private structure Packed where
  doneRev : List (List String) := []
  piecesRev : List String := []
  used : Nat := 0

private def packLines (w : Nat) (tokens : List String) : List (List String) :=
  let st := (tokens.flatMap (hardSplit (max 1 w))).foldl (init := ({} : Packed)) fun acc s =>
    let len := columns s
    if acc.used + len > w && !acc.piecesRev.isEmpty then
      let prior := acc.piecesRev.reverse :: acc.doneRev
      if s == " " then {doneRev := prior}
      else {doneRev := prior, piecesRev := [s], used := len}
    else {acc with piecesRev := s :: acc.piecesRev, used := acc.used + len}
  if st.piecesRev.isEmpty && !st.doneRev.isEmpty then st.doneRev.reverse
  else (st.piecesRev.reverse :: st.doneRev).reverse

def titleLine (c : Config) (pieces : List String) : String :=
  let lines := if columns (String.join pieces) <= c.width then [pieces]
    else packLines (max 1 c.width) (pieces.flatMap wordPieces)
  String.join (lines.map fun line => String.join (line.map (paint c .caption)) ++ "\n")

private def wrapped (w : Nat) (s : String) : List String :=
  (s.splitOn "\n").flatMap fun line =>
    if columns line <= w then [line]
    else (packLines w (wordPieces line)).map String.join

private def padded (c : Config) (w : Nat) (align : Align) (ink : Ink) (s : String) : String :=
  let d := w - columns s
  let l := match align with
    | .left => 0
    | .right => d
    | .center => d / 2
  copies ' ' l ++ (if s.isEmpty then "" else paint c ink s) ++ copies ' ' (d-l)

private def rule (c : Config) (widths : List Nat) (l sep r : String) : String :=
  paint c .border l ++ String.intercalate (paint c .border sep)
    (widths.map (fun w => paint c .border (copies '─' w))) ++ paint c .border r ++ "\n"

private structure Measured where
  col : Column
  natural : Nat
  maxBody : Nat
  totalBody : Nat

private def measure (cols : List Column) (rows : List (List String)) : List Measured :=
  cols.zipIdx.map fun (col,i) =>
    let (mw,tw) := rows.foldl (init := (0,0)) fun (m,t) row =>
      let k := lineWidth (row[i]?.getD "")
      (max m k, t + k)
    ⟨col, max 3 (max mw (columns col.title)), mw, tw⟩

private abbrev Widths := List (Column × Nat)

private def used (ws : Widths) : Nat := ws.foldl (fun n p => n + p.2) 0

private def shave (floor : Column → Nat → Nat) : Nat → Widths → Widths
  | _, [] => []
  | excess, (col,w) :: rest =>
    let spend := min excess (w - floor col w)
    (col, w - spend) :: shave floor (excess - spend) rest

private def layout (c : Config) (cols : List Column) (rows : List (List String)) : Widths :=
  let ms := measure cols rows
  let budget := c.width - cols.length - 1
  let heavy := (ms.map Measured.natural).sum > budget + 4
  let ws : Widths := ms.map fun m =>
    let soften := heavy && m.col.fit == .softHeader && m.totalBody < 4 * rows.length
    (m.col, if soften then min m.natural (max 4 m.maxBody) else m.natural)
  -- Long free-text names wrap before timelines and numeric columns do.
  let ws := shave (fun col w => if col.fit == .label then 6 else w) (used ws - budget) ws
  let ws := shave (fun col w => if col.fit == .days then 4 else w) (used ws - budget) ws
  let low := max 1 (min 3 (budget / max 1 cols.length))
  shave (fun _ _ => low) (used ws - budget) ws

-- When the axis itself will not fit, pool contiguous bins, retaining their
-- peaks. Never wrap a day back underneath an unrelated date.
private def fitDays (w : Nat) (s : String) : String :=
  if s.length <= w || w == 0 then s else
  let n := s.length
  let (_, chars) := (List.range w).foldl (init := (s.toList, ([] : List Char))) fun (rest, acc) i =>
    let span := ((i+1)*n)/w - (i*n)/w
    let (part, tail) := rest.splitAt span
    let peak := part.foldl (fun a b => if a.toNat >= b.toNat then a else b) ' '
    (tail, peak :: acc)
  String.ofList chars.reverse

private structure Box where
  width : Nat
  align : Align
  ink : Ink
  lines : List String

private def rowBlock (c : Config) (ws : Widths) (head : Bool) (cells : List String) : String :=
  let boxes : List Box := (ws.zip cells).map fun ((col,w), s) =>
    let val := if !head && col.fit == .days then fitDays w s else s
    ⟨w, if head then col.head else col.body,
      if head then .head else col.ink, wrapped w val⟩
  let height := boxes.foldl (fun h box => max h box.lines.length) 1
  let edge := paint c .border "│"
  String.join ((List.range height).map fun i =>
    edge ++ String.intercalate edge (boxes.map fun b =>
      padded c b.width b.align b.ink (b.lines[i]?.getD "")) ++ edge ++ "\n")

def table (c : Config) (cols : List Column) (rows : List (List String)) : String :=
  let ws := layout c cols rows
  let widths := ws.map Prod.snd
  rule c widths "┌" "┬" "┐" ++ rowBlock c ws true (cols.map Column.title) ++
    rule c widths "├" "┼" "┤" ++ String.join (rows.map (rowBlock c ws false)) ++
    rule c widths "└" "┴" "┘"

end Rhit.TableLayout
