import Md.Types
namespace Md.TableGrid

open Md.Types

/-- The Markdown and structural attributes of one physical HTML cell, before
    the header is chosen or any virtual span cells are inserted. -/
structure Cell where
  value : String
  align : String := ""
  cols : Nat := 1
  rows : Nat := 1
  deriving Inhabited

def repeated (n : Nat) (c : Char) : String :=
  String.ofList (List.replicate n c)

/-- Pad first when a vertical span begins past the end of a short row. -/
def insertCells (row : List String) (col : Nat) (added : List String) : List String :=
  let left := row.take col
  left ++ List.replicate (col - left.length) "" ++ added ++ row.drop col

/-- Grow the body downward if a rowspan outlives the physical rows. -/
def insertDown (n col : Nat) (added : List String) (below : List (List String)) :
    List (List String) :=
  match n with
  | 0 => below
  | k+1 =>
    match below with
    | [] => insertCells [] col added :: insertDown k col added []
    | r::rs => insertCells r col added :: insertDown k col added rs

/-- Span coordinates use physical source-cell indices, *not* a cursor in
    the already expanded grid. Thus adjacent colspans can interleave. -/
def expandRow (mirrorValues : Bool) (physical : List Cell) (below : List (List String)) :
    List (List String) := Id.run do
  let mut current := physical.map Cell.value
  let mut later := below
  let mut j := 0
  for cell in physical do
    let copy := if mirrorValues then cell.value else ""
    if cell.cols > 1 then
      current := insertCells current (j+1) (List.replicate (cell.cols - 1) copy)
    if cell.rows > 1 then
      later := insertDown (cell.rows - 1) j (List.replicate (max cell.cols 1) copy) later
    j := j+1
  return current :: later

def addWidths : List String → List Nat → List Nat
  | [], ws => ws
  | cells, [] => cells.map (fun s => max 1 s.length)
  | c::cs, w::ws => max c.length w :: addWidths cs ws

def padding (mode : String) (width : Nat) (s : String) : String :=
  if mode == "none" then s
  else if mode == "minimal" then " " ++ s ++ " "
  else " " ++ s ++ repeated (width - s.length + 1) ' '

def padFields (mode : String) : List Nat → List String → List String
  | [], _ => []
  | w::ws, [] => padding mode w "" :: padFields mode ws []
  | w::ws, x::xs => padding mode w x :: padFields mode ws xs

def divider (mode align : String) (width : Nat) : String :=
  let n := if mode == "minimal" || mode == "none" then 3 else width+2
  if align == "left" then ":" ++ repeated (n-1) '-'
  else if align == "right" then repeated (n-1) '-' ++ ":"
  else if align == "center" then ":" ++ repeated (n-2) '-' ++ ":"
  else repeated n '-'

def dividers (mode : String) : List Nat → List String → List String
  | [], _ => []
  | w::ws, [] => divider mode "" w :: dividers mode ws []
  | w::ws, a::as => divider mode a w :: dividers mode ws as

def line (fields : List String) : String :=
  "|" ++ String.intercalate "|" fields ++ "|"

def hasValue (values : List String) : Bool := values.any (fun s => !s.isEmpty)

/-- Format the physical rows using the index of the explicit header if any.
    Alignment always comes from the unexpanded first source/header row,
    even when empty-row filtering or header promotion changes the display. -/
def format (opt : Options) (rows : List (List Cell)) (headerIdx : Option Nat) : String := Id.run do
  let header := headerIdx.elim [] (fun i => rows[i]?.getD [])
  let body := headerIdx.elim rows (fun i => rows.take i ++ rows.drop (i+1))
  let source := if headerIdx.isSome then header else rows.head?.getD []
  let align := source.map Cell.align
  let expanded := (header :: body).foldr (expandRow (opt.spanMode == "mirror")) []
  let mut h := expanded.head?.getD []
  let mut b := expanded.drop 1
  if opt.skipEmpty then
    b := b.filter hasValue
  if opt.promote && !hasValue h then
    h := b.head?.getD []
    b := b.drop 1
  if opt.skipEmpty && !hasValue h && b.isEmpty then return ""
  let widths := (h::b).foldl (fun ws cs => addWidths cs ws) []
  if widths.isEmpty then return ""
  let renderRow := fun cs => line (padFields opt.padding widths cs)
  let delim := line (dividers opt.padding widths align)
  return String.intercalate "\n" (renderRow h :: delim :: b.map renderRow)

end Md.TableGrid
