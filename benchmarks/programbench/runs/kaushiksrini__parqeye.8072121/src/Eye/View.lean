import LojitaCtx.Posix.Types
import Eye.Types
import Eye.Screen
namespace Eye.View
open Eye.Types Eye.Screen

structure Cursor where
  tab : Nat := 0
  row : Nat := 0
  top : Nat := 0
  left : Nat := 0
  field : Nat := 0
  first : Nat := 0
  stat : Nat := 0
  group : Nat := 0
  groupField : Nat := 0
  groupTop : Nat := 0
  deriving Inhabited

def ncols (w : Nat) := max 1 ((w-9)/12)
def nrows (h : Nat) := max 1 (h-7)

def scrollTo (pos start rows : Nat) := min pos (max start (pos+1-rows))

def step (table : Table) (w h : Nat) (cur : Cursor) (key : String) : Cursor := Id.run do
  if key == "\t" then return { tab := (cur.tab+1)%4 }
  if key == "ZShift" then return { tab := (cur.tab+3)%4 }
  let left := key == "left"
  let right := key == "right"
  let down := key == "down"
  let up := key == "up"
  let move := fun n size => if right then min (size-1) (n+1) else if left then n-1 else n
  if cur.tab == 0 then
    let rows := nrows h
    let row := if up then cur.row-1 else if down then min (cur.row+1) (table.count-1)
      else if key == "d" || key == "D" then min (cur.row+rows) (table.count-1)
      else if key == "u" || key == "U" then cur.row-rows else cur.row
    let col := move cur.left (table.data.size + 1 - ncols w)
    return { cur with row, left := col, top := scrollTo row cur.top rows }
  if cur.tab == 2 || cur.tab == 3 then
    let stats := cur.tab == 2
    let field := if stats then cur.field else cur.groupField
    let first := if stats then cur.first else cur.groupTop
    let next := if up then field-1 else if down then min table.fields.size (field+1) else field
    let mut next := next
    for _ in [:table.fields.size] do
      if next == 0 || table.fields[next-1]!.typ != 8 then break
      if down && next < table.fields.size then next := next+1 else next := next-1
    let top := scrollTo next first (max 1 (h-6))
    if stats then
      let tw := table.fields.foldl (fun z f => max z (f.name.utf8ByteSize+f.depth*3+8)) 25
      let columns := max 1 ((w-tw-4)/12)
      return { cur with field := next, first := top, stat := move cur.stat (11-columns) }
    return { cur with groupField := next, groupTop := top, group := move cur.group table.groups.size }
  return cur

def header (path : String) (w tab : Nat) : Paint := do
  box 0 0 w 3 (fg 11)
  for (x,name) in [(2,"Visualize"),(14,"Metadata"),(25,"Schema"),(34,"Row Groups")], i in [:4] do
    put x 1 name {rev := i == tab} (w-1-x)
  put (max 1 (w-1-path.utf8ByteSize)) 1 path (fg 2) (w-2)

def pair (a b : String) : Spans := [(a,fg 2),("/",fg 15),(b,fg 4)]

def footer (w h tab : Nat) : Paint := do
  let keys := match tab with
    | 0 => pair "↑" "↓" ++ [(" : Row",{}),(" | ",fg 15)] ++ pair "→" "←" ++
      [(" : Column",{}),(" | ",fg 15)] ++ pair "u" "d" ++ [(" : Page - ",{})]
    | 2 => pair "←" "→" ++ [(" : Scroll, ",{})] ++ pair "↑" "↓" ++ [(" : Schema - ",{})]
    | 3 => pair "→" "←" ++ [(" : Iterate Row Groups, ",{})] ++ pair "↑" "↓" ++ [(" : Schema - ",{})]
    | _ => []
  let hints := keys ++ [("[Tab]",fg 2),(" Next Tab, ",{}),("[Q]",fg 4),("uit",{})]
  put 0 (h-1) "parqeye" (bold 2)
  spans (max 7 (w-spanWidth hints)) (h-1) hints

def visual (table : Table) (w h : Nat) (cur : Cursor) : Paint := do
  let fields := table.fields.filter (·.depth == 1)
  put 0 4 ("──────┬" ++ rep (w-7) '─') (fg 8)
  for i in [:max 1 (h-6)] do
    let row := cur.top+i
    if row < table.count then
      put 0 (5+i) (toString (row+1)) {fg := 8, bold := cur.row == row, under := cur.row == row}
    if i < h-6 then put 6 (5+i) "│" (fg 8)
  let mut x := 9
  for j in [cur.left:min (cur.left+ncols w) fields.size] do
    if x ≥ w then break
    let name := fields[j]!.name
    let col := table.data[j]?.getD #[]
    let width := min 25 <| (col.extract 0 (min col.size 200)).foldl
      (fun m s => max m s.utf8ByteSize) (max 8 name.utf8ByteSize)
    let title := if name.length > width then clip name (width-3) ++ "..." else name
    put x 3 title (bold 3)
    for i in [:h-6] do
      let row := cur.top+i
      if row ≥ table.count then break
      let value := col[row]?.getD "null"
      let value := if value == "null" then "NULL" else value
      let value := if value.length > width then clip value (width-1) ++ "…" else value
      if cur.row == row then
        put x (5+i) (pad value (width+2)) {fg := 15,bg := 17,bold := true} (width+2)
      else put x (5+i) value {} (width+2)
    x := x+width+2

def frame (path : String) (table : Table) (w h : Nat) (cur : Cursor) (other : Paint) : Canvas :=
  let paint : Paint := do
    if h ≥ 4 then header path w cur.tab
    else if h > 1 then box 0 0 w (h-1) (fg 11)
    footer w h cur.tab
    if h ≤ 4 then return
    if cur.tab == 0 then visual table w h cur else other
  (paint (empty w h)).2

end Eye.View
