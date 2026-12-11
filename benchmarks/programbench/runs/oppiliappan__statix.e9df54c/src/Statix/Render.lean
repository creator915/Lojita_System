import Std.Data.HashMap
import Statix.Types
namespace Statix.Render

open Statix.Types

private def paint (c txt : String) : String := "\x1b[" ++ c ++ "m" ++ txt ++ "\x1b[0m"
private def frame := paint "38;5;246"
private def inactive := paint "38;5;249"
private def mark := paint "35"
private def repeatS (n : Nat) (s : String) : String := String.join (List.replicate n s)
private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')
private def hl (n : Nat) : String := repeatS n (mark "─")

private def colorMsg (msg : String) : String :=
  String.join ((msg.splitOn "`").zipIdx.map fun (s,i) => if i % 2 == 0 then s else paint "36" s)

private def severity (code : Nat) : String := if code == 0 then "E" else "W"

private def heading (r : Report) : String :=
  let n := toString r.code
  let key := "[" ++ severity r.code ++ (if n.length < 2 then "0" else "") ++ n ++ "] "
  let text := if r.code == 0 then paint "31" (key ++ "Error:") else paint "33" (key ++ "Warning:")
  text ++ " " ++ r.title ++ "\n"

private def errLine (s path : String) (code : Nat) (l : Label) : String :=
  let before := (s.take l.sp.lo).toString
  let parts := before.splitOn "\n"
  let col := (parts.getLast?.getD "").utf8ByteSize + 1
  path ++ ">" ++ toString parts.length ++ ":" ++ toString col ++ ":" ++ severity code ++ ":" ++
    toString code ++ ":" ++ l.msg ++ "\n"

-- The input contract uses scalar offsets. The console protocol first indexes
-- labels in bytes, then draws them on a grid with one column per scalar. These
-- coordinates can differ for non-ASCII sources; errfmt counts bytes per line.
private def bytePos (s : String) (n : Nat) : Nat := (s.take n).toString.utf8ByteSize

private def trailingWhite (c : Char) : Bool :=
  let n := c.toNat
  (9 <= n && n <= 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 <= n && n <= 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

private structure Line where
  num : Nat
  lo : Nat
  -- Size includes the line terminator (virtual on the last line).
  size : Nat
  shown : Array Char
  deriving Inhabited

private def Line.stop (l : Line) := l.lo + l.size

private def sourceLines (s : String) : List Line := Id.run do
  let raw := s.splitOn "\n"
  let ended := s.endsWith "\n"
  let ls := if ended || s.isEmpty then raw.dropLast else raw
  let mut ans : List Line := []
  let mut pos := 0
  let mut num := 1
  let len := ls.length
  for txt in ls do
    let norm := if (ended || num < len) && txt.endsWith "\r" then (txt.dropEnd 1).toString else txt
    let chars := norm.toList
    let size := chars.length + 1
    let shown := (chars.reverse.dropWhile trailingWhite).reverse.toArray
    ans := { num, lo := pos, size, shown } :: ans
    pos := pos + size
    num := num + 1
  return ans.reverse

private def locate (ls : List Line) (off : Nat) : Option Line :=
  (ls.find? fun l => l.lo <= off && off < l.stop).orElse fun _ =>
    ls.getLast?.filter (fun l => l.stop == off)

private structure Item where
  idx : Nat
  lo : Nat
  hi : Nat
  msg : String
  multi : Bool
  deriving Inhabited

private def Item.len (k : Item) := k.hi - k.lo

private def items (s : String) (ls : List Line) (r : Report) : List Item :=
  r.labels.zipIdx.map fun (label, i) =>
    let lo := bytePos s label.sp.lo
    let hi := bytePos s label.sp.hi
    let endAt := max lo (hi - 1)
    let first := (locate ls lo).map Line.num
    let last := (locate ls endAt).map Line.num
    { idx := i, lo, hi, msg := colorMsg label.msg, multi := first != last }

private inductive Part where
  | inlineSpan | first | last
  deriving Inhabited, BEq

private structure Pin where
  item : Item
  atCol : Nat
  part : Part
  deriving Inhabited

private def pinsAt (line : Line) (ks : List Item) : List Pin :=
  let ps := ks.filterMap fun k =>
    if !k.multi then
      if line.lo <= k.lo && k.lo < line.stop && k.hi <= line.stop then
        some (⟨k, k.lo + k.len / 2 - line.lo, .inlineSpan⟩ : Pin)
      else none
    else if line.lo <= k.lo && k.lo < line.stop then some ⟨k, k.lo - line.lo, .first⟩
    else if line.lo <= k.hi - 1 && k.hi - 1 < line.stop then some ⟨k, k.hi - 1 - line.lo, .last⟩
    else none
  ps.mergeSort fun a b =>
    a.atCol < b.atCol || (a.atCol == b.atCol && a.item.len <= b.item.len)

private def isMargin (p : Pin) (m : Option Pin) : Bool :=
  m.any fun q => p.item.idx == q.item.idx

private def tabWidth (idx : Nat) := 4 - idx % 4

private def sourceText (line : Line) (ks : List Item) : String := Id.run do
  let mut result := ""
  for i in [0:line.shown.size] do
    let c := line.shown[i]?.getD ' '
    let pos := line.lo + i
    let f := if ks.any (fun k => k.lo <= pos && pos < k.hi) then mark else inactive
    let cell := if c == '\t' then repeatS (tabWidth i) (f " ") else f (String.singleton c)
    result := result ++ cell
  return result

private def touched (line : Line) (k : Item) : Bool :=
  k.lo <= line.stop && line.lo < k.hi && !(line.lo <= k.lo && k.lo < line.stop)

private def sourceLanes (line : Line) (lanes : List Item) (margin : Option Pin) : String := Id.run do
  if lanes.isEmpty then return ""
  let mut out := ""
  let mut across := false
  for k in lanes do
    if let some p := margin.filter fun p => p.item.idx == k.idx then
      across := true
      out := out ++ mark (if p.part == .first then "╭" else "├") ++ mark "─"
    else if touched line k then
      out := out ++ mark "│" ++ " "
    else
      out := out ++ (if across then hl 2 else "  ")
  return out ++ (if across then mark "▶" ++ mark " " else "  ")

private def laneOn (line : Line) (k : Item) (margin : Option Pin) (donePins : List Pin) : Bool :=
  if donePins.any (fun p => p.item.idx == k.idx && p.part == .last) then false
  else touched line k ||
    margin.any (fun p => p.item.idx == k.idx && p.part == .first) ||
    donePins.any (fun p => p.item.idx == k.idx && p.part == .first)

private def rowLanes (line : Line) (lanes : List Item) (margin : Option Pin) (donePins : List Pin)
    (route : Option Pin) : String := Id.run do
  if lanes.isEmpty then return ""
  let mut out := ""
  let mut across := false
  for k in lanes do
    if let some p := route.filter fun p => p.item.idx == k.idx then
      across := true
      out := out ++ mark (if p.part == .first then "╭" else "╰") ++ mark "─"
    else if across then
      out := out ++ hl 2
    else if laneOn line k margin donePins then
      out := out ++ mark "│" ++ " "
    else
      out := out ++ "  "
  return out ++ (if across then hl 2 else "  ")

private def cellWidth (line : Line) (i : Nat) : Nat :=
  if line.shown[i]? == some '\t' then tabWidth i else 1

private def pinned (margin : Option Pin) (todoPins : List Pin) (i : Nat) : Bool :=
  todoPins.any fun p => !isMargin p margin && p.atCol == i

private def guideText (line : Line) (width : Nat) (margin : Option Pin) (todoPins : List Pin)
    (underline : Bool) : String := Id.run do
  let mut out := ""
  for i in [0:width] do
    let w := cellWidth line i
    let u := underline && todoPins.any fun p =>
      p.part == .inlineSpan && p.item.lo <= line.lo + i && line.lo + i < p.item.hi
    let v := pinned margin todoPins i
    let cell :=
      if u then
        if v then mark "┬" ++ hl (w-1) else hl w
      else if v then mark "│" ++ spaces (w-1)
      else spaces w
    out := out ++ cell
  return out

private def messageText (line : Line) (width : Nat) (margin : Option Pin) (p : Pin)
    (rest : List Pin) : String := Id.run do
  let mut out := ""
  for i in [0:width] do
    let w := cellWidth line i
    let v := if pinned margin rest i then mark "│" ++ spaces (w-1) else spaces w
    let a := p.atCol
    let cell := match p.part with
      | .inlineSpan => if i < a then v else if i == a then mark "╰" ++ hl (w-1) else hl w
      | .first => if i < a then hl w else if i == a then mark "╯" ++ spaces (w-1) else v
      | .last => if i == a && !isMargin p margin then mark "┴" ++ hl (w-1) else hl w
    out := out ++ cell
  return out ++ (if p.part == .first then "" else " " ++ p.item.msg)

private def annotationRows (line : Line) (lanes : List Item) (margin : Option Pin)
    (ps : List Pin) (gutter : String) : String := Id.run do
  let width := 2 + ps.foldl (fun w p => max w (if p.part == .inlineSpan then p.item.hi - line.lo else line.size)) 0
  let mut rest := ps
  let mut used := []
  let mut out := ""
  for p in ps do
    let guide := rowLanes line lanes margin used none ++ guideText line width margin rest used.isEmpty
    rest := rest.drop 1
    let route := if p.part == .inlineSpan then none else some p
    let message := rowLanes line lanes margin used route ++ messageText line width margin p rest
    used := p :: used
    out := out ++ gutter ++ guide ++ "\n" ++ gutter ++ message ++ "\n"
  return out

private def drawLine (line : Line) (ks lanes : List Item) (digits : Nat) (gutter : String) : String := Id.run do
  let ps := pinsAt line ks
  if ps.isEmpty then return ""
  let margin := ps.find? (fun p => p.part != .inlineSpan)
  let srcGutter := " " ++ frame (spaces (digits - (toString line.num).length) ++ toString line.num ++ " │") ++ " "
  let src := srcGutter ++ sourceLanes line lanes margin ++ sourceText line ks ++ "\n"
  let qs := ps.filter (fun p => !(isMargin p margin && p.part == .first))
  return src ++ annotationRows line lanes margin qs gutter

private def colored (s path : String) (r : Report) : String := Id.run do
  let title := heading r
  if s.isEmpty || r.labels.isEmpty then return title
  let ls := sourceLines s
  let ks := items s ls r
  let main := (ks.head?.getD default).lo
  let pos := match locate ls main with
    | some l => toString l.num ++ ":" ++ toString (main - l.lo + 1)
    | none => "?:?"
  let last := ks.foldl (fun hi k => max hi (max k.lo (k.hi - 1))) 0
  let lastNo := ((locate ls last).orElse (fun _ => ls.getLast?)).map Line.num
  let n := (toString (lastNo.getD 1)).length
  let header := spaces (n+2) ++ frame "╭" ++ frame "─" ++ frame "[" ++ path ++ ":" ++ pos ++ frame "]" ++ "\n" ++
    spaces (n+2) ++ frame "│" ++ "\n"
  let gutter := " " ++ frame (spaces (n+1) ++ "·") ++ " "
  let lanes := (ks.filter Item.multi).mergeSort (fun a b => b.len <= a.len)
  let mut text := title ++ header
  for l in ls do
    text := text ++ drawLine l ks lanes n gutter
  return text ++ frame (repeatS (n+2) "─" ++ "╯") ++ "\n"

/-- Render one report, including its trailing newline. Errfmt emits one entry per label. -/
def report (s path fmt : String) (r : Report) : String :=
  if fmt.toLower == "errfmt" then String.join (r.labels.map (errLine s path r.code))
  else colored s path r

-- Patch lines retain their terminators; a bare CR is also a line boundary.
private def diffLines (s : String) : Array String := Id.run do
  let mut a := #[]
  let mut cur := ""
  let mut cr := false
  for c in s.toList do
    if cr && c != '\n' then
      a := a.push cur
      cur := ""
    cur := cur.push c
    if c == '\n' then
      a := a.push cur
      cur := ""
    cr := c == '\r'
  if !cur.isEmpty then a := a.push cur
  return a

private structure EqualRun where
  x : Nat
  y : Nat
  len : Nat
  deriving Inhabited

private structure Tail where
  col : Nat
  back : List EqualRun
  deriving Inhabited

private def lowerColumn (ts : Array Tail) (y : Nat) (fuel lo hi : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | f+1 =>
    if lo >= hi then lo else
    let m := (lo + hi) / 2
    if (ts[m]?.getD default).col < y then lowerColumn ts y f (m+1) hi
    else lowerColumn ts y f lo m

private def sparseRuns (a b : Array String) (ax by₀ aEnd bEnd : Nat) : List EqualRun := Id.run do
  let mut cols : Std.HashMap String (List Nat) := {}
  for y in [by₀:bEnd] do
    let v := b[y]?.getD ""
    cols := cols.insert v (y :: cols.getD v [])
  let mut ts : Array Tail := #[]
  for x in [ax:aEnd] do
    for y in cols.getD (a[x]?.getD "") [] do
      let k := lowerColumn ts y ts.size 0 ts.size
      if !(ts[k]?.any fun t => t.col == y) then
        let prev := if k == 0 then [] else (ts[k-1]?.getD default).back
        let path := match prev with
          | p :: ps => if x == p.x+p.len && y == p.y+p.len then { p with len := p.len+1 } :: ps
                       else ⟨x,y,1⟩ :: prev
          | [] => [⟨x,y,1⟩]
        let t : Tail := ⟨y, path⟩
        ts := if k == ts.size then ts.push t else ts.setIfInBounds k t
  return (ts.back?.getD default).back.reverse

private structure Window where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat

private def Window.w (r : Window) := r.x1 - r.x0
private def Window.h (r : Window) := r.y1 - r.y0

private def snake (a b : Array String) (r : Window) (x y : Nat) (rev : Bool) : Nat := Id.run do
  let mut len := 0
  for i in [0:min (r.w-x) (r.h-y)] do
    let p := if rev then r.x1-1-x-i else r.x0+x+i
    let q := if rev then r.y1-1-y-i else r.y0+y+i
    if a[p]? != b[q]? then break
    len := len + 1
  return len

-- One shell of the bidirectional shortest-edit-path search. j counts the
-- deletions on a path using d edits, so the diagonal is 2*j - d. The first
-- meeting diagonal determines the alignment even when several LCSs exist.
private def growFront (a b : Array String) (r : Window) (d : Nat) (prev other : Array Nat)
    (rev meet : Bool) : Except (Nat × Nat) (Array Nat) := Id.run do
  let mut ns := Array.replicate (d+1) 0
  let od := if rev then d else d-1
  for i in [0:d+1] do
    let j := d-i
    let x := if d == 0 then 0 else if j == 0 then prev[0]?.getD 0 else
      max ((prev[j-1]?.getD 0)+1) (prev[j]?.getD 0)
    let y := x+d-2*j
    let len := snake a b r x y rev
    let x' := x+len
    let y' := y+len
    ns := ns.setIfInBounds j x'
    if meet && r.h + 2*j <= r.w+d+od then
      let z := (r.w+d+od-r.h-2*j)/2
      if let some back := other[z]? then
        if x'+back >= r.w then
          return .error (if rev then (r.x1-x', r.y1-y') else (r.x0+x', r.y0+y'))
  return .ok ns

private def splitPoint (a b : Array String) (r : Window) : Option (Nat × Nat) := Id.run do
  let odd := (r.w+r.h)%2 == 1
  let mut ff := #[]
  let mut rr := #[]
  for d in [0:min 160 ((r.w+r.h+1)/2) + 1] do
    match growFront a b r d ff rr false odd with
    | .error mid => return some mid
    | .ok next => ff := next
    match growFront a b r d rr ff true (!odd) with
    | .error mid => return some mid
    | .ok next => rr := next
  return none

private structure Pieces where
  same : List EqualRun := []
  added : List (Nat × Nat) := []

private def Pieces.keep (p : Pieces) (x y len : Nat) : Pieces :=
  if len == 0 then p else { p with same := ⟨x,y,len⟩ :: p.same }

private def Pieces.addGap (p : Pieces) (lo hi : Nat) : Pieces :=
  if lo == hi then p else { p with added := (lo,hi) :: p.added }

-- For a large edit distance, match only columns which contain the current
-- line. This avoids a quadratic frontier for files with few lines in common.
private def sparsePiece (a b : Array String) (r : Window) (rest : Pieces) : Pieces := Id.run do
  let rs := sparseRuns a b r.x0 r.y0 r.x1 r.y1
  let mut pieces := rest
  let mut endCol := r.y1
  for q in rs.reverse do
    pieces := (pieces.keep q.x q.y q.len).addGap (q.y+q.len) endCol
    endCol := q.y
  return pieces.addGap r.y0 endCol

private def splitRuns (a b : Array String) : Nat → Window → Pieces → Pieces
  | 0, box, rest => sparsePiece a b box rest
  | fuel+1, box, rest => Id.run do
    let n := snake a b box 0 0 false
    let inner := { box with x0 := box.x0+n, y0 := box.y0+n }
    let m := snake a b inner 0 0 true
    let r := { inner with x1 := box.x1-m, y1 := box.y1-m }
    let tail := rest.keep r.x1 r.y1 m
    let ps := if r.w == 0 then tail.addGap r.y0 r.y1
              else if r.h == 0 then tail
              else match splitPoint a b r with
                | some (x,y) =>
                  if r.x0 <= x && r.y0 <= y && x <= r.x1 && y <= r.y1 &&
                     (r.x0 < x || r.y0 < y) && (x < r.x1 || y < r.y1) then
                    let right := splitRuns a b fuel {r with x0 := x, y0 := y} tail
                    splitRuns a b fuel {r with x1 := x, y1 := y} right
                  else sparsePiece a b r tail
                | none => sparsePiece a b r tail
    return ps.keep box.x0 box.y0 n

-- Repeated source lines make edit alignment non-unique. Slide each insertion
-- chunk over equivalent consecutive lines, joining it to an earlier insertion
-- when possible. Do not combine all insertions before this pass: deletions
-- may separate chunks even though their new-file coordinates are adjacent.
private def compactAdds (b : Array String) (gaps : List (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let mut doneGaps : List (Nat × Nat) := []
  let mut todo := gaps
  for (lo,hi) in gaps do
    todo := todo.drop 1
    let low := (doneGaps.head?.map Prod.snd).getD 0
    let high := (todo.head?.map Prod.fst).getD b.size
    let mut l := lo
    let mut h := hi
    for _ in [0:l-low] do
      if b[l-1]? != b[h-1]? then break
      l := l-1
      h := h-1
    if let some g := doneGaps.head? then
      if l == g.2 then
        l := g.1
        doneGaps := doneGaps.drop 1
    for _ in [0:high-h] do
      if b[l]? != b[h]? then break
      l := l+1
      h := h+1
    doneGaps := (l,h) :: doneGaps
  return doneGaps.reverse

private def equalRuns (a b : Array String) : List EqualRun := Id.run do
  let pieces := splitRuns a b (a.size+b.size+1) ⟨0,a.size,0,b.size⟩ {}
  if pieces.added.isEmpty then return pieces.same
  let mut kept := #[]
  let mut fromCol := 0
  for (l,h) in compactAdds b pieces.added ++ [(b.size,b.size)] do
    for y in [fromCol:l] do kept := kept.push y
    fromCol := h
  let mut back : List EqualRun := []
  let mut i := 0
  for r in pieces.same do
    for x in [r.x:r.x+r.len] do
      let y := kept[i]?.getD b.size
      match back with
      | p :: ps =>
        if p.x+p.len == x && p.y+p.len == y then back := { p with len := p.len+1 } :: ps
        else back := ⟨x,y,1⟩ :: back
      | [] => back := [⟨x,y,1⟩]
      i := i+1
  return back.reverse

private inductive Change where
  | same | minus | plus
  deriving BEq, Inhabited

private structure PatchLine where
  kind : Change
  txt : String
  deriving Inhabited

private def script (a b : Array String) : Array PatchLine := Id.run do
  let rs := equalRuns a b ++ [⟨a.size,b.size,0⟩]
  let mut out := #[]
  let mut x := 0
  let mut y := 0
  for r in rs do
    for i in [x:r.x] do out := out.push ⟨.minus, a[i]?.getD ""⟩
    for i in [y:r.y] do out := out.push ⟨.plus, b[i]?.getD ""⟩
    for i in [r.x:r.x+r.len] do out := out.push ⟨.same,a[i]?.getD ""⟩
    x := r.x+r.len
    y := r.y+r.len
  return out

private def hunkWindows (ops : Array PatchLine) : List (Nat × Nat) := Id.run do
  let mut ranges := []
  for i in [0:ops.size] do
    if (ops[i]?.getD default).kind != .same then
      let lo := i - 4
      let hi := min ops.size (i + 5)
      match ranges with
      | (a,b) :: rest => if lo <= b then ranges := (a,hi) :: rest else ranges := (lo,hi) :: ranges
      | [] => ranges := [(lo,hi)]
  return ranges.reverse

private def patchRange (off len : Nat) : String :=
  if len == 0 then toString off ++ ",0"
  else if len == 1 then toString (off+1)
  else toString (off+1) ++ "," ++ toString len

private def patchText (p : PatchLine) : String :=
  let sig := match p.kind with | .same => " " | .minus => "-" | .plus => "+"
  sig ++ p.txt ++ (if p.txt.endsWith "\n" || p.txt.endsWith "\r" then "" else "\n\\ No newline at end of file\n")

/-- Full dry-run output for one file, including the extra newline from println.
    In particular, identical input and output yield exactly one line feed. -/
def diff (path old new : String) : String := Id.run do
  if old == new then return "\n"
  let ops := script (diffLines old) (diffLines new)
  let mut out := "--- " ++ path ++ "\n+++ " ++ path ++ " [fixed]\n"
  let mut seen := 0
  let mut x := 0
  let mut y := 0
  for (lo,hi) in hunkWindows ops do
    let gap := lo - seen
    let x0 := x + gap
    let y0 := y + gap
    x := x0
    y := y0
    let mut body := ""
    for i in [lo:hi] do
      let p := ops[i]?.getD default
      if p.kind != .plus then x := x+1
      if p.kind != .minus then y := y+1
      body := body ++ patchText p
    out := out ++ "@@ -" ++ patchRange x0 (x-x0) ++ " +" ++ patchRange y0 (y-y0) ++ " @@\n" ++ body
    seen := hi
  return out ++ "\n"

end Statix.Render
