import Bob.Types
import Std.Data.HashMap.Basic
namespace Bob.Patterns
open Bob.Types

private abbrev Cell := Nat × Nat
private abbrev CellSet := Std.HashMap Cell Unit

-- A picture gives the full perimeter. Its left and right tips are centered
-- about half the picture width; the vertical center need not be at half the
-- picture height (notably for underscores).
private structure Picture where
  radius : Nat
  centerY : Nat
  rows : List String

private def pictures : List Picture :=
  [
    ⟨68, 72, ["    .--------.", "  ,'          `.", " /              \\", "|                |", "|                |", "|                |", " \\              /", "  `.          .'", "    `--------'"]⟩,
    ⟨60, 72, ["    ________", "  ,'        `.", " /            \\", "|              |", "|              |", "|              |", " \\            /", "  `.________.'"]⟩,
    ⟨56, 64, ["    _______", "  ,'       `.", " /           \\", "|             |", "|             |", " \\           /", "  `._______.'"]⟩,
    ⟨52, 64, ["    ______", "  ,'      `.", " /          \\", "|            |", "|            |", " \\          /", "  `.______.'"]⟩,
    ⟨48, 56, ["    _____", "  ,'     `.", " /         \\", "(           )", " \\         /", "  `._____.'"]⟩,
    ⟨44, 56, ["    ____", "  .'    `.", " /        \\", "(          )", " \\        /", "  `.____.'"]⟩,
    ⟨40, 48, ["   ____", " ,'    `.", "/        \\", "\\        /", " `.____.'"]⟩,
    ⟨36, 48, ["   ___", " ,'   `.", "/       \\", "\\       /", " `.___.'"]⟩,
    ⟨32, 40, ["   ___", " ,'   '.", "(       )", " `.   .'", "   `-'"]⟩,
    ⟨28, 40, ["   __", " ,'  '.", "(      )", " `.__.'"]⟩,
    ⟨24, 40, ["   _", " .' '.", "(     )", " `._.'"]⟩,
    ⟨20, 24, [" .--.", "(    )", " `--'"]⟩,
    ⟨16, 24, [" ,-.", "(   )", " `-'"]⟩,
    ⟨12, 24, [" __", "(__)"]⟩,
    ⟨8, 8, ["(_)"]⟩,
    ⟨4, 8, ["()"]⟩ ]

private structure Stencil where
  -- Nonblank cells only. Other glyphs in the box need not be absent.
  ink : List (Cell × Char)
  frag : Frag
  width : Nat
  height : Nat

private def translated (dx dy : Int) (p : Pt) : Pt := ⟨dx + p.x, dy + p.y⟩

private def placed (dx dy : Int) : Frag → Frag
  | .circ c r cls => .circ (translated dx dy c) r cls
  | .arc a b r large sweep => .arc (translated dx dy a) (translated dx dy b) r large sweep
  | f => f

private def footprint (p : Picture) : List (Cell × Char) :=
  p.rows.zipIdx.flatMap fun (row, y) =>
    row.toList.zipIdx.filterMap fun (c, x) => if c == ' ' then none else some ((x,y), c)

-- Bit positions, clockwise starting at the upper left. Cells whose centers
-- fall on a cut belong to both adjoining quadrants.
private def quadrants (cx cy : Nat) (k : Cell) : Nat :=
  let x := 8*k.1 + 4
  let y := 16*k.2 + 8
  (if x ≤ cx && y ≤ cy then 1 else 0) + (if x ≥ cx && y ≤ cy then 2 else 0) +
  (if x ≥ cx && y ≥ cy then 4 else 0) + (if x ≤ cx && y ≥ cy then 8 else 0)

private def contour (cx cy r : Int) (mask : Nat) : Frag :=
  let t : Pt := ⟨cx, cy-r⟩
  let b : Pt := ⟨cx, cy+r⟩
  let l : Pt := ⟨cx-r, cy⟩
  let e : Pt := ⟨cx+r, cy⟩
  match mask with
  | 1 => .arc t l r false false
  | 2 => .arc t e r false true
  | 4 => .arc e b r false true
  | 8 => .arc l b r false false
  | 3 => .arc l e r false true
  | 6 => .arc t b r false true
  | 12 => .arc l e r false false
  | 9 => .arc t b r false false
  | 7 => .arc l b r true true
  | 14 => .arc t l r true true
  | 13 => .arc t e r true false
  | 11 => .arc e b r true false
  | _ => .circ ⟨cx,cy⟩ r "nofill"

private def stencil (p : Picture) (m : Nat) : Stencil := Id.run do
  let cx := 4 * (p.rows.map String.length).foldl max 0
  let ink := (footprint p).filter fun (k, _) => (quadrants cx p.centerY k &&& m) != 0
  let c := (ink.head?).map Prod.fst |>.getD (0,0)
  let (x,y) := ink.foldl (fun (a,b) (k,_) => (min a k.1, min b k.2)) c
  let norm := ink.map fun (k,ch) => ((k.1-x, k.2-y), ch)
  let w := norm.foldl (fun a (k,_) => max a (k.1+1)) 0
  let h := norm.foldl (fun a (k,_) => max a (k.2+1)) 0
  return ⟨norm, placed (-8 * (x:Int)) (-16 * (y:Int)) (contour cx p.centerY p.radius m), w, h⟩

-- Whole circles win even over a larger partial match. For overlaps of the
-- same angular extent try the larger radii first.
private def library : List Stencil :=
  ([[15], [7,14,13,11], [6,9,12,3], [4,8,1,2]] : List (List Nat)).flatMap fun ms =>
    pictures.flatMap fun p =>
      ms.filterMap fun m =>
        if m == 15 || p.radius ≥ 16 then some (stencil p m) else none

private def cellSet (cs : List Cell) : CellSet :=
  cs.foldl (fun s k => s.insert k ()) {}

private def nearby (k : Cell) : List Cell :=
  let (x,y) := k
  [(x-1,y-1),(x,y-1),(x+1,y-1),(x-1,y),(x+1,y),(x-1,y+1),(x,y+1),(x+1,y+1)]

-- Each cell is removed from the map when enqueued, so at most |cells|
-- queue elements are visited, also at the zero coordinate boundaries.
private def grow : Nat → List Cell → CellSet → List Cell → List Cell × CellSet
  | 0, _, s, cs => (cs,s)
  | _+1, [], s, cs => (cs,s)
  | n+1, p::todo, s, cs =>
    let (s',todo') := (nearby p).foldl (fun (v : CellSet × List Cell) q =>
        if v.1.contains q then (v.1.erase q, q :: v.2) else v) (s,todo)
    grow n todo' s' (p::cs)

private def components (cells : List Cell) : List (List Cell) :=
  let sorted := cells.mergeSort fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1)
  let n := cells.length
  let (_,rev) := sorted.foldl (fun (state : CellSet × List (List Cell)) seed =>
    if state.1.contains seed then
      let (cs,after) := grow n [seed] (state.1.erase seed) []
      (after,cs :: state.2)
    else state) (cellSet cells, [])
  rev.reverse

private def firstMatch (g : Grid) (cells : List Cell) : Option (Frag × List Cell) := do
  let p::_::_ := cells | none
  let (x,y) := cells.foldl (fun (a,b) k => (min a k.1,min b k.2)) p
  let (right,bot) := cells.foldl (fun (a,b) k => (max a k.1,max b k.2)) p
  let w := right-x+1
  let h := bot-y+1
  let active := cellSet cells
  let locate := fun (k : Cell) => (k.1+x,k.2+y)
  let st ← library.find? fun s =>
    s.width ≤ w && s.height ≤ h && s.ink.all (fun (k,ch) =>
      let q := locate k
      charAt g q.1 q.2 == ch && active.contains q)
  return (placed (8*(x:Int)) (16*(y:Int)) st.frag, st.ink.map fun (k,_) => locate k)

private def recognize (g : Grid) (cs : List Cell) : List (Frag × List Cell) :=
  match firstMatch g cs with
  | none => []
  | some hit =>
    let consumed := cellSet hit.2
    let rest := cs.filter fun c => !(consumed.contains c)
    -- Matching is retried once per new component, not to a fixed point.
    hit :: (components rest).filterMap (firstMatch g)

/-- Recognize perimeters; leave independent local-glyph interpretation to the
    caller. Unconsumed coordinates retain their original order. -/
def detect (g : Grid) (cells : List (Nat × Nat)) : List Frag × List (Nat × Nat) :=
  let active := cells.filter (fun k => charAt g k.1 k.2 != ' ')
  let hits := (components active).flatMap (recognize g)
  if hits.isEmpty then ([], cells)
  else
    let used := cellSet (hits.flatMap Prod.snd)
    (hits.map Prod.fst, cells.filter fun c => !(used.contains c))

def recognizeAt (g : Grid) (cells : List (Nat × Nat)) : Option (Frag × List (Nat × Nat)) :=
  firstMatch g cells

end Bob.Patterns
