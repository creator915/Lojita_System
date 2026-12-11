import Bob.Types
namespace Bob.Unicode

open Bob.Types

private def origin (x y : Nat) : Pt := ⟨Int.ofNat (8 * x), Int.ofNat (16 * y)⟩

private def pt (o : Pt) (x y : Int) : Pt := ⟨o.x + x, o.y + y⟩

private def stroke (o : Pt) (x y u v : Int) (cls : String := "solid") : Frag :=
  .line (pt o x y) (pt o u v) cls

private def nonAsciiSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 0x85 || n == 0xa0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) ||
    n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

-- The light and dashed lines actually drawn by the reference. Heavy variants generally remain text.
private def singleBox (o : Pt) (c : Char) : Option (List Frag) :=
  let l := fun x y u v => stroke o x y u v
  match c with
  | '─' => some [l 0 8 8 8]
  | '│' => some [l 4 0 4 16]
  | '┄' => some [stroke o 0 8 8 8 "broken"]
  | '┆' | '┊' | '╎' => some [stroke o 4 0 4 16 "broken"]
  | '┌' => some [l 4 8 8 8, l 4 8 4 16]
  | '┐' => some [l 0 8 4 8, l 4 8 4 16]
  | '└' => some [l 4 0 4 8, l 4 8 8 8]
  | '┘' => some [l 4 0 4 8, l 0 8 4 8]
  | '├' => some [l 4 0 4 16, l 4 8 8 8]
  | '┤' => some [l 4 0 4 16, l 0 8 4 8]
  | '┬' => some [l 0 8 8 8, l 4 8 4 16]
  | '┴' => some [l 4 0 4 8, l 0 8 8 8]
  | '┼' => some [l 4 0 4 16, l 0 8 8 8]
  | _ => none

-- The two horizontal rails are at y=8,12; the vertical rails are at x=2,6.
private def doubleBox (o : Pt) (c : Char) : Option (List Frag) :=
  let l := fun x y u v => stroke o x y u v
  match c with
  | '═' => some [l 0 8 8 8, l 0 12 8 12]
  | '║' => some [l 2 0 2 16, l 2 0 2 16, l 6 0 6 16]
  | '╒' => some [l 4 8 8 8, l 4 8 4 16, l 4 12 8 12]
  | '╓' => some [l 2 8 8 8, l 2 8 2 16, l 6 8 6 16]
  | '╔' => some [l 2 8 8 8, l 2 8 2 16, l 6 12 8 12, l 6 12 6 16]
  | '╕' => some [l 0 8 4 8, l 4 8 4 16, l 0 12 4 12]
  | '╖' => some [l 0 8 6 8, l 2 8 2 16, l 6 8 6 16]
  | '╗' => some [l 0 8 6 8, l 6 8 6 16, l 0 12 2 12, l 2 12 2 16]
  | '╘' => some [l 4 0 4 12, l 4 8 8 8, l 4 12 8 12]
  | '╙' => some [l 2 0 2 8, l 6 0 6 8, l 2 8 8 8]
  | '╚' => some [l 2 0 2 12, l 6 0 6 8, l 6 8 8 8, l 2 12 8 12]
  | '╛' => some [l 4 0 4 12, l 0 8 4 8, l 0 12 4 12]
  | '╜' => some [l 2 0 2 8, l 6 0 6 8, l 0 8 6 8]
  | '╝' => some [l 2 0 2 8, l 6 0 6 12, l 0 8 2 8, l 0 12 6 12]
  | '╞' => some [l 4 0 4 16, l 4 8 8 8, l 4 12 8 12]
  | '╟' => some [l 2 0 2 16, l 6 0 6 16, l 6 8 8 8]
  | '╠' => some [l 2 0 2 16, l 6 0 6 8, l 6 8 8 8, l 6 12 8 12, l 6 12 6 16]
  | '╡' => some [l 4 0 4 16, l 0 8 4 8, l 0 12 4 12]
  | '╢' => some [l 2 0 2 16, l 6 0 6 16, l 0 8 2 8]
  | '╣' => some [l 2 0 2 8, l 6 0 6 16, l 0 8 2 8, l 0 12 2 12, l 2 12 2 16]
  | '╤' => some [l 0 8 8 8, l 0 12 8 12, l 4 12 4 16]
  | '╥' => some [l 0 8 8 8, l 2 8 2 16, l 6 8 6 16]
  | '╦' => some [l 0 8 8 8, l 0 12 2 12, l 2 12 2 16, l 6 12 8 12, l 6 12 6 16]
  | '╧' => some [l 4 0 4 8, l 0 8 8 8, l 0 12 8 12]
  | '╨' => some [l 2 0 2 8, l 6 0 6 8, l 0 8 8 8]
  | '╩' => some [l 2 0 2 8, l 6 0 6 8, l 0 8 2 8, l 6 8 8 8, l 0 12 8 12]
  | '╪' => some [l 4 0 4 16, l 0 8 8 8, l 0 12 8 12]
  | '╫' => some [l 2 0 2 16, l 6 0 6 16, l 0 8 8 8]
  | '╬' => some [l 2 0 2 8, l 6 0 6 8, l 0 8 2 8, l 6 8 8 8, l 0 12 2 12, l 2 12 2 16, l 6 12 8 12, l 6 12 6 16]
  | _ => none

-- Rounded corners consist of an arc and a short vertical stem.
private def corners (o : Pt) (c : Char) : Option (List Frag) :=
  let l := fun x y u v => stroke o x y u v
  let p := pt o
  match c with
  | '╭' => some [.arc (p 8 8) (p 4 12) 4 false false, l 4 12 4 16]
  | '╮' => some [.arc (p 0 8) (p 4 12) 4 false true, l 4 12 4 16]
  | '╯' => some [l 4 0 4 4, .arc (p 4 4) (p 0 8) 4 false true]
  | '╰' => some [l 4 0 4 4, .arc (p 4 4) (p 8 8) 4 false false]
  | '╱' => some [l 8 0 0 16]
  | '╲' => some [l 0 0 8 16]
  | '╳' => some [l 0 0 8 16, l 8 0 0 16]
  | _ => none

-- Block fills, triangles and shape primitives. Both ▁ and ▇ start at y=2 in the reference.
private def shapes (o : Pt) (c : Char) : Option (List Frag) :=
  let l := fun x y u v => stroke o x y u v
  let p := pt o
  match c with
  | '▁' | '▇' => some [.rect (p 0 2) 8 14 0 "solid filled"]
  | '▂' => some [.rect (p 0 12) 8 4 0 "solid filled"]
  | '▃' => some [.rect (p 0 10) 8 6 0 "solid filled"]
  | '▄' => some [.rect (p 0 8) 8 8 0 "solid filled"]
  | '▅' => some [.rect (p 0 6) 8 10 0 "solid filled"]
  | '▆' => some [.rect (p 0 4) 8 12 0 "solid filled"]
  | '█' => some [.rect (p 0 0) 8 16 0 "solid filled"]
  | '▏' => some [l 2 0 2 16]
  | '▕' => some [l 6 0 6 16]
  | '□' => some [l 0 0 8 0, l 2 0 2 16, l 6 0 6 16, l 0 16 8 16]
  | '▪' => some [.rect (p 0 4) 8 8 0 "solid filled"]
  | '▲' | '▴' => some [.poly [p 0 12, p 4 0, p 8 12] "filled", l 4 12 4 16]
  | '△' => some [l 4 0 0 16, l 4 0 8 16, l 0 16 8 16]
  | '▶' | '▸' | '►' => some [.poly [p 0 4, p 8 8, p 0 12] "filled"]
  | '▼' | '▾' => some [l 4 0 4 4, .poly [p 0 4, p 8 4, p 4 16] "filled"]
  | '◀' | '◂' | '◄' => some [.poly [p 8 4, p 0 8, p 8 12] "filled"]
  | '◆' => some [.poly [p 0 8, p 4 4, p 8 8, p 4 12, p 0 8] "filled"]
  | '○' => some [.circ (p 4 8) 4 "nofill"]
  | '●' => some [.circ (p 4 8) 4 "filled"]
  | '◜' => some [.arc (p 8 0) (p 4 8) 8 false false, l 4 8 4 16]
  | '◝' => some [.arc (p 0 0) (p 4 8) 8 false true, l 4 8 4 16]
  | '◞' => some [l 4 0 4 8, .arc (p 4 8) (p 0 16) 8 false true]
  | '◟' => some [l 4 0 4 8, .arc (p 4 8) (p 8 16) 8 false false]
  | _ => none

-- Other classified non-ASCII characters. Visually similar characters not listed here remain text.
private def misc (o : Pt) (c : Char) : Option (List Frag) :=
  let l := fun x y u v => stroke o x y u v
  let p := pt o
  match c with
  | '¯' | '‾' => some [l 0 0 8 0]
  | '–' | '—' => some [l 0 8 8 8]
  | '∠' => some [l 8 0 0 16, l 0 16 8 16]
  | '≠' => some [l 8 0 0 16, l 0 6 8 6, l 0 10 8 10]
  | '⊕' => some [l 4 0 4 16, .circ (p 4 8) 4 "nofill", l 0 8 8 8]
  | '⋀' => some [l 4 0 0 16, l 4 0 8 16]
  | '⌊' => some [l 0 0 0 16, l 0 16 4 16]
  | '⤹' => some [.arc (p 8 4) (p 4 12) 4 false false, .poly [p 7 15, p 5 11, p 3 13] "filled"]
  | '⦵' => some [.circ (p 4 8) 4 "nofill", l 0 8 8 8]
  | '￮' => some [.circ (p 4 8) 2 "filled"]
  | _ => none

/-- Unconditional primitives before any inter-cell line joining, circle marking, or rectangle recognition.
The caller supplies the base-pixel origin of the cell. `none` means leave to the text/ASCII
renderer; a consumed Unicode whitespace cell gives `some []`. Context-only ’ is handled by
`rawGlyph` and `glyph`, not this table. -/
def atOrigin (c : Char) (o : Pt) : Option (List Frag) :=
  let n := c.toNat
  if n < 128 then none
  else if nonAsciiSpace c then some []
  else if n < 0x2500 || n ≥ 0x2600 then misc o c
  else if n < 0x2550 then singleBox o c
  else if n < 0x256d then doubleBox o c
  else if n < 0x2580 then corners o c
  else shapes o c

/-- Does this Unicode neighbor activate a ray of an ASCII `+` junction?
`(dx,dy)` points *from the junction to the neighbor*, in grid cells.
These ports test supporting line segments, not simply ink on the cell's border. -/
def feedsJunction (neighbor : Char) (dx dy : Int) : Bool :=
  if dx == -1 && dy == -1 then "╲╳".contains neighbor
  else if dx == 0 && dy == -1 then "⊕│┆┊┌┐├┤┬┼╎╒╕╞╡╤╪╭╮▲▴◜◝".contains neighbor
  else if dx == 1 && dy == -1 then "∠≠╱╳".contains neighbor
  else if dx == -1 && dy == 0 then "–—⊕─┄┌└├┬┴┼═╒╓╔╘╙╚╞╟╠╤╥╦╧╨╩╪╫╬⦵".contains neighbor
  else if dx == 1 && dy == 0 then "–—⊕─┄┐┘┤┬┴┼═╕╖╗╛╜╝╡╢╣╤╥╦╧╨╩╪╫╬⦵".contains neighbor
  else if dx == -1 && dy == 1 then "∠≠╱╳".contains neighbor
  else if dx == 0 && dy == 1 then "⊕│┆┊└┘├┤┴┼╎╘╛╞╡╧╪╯╰▼▾◞◟".contains neighbor
  else if dx == 1 && dy == 1 then "╲╳".contains neighbor
  else false

-- U+2019 is text in isolation. Curves appear when there is supporting ink in
-- two compatible directions (or a parenthesis ending at an upper corner).
-- Several curves can coexist; in particular, this is not a priority match.
private def curlyCorner (g : Grid) (x y : Int) (o : Pt) : Option (List Frag) :=
  let ch := fun dx dy => charAt g (x + dx) (y + dy)
  let port := fun dx dy (ascii : String) =>
    let c := ch dx dy
    ascii.contains c || feedsJunction c dx dy
  let nw := port (-1) (-1) "X\\"
  let up := port 0 (-1) "!#*+.:|"
  let ne := port 1 (-1) "X/"
  let w := port (-1) 0 "#*+-Oo~"
  let e := port 1 0 "#*+-Oo~"
  let parL := ch (-1) (-1) == '('
  let parR := ch 1 (-1) == ')'
  let floorBar := fun dx => "_□△∠".contains (ch dx (-1))
  let fullBar := fun dx => "#*+-Oo~─┄┬┴┼═╤╥╦╧╨╪╫–—⊕⦵".contains (ch dx 0)
  let l := fun b x1 y1 x2 y2 => if b then some (stroke o x1 y1 x2 y2) else none
  let a := fun b x1 x2 r sweep =>
    if b then some (Frag.arc (pt o x1 4) (pt o x2 8) r false sweep) else none
  let valley := nw && ne
  let topL := if valley then l true 0 0 4 8 else l (parL || (nw && (w || e))) 0 0 2 4
  let topR := if valley then l true 8 0 4 8 else l (parR || (ne && (w || e))) 8 0 6 4
  let fs : List Frag := List.filterMap id [
    topL, l (floorBar (-1) && fullBar 1) 0 0 8 8,
    l (up && (w || e)) 4 0 4 4, topR, l (floorBar 1 && fullBar (-1)) 8 0 0 8,
    a (nw && w) 2 0 3 true, a (parL || (nw && e)) 2 8 8 false,
    a (up && w) 4 0 4 true, a (up && e) 4 8 4 false,
    a (parR || (ne && w)) 6 0 8 true, a (ne && e) 6 8 3 false]
  if fs.isEmpty then none else some fs

/-- Raw fragments for a grid cell, including the context-sensitive U+2019 rule. -/
def rawGlyph (g : Grid) (x y : Nat) : Option (List Frag) :=
  let c := charAt g x y
  let o := origin x y
  if c == '’' then curlyCorner g x y o else atOrigin c o

private def mayDraw (c : Char) : Bool :=
  if c == '’' then true
  else if c.toNat < 128 then "!#+-|~_=<>/\\*oO.xXvV^'():,`[]".contains c
  else match atOrigin c ⟨0,0⟩ with
    | some (_ :: _) => true
    | _ => false

private def otherInk (g : Grid) (x y : Int) : Bool :=
  let ink := fun dx dy => mayDraw (charAt g (x + dx) (y + dy))
  ink (-1) (-1) || ink 0 (-1) || ink 1 (-1) ||
  ink (-1) 0 || ink 1 0 ||
  ink (-1) 1 || ink 0 1 || ink 1 1

/-- Render one unquoted grid cell. For a pass after whole-shape recognition, pass the
working grid with consumed cells blanked so they no longer support nearby corners. When □, ⊕, or ⦵ stands alone we can emit the
finished shape directly. In a diagram their constituent strokes/circles can be
claimed by neighbors, so those primitives are exposed for the downstream pass.
For an always-uncoalesced stream, use `rawGlyph` instead. -/
def glyph (g : Grid) (x y : Nat) : Option (List Frag) :=
  let o := origin x y
  let c := charAt g x y
  if (c == '□' || c == '⊕' || c == '⦵') && !otherInk g x y then
    match c with
    | '□' => some [.rect o 8 16 0 "solid nofill"]
    | '⊕' => some [stroke o 4 0 4 8 "solid end_marked_big_open_circle", stroke o 0 8 8 8]
    | _   => some [stroke o 0 8 4 8 "solid end_marked_big_open_circle"]
  else if c == '’' then curlyCorner g x y o
  else atOrigin c o

end Bob.Unicode
