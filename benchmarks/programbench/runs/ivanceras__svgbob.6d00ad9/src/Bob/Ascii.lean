import Bob.Types
namespace Bob.Ascii

open Bob.Types

/-- Coordinates in the rules below are relative to the upper-left corner of a cell. -/
private def p (x y : Int) : Pt := ⟨x, y⟩
private def ln (x y u v : Int) (cls := "solid") : Frag :=
  if v < y || (v == y && u < x) then .line (p u v) (p x y) cls
  else .line (p x y) (p u v) cls
private def ar (x y u v rad : Int) (sweep : Bool) : Frag :=
  .arc (p x y) (p u v) rad false sweep
private def tri (x y u v w h : Int) : Frag :=
  .poly [p x y, p u v, p w h] "filled"
private def emit (b : Bool) (a : α) : List α := if b then [a] else []
private def whenF (b : Bool) (as : List Frag) := if b then as else []

private structure Tile where
  c : Char
  n : Char
  ne : Char
  e : Char
  se : Char
  s : Char
  sw : Char
  w : Char
  nw : Char

private def tileAt (g : Grid) (x y : Int) : Tile :=
  ⟨charAt g x y,
   charAt g x (y-1), charAt g (x+1) (y-1), charAt g (x+1) y,
   charAt g (x+1) (y+1), charAt g x (y+1), charAt g (x-1) (y+1),
   charAt g (x-1) y, charAt g (x-1) (y-1)⟩

-- A stroke ending on an edge of the neighbor has stronger connectivity than
-- a punctuation glyph which only *can* terminate there. For example '+' joins
-- another '+', whereas ':' needs a vertical stroke in at least one neighbor.
private def westHi (c : Char) : Bool := "-~–—⊕⦵─┄┌└├┬┴┼═╒╓╔╘╙╚╞╟╠╤╥╦╧╨╩╪╫╬".contains c
private def eastHi (c : Char) : Bool := "-~–—⊕⦵─┄┐┘┤┬┴┼═╕╖╗╛╜╝╡╢╣╤╥╦╧╨╩╪╫╬".contains c
private def northHi (c : Char) : Bool := "|!:⊕◜◝│┆┊┌┐├┤┬┼╎╒╕╞╡╤╪╭╮▲▴".contains c
private def southHi (c : Char) : Bool := "|!:⊕◞◟│┆┊└┘├┤┴┼╎╘╛╞╡╧╪╯╰▼▾".contains c
private def westMed (c : Char) := westHi c || "+*#oO".contains c
private def eastMed (c : Char) := eastHi c || "+*#oO".contains c
private def northMed (c : Char) := northHi c || "+.*#".contains c
private def southMed (c : Char) := southHi c || "+'`*#".contains c
private def slashSig (c : Char) := "/X∠≠╱╳".contains c
private def backSig (c : Char) := "\\X╲╳".contains c

private def topArm := ln 4 0 4 8
private def botArm := ln 4 8 4 16
private def leftArm := ln 0 8 4 8
private def rightArm := ln 4 8 8 8
private def nwArm := ln 0 0 4 8
private def neArm := ln 8 0 4 8
private def swArm := ln 4 8 0 16
private def seArm := ln 4 8 8 16

private def joint (t : Tile) (weak : Bool) : List Frag :=
  let l := if weak then westMed t.w || ".,'`".contains t.w else westHi t.w && !("╚╟╠╩╬".contains t.w)
  let r := if weak then eastMed t.e || ".,'`".contains t.e else eastHi t.e
  let n := if weak then northMed t.n else northHi t.n
  let s := if weak then southMed t.s else southHi t.s
  emit l leftArm ++ emit r rightArm ++ emit n topArm ++ emit s botArm ++
    emit (backSig t.nw) nwArm ++ emit (slashSig t.ne) neArm ++
    emit (slashSig t.sw) swArm ++ emit (backSig t.se) seArm

private def horizontalArms (t : Tile) : List Frag :=
  emit (westHi t.w) leftArm ++ emit (eastHi t.e) rightArm

private def bar (t : Tile) : List Frag :=
  let n1 := backSig t.nw
  let n2 := slashSig t.ne
  let s1 := slashSig t.sw
  let s2 := backSig t.se
  let norm := !(t.nw == '\\' || t.ne == '/' || t.sw == '/' || t.se == '\\')
  emit norm (ln 4 0 4 16) ++
    whenF (n1 && n2) [nwArm, neArm, botArm] ++
    emit (s1 || s2) topArm ++ emit s1 swArm ++ emit s2 seArm ++ horizontalArms t ++
    emit (t.w == '_') (ln 0 16 4 16) ++ emit (t.e == '_') (ln 4 16 8 16) ++
    emit (t.nw == '_') (ln 0 0 4 0) ++ emit (t.ne == '_') (ln 4 0 8 0)

private def diagonal (t : Tile) (rise : Bool) : List Frag :=
  let turn := if rise then southHi t.s else t.s == '|'
  let branchS := if rise then turn else turn || (southMed t.s && t.s != '\'')
  let hi := if rise then 8 else 0
  let low := if rise then 0 else 8
  let base := if turn then ln hi 0 4 8 else ln hi 0 low 16
  [base] ++ emit branchS botArm ++ horizontalArms t

-- Underscore lies on the *boundary between rows*. It can reach the corner or
-- mid-edge of either of the cells at the same height on its left/right.
private def underscore (t : Tile) : List Frag :=
  let x : Int := if slashSig t.w then -8 else 0
  let u : Int := if backSig t.e then 16 else 8
  [ln x 16 u 16]

private def upStem := ln 4 0 4 4
private def downStem := ln 4 12 4 16
private def nwStem := ln 0 0 2 4
private def neStem := ln 8 0 6 4
private def seStem := ln 6 12 8 16
private def swStem := ln 2 12 0 16

private def circNode (t : Tile) (radius : Int) (filled : Bool) : List Frag :=
  let n := northHi t.n
  let s := southHi t.s
  let l := westHi t.w
  let r := eastHi t.e
  let nw := backSig t.nw
  let ne := slashSig t.ne
  let sw := slashSig t.sw
  let se := backSig t.se
  let showCirc := n || s || l || r || nw || ne || sw || se
  let circ : Frag := .circ (p 4 8) radius (if filled then "filled" else "nofill")
  emit showCirc circ ++
    emit (filled && westMed t.w) leftArm ++ emit (filled && eastMed t.e) rightArm ++
    emit n upStem ++ emit s downStem ++ emit nw nwStem ++ emit ne neStem ++
    emit sw swStem ++ emit se seStem

private def squareNode (t : Tile) : List Frag :=
  let n := northMed t.n
  let s := southMed t.s
  let nw := backSig t.nw
  let ne := slashSig t.ne
  let sw := slashSig t.sw
  let se := backSig t.se
  emit (n || s || westMed t.w || eastMed t.e) (.rect (p 0 4) 8 8 0 "solid filled") ++
    emit (nw || ne || sw || se) (.poly [p 7 12, p 7 4, p 1 4, p 1 12] "filled") ++
    emit n upStem ++ emit s downStem ++ emit nw nwStem ++ emit ne neStem ++
    emit sw swStem ++ emit se seStem

private def horizArrow (t : Tile) (left : Bool) : List Frag :=
  let tail := if left then eastMed t.e || ".'<".contains t.e else westMed t.w || ".`>".contains t.w
  let openTip := if left then westMed t.w else eastMed t.e
  let x : Int := if left then 8 else 0
  let u : Int := 8 - x
  let mainTail := if left then eastMed t.e else westMed t.w
  emit tail (tri x 4 u 8 x 12) ++ whenF (openTip && !mainTail) [ln x 4 u 8, ln u 8 x 12]

private def upArrow (t : Tile) : List Frag :=
  let s := southMed t.s
  let sl := slashSig t.sw
  let sr := backSig t.se
  let outline := (northMed t.n && !s) || (t.sw == '/' && t.se == '\\')
  whenF outline [ln 4 0 0 16, ln 4 0 8 16] ++
    whenF s [tri 0 12 4 0 8 12, downStem] ++
    whenF (sl && t.se != '\\') [tri (-1) 12 6 4 6 15, swStem] ++
    whenF (sr && t.sw != '/') [tri 9 12 2 4 2 15, seStem]

private def downArrow (t : Tile) : List Frag :=
  let n := northMed t.n
  let outline := southMed t.s && (!n || t.c == 'V')
  whenF outline [ln 0 0 4 16, ln 8 0 4 16] ++
    whenF n [tri 0 4 8 4 4 16, upStem] ++
    whenF (backSig t.nw) [tri (-1) 4 6 12 6 1, nwStem] ++
    whenF (slashSig t.ne) [tri 9 4 2 12 2 1, neStem] ++
    emit (t.nw == '.') (tri 0 4 8 8 4 0) ++ emit (t.ne == '.') (tri 8 4 0 8 4 0)

/-- The marks used as corners are directional. Comma and grave accent are
restricted to the two left-hand corners. Dot and apostrophe support both. -/
private def upperCorner (t : Tile) (both : Bool) : List Frag := Id.run do
  let l := both && westMed t.w
  let r := eastMed t.e
  let s := southMed t.s
  let n := northMed t.n
  let sl := slashSig t.sw
  let sr := backSig t.se
  let mut fs : List Frag := []
  if (l || r) && s || (both && southHi t.s) then fs := downStem :: fs
  if l && s then fs := ar 0 8 4 12 4 true :: fs
  if r && s then fs := ar 8 8 4 12 4 false :: fs
  -- A shallower turn to a neighboring column, at an offset of one cell.
  if both && r && southMed t.sw then fs := [rightArm, ar 4 8 (-4) 16 8 false] ++ fs
  if both && l && southMed t.se && t.se != '`' then fs := [leftArm, ar 4 8 12 16 8 true] ++ fs
  if r && sl || l && sl || (both && n && sl) || t.sw == '(' then fs := swStem :: fs
  if both && ((r || l || n) && sr || t.se == ')') then fs := seStem :: fs
  if r && sl || t.sw == '(' then fs := ar 8 8 2 12 8 false :: fs
  if l && sr || (both && t.se == ')') then fs := ar 0 8 6 12 8 true :: fs
  if both && r && sr then fs := ar 8 8 6 12 3 false :: fs
  if both && l && sl then fs := ar 0 8 2 12 3 true :: fs
  if both && n && (sl || sr) then
    fs := upStem :: fs
    if sl then fs := ar 4 4 2 12 16 true :: fs
    if sr then fs := ar 4 4 6 12 16 false :: fs
  if both && sl && sr then fs := [swArm, seArm] ++ fs
  if both && sl && slashSig t.ne then fs := ln 8 0 0 16 :: fs
  if both && t.w == '_' && r then fs := ln 8 8 0 16 :: fs
  if both && t.e == '_' && l then fs := ln 0 8 8 16 :: fs
  if both && sl && t.e == '\'' then fs := ar 16 0 0 16 32 false :: fs
  if both && sr && "'`".contains t.w then fs := ar (-8) 0 8 16 32 true :: fs
  if both && t.sw == '\'' && t.e == '\'' then fs := ln 12 0 (-4) 16 "broken" :: fs
  if both && t.se == '`' && t.w == '`' then fs := ln (-4) 0 12 16 "broken" :: fs
  return fs

private def lowerCorner (t : Tile) (both : Bool) : List Frag := Id.run do
  let l := both && westMed t.w
  let r := eastMed t.e
  let n := northMed t.n || (!both && t.n == ',')
  let nl := backSig t.nw
  let nr := slashSig t.ne
  let mut fs : List Frag := []
  if n && (l || r) || (both && northHi t.n) then fs := upStem :: fs
  if l && n then fs := ar 4 4 0 8 4 true :: fs
  if r && n then fs := ar 4 4 8 8 4 false :: fs
  if both && r && northMed t.nw then fs := [rightArm, ar (-4) 0 4 8 8 false] ++ fs
  if both && l && northMed t.ne then fs := [leftArm, ar 12 0 4 8 8 true] ++ fs
  if (l || r) && nl || t.nw == '(' then fs := nwStem :: fs
  if both && ((l || r) && nr || t.ne == ')') then fs := neStem :: fs
  if r && nl || t.nw == '(' then fs := ar 2 4 8 8 8 false :: fs
  if l && nr || (both && t.ne == ')') then fs := ar 6 4 0 8 8 true :: fs
  if both && l && nl then fs := ar 2 4 0 8 3 true :: fs
  if both && r && nr then fs := ar 6 4 8 8 3 false :: fs
  if both && nl && nr then fs := [nwArm, neArm] ++ fs
  if r && t.nw == '_' then fs := ln 0 0 8 8 :: fs
  if l && t.ne == '_' then fs := ln 8 0 0 8 :: fs
  if !both && t.nw == '\\' && t.e == '.' then fs := ar 0 0 16 16 32 false :: fs
  if both && t.ne == '/' && t.w == '.' then fs := ar 8 0 (-8) 16 32 true :: fs
  if t.nw == '.' && t.e == '.' then fs := ln (-4) (-8) 12 8 "broken" :: fs
  if both && t.ne == '.' && t.w == '.' then fs := ln 12 (-8) (-4) 8 "broken" :: fs
  return fs

private def parenthesis (t : Tile) (right : Bool) : List Frag :=
  let n := northMed t.n
  let s := southMed t.s
  let centred := if right then n && s else s
  let u : Int := if right then 0 else 8
  emit centred (ar 4 0 4 16 12 right) ++
    emit (!n && !s) (ar u 0 u 16 16 right) ++
    emit (westMed t.w && eastMed t.e) (ln 0 8 8 8)

private def parts (t : Tile) : List Frag :=
  match t.c with
  | '-' => [ln 0 8 8 8]
  | '~' => [ln 0 8 8 8 "broken"]
  | '=' => [ln 0 6 8 6, ln 0 10 8 10]
  | '_' => underscore t
  | '|' => bar t
  | ':' | '!' => emit (northHi t.n || southHi t.s) (ln 4 0 4 16 "broken")
  | '/' => diagonal t true
  | '\\' => diagonal t false
  | '+' => joint t true
  | 'X' => joint t false
  | '#' => squareNode t
  | '*' => circNode t 3 true
  | 'o' => circNode t 3 false
  | 'O' => circNode t 4 false
  | '<' => horizArrow t true
  | '>' => horizArrow t false
  | '^' => upArrow t
  | 'v' | 'V' => downArrow t
  | '.' => upperCorner t true
  | ',' => upperCorner t false
  | '\'' => lowerCorner t true
  | '`' => lowerCorner t false
  | '(' => parenthesis t false
  | ')' => parenthesis t true
  | _ => []

-- Fragments within a cell are visited top-to-bottom. This is observable when
-- several potential connectors can be fused with the same endpoint marker.
private def sortKey : Frag → Int × Int × Int × Int
  | .line a b _ | .arc a b .. => (a.y, a.x, b.y, b.x)
  | .circ a r _ => (a.y-r, a.x-r, a.y+r, a.x+r)
  | .rect a w h _ _ => (a.y, a.x, a.y+h, a.x+w)
  | .poly (a :: b :: _ :: []) _ => (4, a.x, b.y, b.x)
  | .poly (a :: b :: _ ) _ => (min a.y b.y, a.x, b.y, b.x)
  | .poly _ _ => (0, 0, 0, 0)
  | .text a _ => (a.y, a.x, a.y, a.x)

private def ordered (a b : Frag) : Bool :=
  let (ay, ax, av, au) := sortKey a
  let (byy, bx, bv, bu) := sortKey b
  ay < byy || (ay == byy && (ax < bx || (ax == bx && (av < bv || (av == bv && au ≤ bu)))))

private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 ||
    n == 0x202F || n == 0x205F || n == 0x3000

private def shift (dx dy : Int) (q : Pt) : Pt := p (q.x + dx) (q.y + dy)
private def place (dx dy : Int) : Frag → Frag
  | .line a b c => .line (shift dx dy a) (shift dx dy b) c
  | .arc a b rad la sw => .arc (shift dx dy a) (shift dx dy b) rad la sw
  | .poly ps c => .poly (ps.map (shift dx dy)) c
  | .circ a r c => .circ (shift dx dy a) r c
  | .rect a w h rx c => .rect (shift dx dy a) w h rx c
  | .text a s => .text (shift dx dy a) s

/-- Translate one cell's ASCII strokes into base-pixel drawing coordinates.
No matching pieces means the caller should process the character as text. -/
def glyph (g : Grid) (x y : Nat) : Option (List Frag) :=
  let t := tileAt g x y
  if whitespace t.c then some []
  else match parts t with
    | [] => none
    | fs => some ((fs.eraseDups.mergeSort ordered).map (place (8 * (x : Int)) (16 * (y : Int))))

end Bob.Ascii
