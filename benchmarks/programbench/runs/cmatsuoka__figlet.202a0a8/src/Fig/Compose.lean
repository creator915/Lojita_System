import Fig.Types
namespace Fig.Compose

open Fig.Types

def rtl (cfg : Config) (font : Font) : Bool :=
  match cfg.direction with
  | .auto => font.rtl
  | .ltr => false
  | .rtl => true

private inductive Spacing where
  | full
  | kern
  | smush (rules : Nat)

private def fromMask (m : Nat) : Spacing :=
  if m.testBit 7 then .smush (m &&& 63)
  else if m.testBit 6 then .kern
  else .full

private def spacing (cfg : Config) (font : Font) : Spacing :=
  match cfg.layout with
  | .font => fromMask font.layout
  | .full => .full
  | .kern => .kern
  | .universal => .smush 0
  | .force => .smush (font.layout &&& 63)
  | .explicit n =>
    if n < -1 then fromMask font.layout
    else if n == -1 then .full
    else if n == 0 then .kern
    else .smush (n.toNat &&& 63)

private def rank : Char → Nat
  | '\x00' | '|' => 1
  | '/' | '\\' => 2
  | '[' | ']' => 3
  | '{' | '}' => 4
  | '(' | ')' => 5
  | '<' | '>' => 6
  | _ => 0

private def opposite : Char → Char → Bool
  | '[', ']' | ']', '[' | '{', '}' | '}', '{' | '(', ')' | ')', '(' => true
  | _, _ => false

-- l and r are visible cells in *spatial* order, including in RTL text.
private def smush (rules : Nat) (hb : Char) (incomingOnLeft : Bool) (l r : Char) :
    Option Char :=
  if rules == 0 then
    if l == hb then some r
    else if r == hb || incomingOnLeft then some l
    else some r
  else if l == hb || r == hb then
    if rules.testBit 5 && l == r then some hb else none
  else if rules.testBit 0 && l == r then some l
  else
    let a := rank l
    let b := rank r
    if rules.testBit 1 && l == '_' && b != 0 then some r
    else if rules.testBit 1 && r == '_' && a != 0 then some l
    else if rules.testBit 2 && a != 0 && b != 0 && a != b then
      if a > b then some l else some r
    else if rules.testBit 3 && opposite l r then some '|'
    else if rules.testBit 4 then
      match l, r with
      | '/', '\\' => some '|'
      | '\\', '/' => some 'Y'
      | '>', '<' => some 'X'
      | _, _ => none
    else none

private abbrev Collision := Char → Char → Option Char

private def width (rows : Glyph) (_height : Nat) : Nat := (rows.getD 0 #[]).size

-- Count only up to the overlap still under consideration.  Missing cells
-- in ragged rows are padding on the right, never extra leading padding.
private def trailing (row : Row) (width bound : Nat) : Nat :=
  let rec loop (n edge count : Nat) : Nat :=
    match n with
    | 0 => count
    | k+1 =>
      if row.getD (edge - 1) ' ' == ' ' then loop k (edge - 1) (count + 1)
      else count
  loop (min bound width) width 0

private def leading (row : Row) (width bound : Nat) : Nat :=
  let rec loop (n i : Nat) : Nat :=
    match n with
    | 0 => i
    | k+1 => if row.getD i ' ' == ' ' then loop k (i + 1) else i
  loop (min bound width) 0

private def rowOverlap (collide : Collision) (l r : Row) (lw rw bound : Nat) : Nat :=
  let t := trailing l lw bound
  if t == bound then bound
  else
    let p := leading r rw (bound - t)
    let fit := t + p
    if fit < bound && t < lw && p < rw &&
        (collide (l.getD (lw - 1 - t) ' ') (r.getD p ' ')).isSome then fit + 1
    else fit

private def pad (r : Row) (width : Nat) : Row :=
  if r.size < width then r ++ Array.replicate (width - r.size) ' ' else r

private def mergeRow (collide : Collision) (left right : Row) (lw rw overlap : Nat) :
    Row := Id.run do
  let l := pad left lw
  let r := pad right rw
  if overlap == 0 then return l ++ r
  -- In the first glyph in particular the overlap may exceed the width
  -- of the composed line: crop that part of the incoming outer margin.
  let keep := lw - overlap
  let skip := overlap - lw
  let both := min (lw - keep) (rw - skip)
  let mut out := l.extract 0 keep
  for j in [:both] do
    let a := l.getD (keep + j) ' '
    let b := r.getD (skip + j) ' '
    let c := if a == ' ' then b else if b == ' ' then a else (collide a b).getD a
    out := out.push c
  return out ++ r.extract (skip + both) rw

-- A short interior row still uses the first row's overlap positions.
-- Keep its actual end (rather than padding the string), then concatenate
-- the suffix not involved in the overlap.
private def mergeShort (collide : Collision) (left right : Row) (lw overlap : Nat) : Row := Id.run do
  if overlap == 0 then return left ++ right
  let mut dst := left
  let stop := Char.ofNat 0
  let skip := overlap - lw
  for j in [skip:overlap] do
    let i := lw + j - overlap
    if i > dst.size then break
    let a := dst.getD i stop
    let b := right.getD j stop
    let c := if a == ' ' then b else if b == ' ' then a else (collide a b).getD stop
    if c == stop then
      dst := dst.extract 0 i
      break
    else if i == dst.size then dst := dst.push c
    else dst := dst.setIfInBounds i c
  return dst ++ right.extract overlap right.size

/-- Append a raw glyph in print order.  A single overlap distance, limited
by every row, keeps columns aligned throughout the returned rectangle. -/
def add (cfg : Config) (font : Font) (line : Glyph) (prevWidth : Nat) (g : Glyph) :
    Glyph := Id.run do
  let h := font.height
  let oldW := width line h
  let newW := width g h
  let backwards := rtl cfg font
  let (l, lw, r, rw) :=
    if backwards then (g, newW, line, oldW) else (line, oldW, g, newW)
  let mode := spacing cfg font
  let collide : Collision := match mode with
    | .smush rules =>
      if prevWidth > 1 && newW > 1 then smush rules font.hardblank backwards
      else fun _ _ => none
    | _ => fun _ _ => none
  let mut overlap := match mode with
    | .full => 0
    | _ => if backwards then min newW oldW else newW
  for i in [:h] do
    if overlap == 0 then break
    overlap := rowOverlap collide (l.getD i #[]) (r.getD i #[]) lw rw overlap
  let mut result := #[]
  for i in [:h] do
    let a := l.getD i #[]
    let b := r.getD i #[]
    let joined := if a.size == lw && b.size == rw then mergeRow collide a b lw rw overlap
      else mergeShort collide a b lw overlap
    result := result.push joined
  return result

end Fig.Compose
