import CapsLog.Types
import CapsLog.View.Theme
namespace CapsLog.View.Canvas
open CapsLog.View.Theme

structure Span where
  text : String
  ink : Ink := ""
  deriving Inhabited

abbrev Line := List Span
abbrev Block := List Line

def ink (code text : String) : Line := [⟨text, code⟩]
def plain (text : String) : Line := ink "" text
def rep (c : Char) (n : Nat) := String.ofList (List.replicate n c)
def spaces := rep ' '

private def between (n lo hi : Nat) := n >= lo && n <= hi

-- No content can introduce a terminal instruction. Replace rather than delete
-- controls so that two parts of a name separated by a control stay distinct.
def terminalControl (c : Char) : Bool := c.toNat < 32 || between c.toNat 0x7f 0x9f

def visible (c : Char) : Char :=
  let n := c.toNat
  if c == '\t' then ' '
  else if terminalControl c || n == 0xad ||
    between n 0x200b 0x200f || between n 0x2028 0x202e ||
    between n 0x2060 0x206f || n == 0x061c || n == 0xfeff ||
    between n 0xe0000 0xe007f then '?'
  else c

theorem visible_not_control (c : Char) : terminalControl (visible c) = false := by
  unfold visible
  dsimp only
  split
  · rfl
  split
  · rfl
  · rename_i h
    cases hc : terminalControl c with
    | false => rfl
    | true => simp [hc] at h

-- One cell for ASCII and known narrow scripts (ambiguous-width glyphs, in
-- particular box drawing, use the narrow terminal convention). Instead of
-- guessing one cell for an unfamiliar glyph, reserve two. This also bounds
-- emoji sequences on terminals that do not join them as a single glyph.
def cells (c : Char) : Nat :=
  let n := c.toNat
  if between n 0x300 0x36f then 0
  else if n < 0x1100 || between n 0x1160 0x22ff || between n 0x2500 0x259f ||
    between n 0x2800 0x28ff || between n 0xff61 0xffdc || between n 0xfb00 0xfdfd then 1
  else 2

private structure Cut where
  text : String
  rest : List Char
  vacant : Nat

private def cutAux (rev : List Char) (n : Nat) : List Char → Cut
  | [] => ⟨String.ofList rev.reverse, [], n⟩
  | c :: cs =>
    let safe := visible c
    let v := if rev.isEmpty && cells safe == 0 then '?' else safe
    let w := cells v
    if w <= n then cutAux (v :: rev) (n-w) cs
    else ⟨String.ofList rev.reverse, c :: cs, n⟩

private def trimLine (n : Nat) : Line → Line × Nat
  | [] => ([], n)
  | run :: rs =>
    let cut := cutAux [] n run.text.toList
    let out := if cut.text.isEmpty then [] else ink run.ink cut.text
    if !cut.rest.isEmpty then (out, cut.vacant) else
      let (tail, free) := trimLine cut.vacant rs
      (out ++ tail, free)

def crop (w : Nat) (ln : Line) : Line := (trimLine w ln).1

def fill (w : Nat) (ln : Line) : Line :=
  let (out, n) := trimLine w ln
  if n == 0 then out else out ++ plain (spaces n)

private def wrapAux (w : Nat) (cs : List Char) : Nat → List String
  | 0 => []
  | n+1 =>
    let cut := cutAux [] w cs
    if cut.rest.isEmpty then [cut.text]
    else if cut.text.isEmpty then "?" :: wrapAux w (cut.rest.drop 1) n
    else cut.text :: wrapAux w cut.rest n

def wrap (w h : Nat) (s : String) : List String :=
  if w == 0 then [] else wrapAux w s.toList h

private structure Glyphs where
  tl : Char
  tr : Char
  bl : Char
  br : Char
  hz : Char
  vt : Char

private def glyphs : Border → Glyphs
  | .light   => ⟨'┌','┐','└','┘','─','│'⟩
  | .dashed  => ⟨'┌','┐','└','┘','╌','╎'⟩
  | .heavy   => ⟨'┏','┓','┗','┛','━','┃'⟩
  | .double  => ⟨'╔','╗','╚','╝','═','║'⟩
  | .rounded => ⟨'╭','╮','╰','╯','─','│'⟩
  | .empty   => ⟨' ',' ',' ',' ',' ',' '⟩

def boxed (b : Border) (w h : Nat) : Bool := b != .empty && w >= 4 && h >= 3

def innerW (b : Border) (w h : Nat) := w - (if boxed b w h then 2 else 0)
def innerH (b : Border) (w h : Nat) := h - (if boxed b w h then 2 else 1)

def panel (b : Border) (w h : Nat) (title : String) (body : Block) (active := false) : Block := Id.run do
  if w == 0 || h == 0 then return []
  let color := if active then "1;96" else "36"
  let height := innerH b w h
  let width := innerW b w h
  let lines := body.toArray
  if !(boxed b w h) then
    return fill w (ink color title) :: (List.range height).map fun i => fill w (lines[i]?.getD [])
  let g := glyphs b
  let (label, vacant) := trimLine width (ink color (" " ++ title ++ " "))
  let top := ink color (String.singleton g.tl) ++ label ++ ink color (rep g.hz vacant ++ String.singleton g.tr)
  let bar := ink color (String.singleton g.vt)
  let middle := (List.range height).map fun i => bar ++ fill width (lines[i]?.getD []) ++ bar
  let bottom := ink color (String.singleton g.bl ++ rep g.hz width ++ String.singleton g.br)
  return top :: (middle ++ [bottom])

-- Only used on equally tall panes. Each pane already owns its cell budget.
def beside (a b : Block) : Block := List.zipWith (· ++ ·) a b

def scrollStart (size selected height : Nat) := min (size - height) (selected - height / 2)

def menu (b : Border) (w h : Nat) (title : String) (options : List String)
    (idx : Nat) (active : Bool) : Block :=
  let count := innerH b w h
  let start := scrollStart options.length idx count
  let visibleRows := (options.drop start |>.take count).zipIdx start
  let body := visibleRows.map fun (label, i) =>
    if i == idx then ink (if active then "1;7" else "1") ("> " ++ label)
    else plain ("  " ++ label)
  panel b w h title body active

private def esc := "\x1b["
private def reset := esc ++ "0m"

private def emitSpan (span : Span) : String :=
  if span.text.isEmpty || span.ink.isEmpty || !(span.ink.toList.all fun c => c.isDigit || c == ';') then
    span.text
  else esc ++ span.ink ++ "m" ++ span.text ++ reset

-- All screen text (including messages, filenames and title bars) passes the
-- same final crop/sanitizer. No newline after the bottom-right cell.
def draw (cols rows : Nat) (body : Block) : String :=
  if cols == 0 || rows == 0 then "" else
    let lines := (body.take rows).map fun ln => String.join ((crop cols ln).map emitSpan)
    reset ++ esc ++ "2J" ++ esc ++ "H" ++ String.intercalate "\r\n" lines

end CapsLog.View.Canvas
