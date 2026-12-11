import Bahn.Types
namespace Bahn.WrapText
open Bahn.Types

-- Terminal cells, not UTF-8 bytes. Combining marks and selectors travel
-- with the preceding glyph; wide CJK and emoji take two cells.
private def cells (c : Char) : Nat :=
  let n := c.toNat
  let between := fun a b => a <= n && n <= b
  if between 0x300 0x36f || between 0x1ab0 0x1aff ||
     between 0x1dc0 0x1dff || between 0x200b 0x200f ||
     between 0x20d0 0x20ff || between 0xfe00 0xfe0f ||
     between 0xfe20 0xfe2f || n == 0xfeff then 0
  else if between 0x1100 0x115f || between 0x2329 0x232a ||
     between 0x2e80 0xa4cf || between 0xac00 0xd7a3 ||
     between 0xf900 0xfaff || between 0xfe10 0xfe19 ||
     between 0xfe30 0xfe6f || between 0xff01 0xff60 ||
     between 0xffe0 0xffe6 || between 0x1f300 0x1faff ||
     between 0x20000 0x3fffd then 2
  else 1

private inductive Mode
  | plain | esc | csi | osc | oscEsc

-- Keep a run of spaces separate until we know whether it spans a break.
private structure Piece where
  gap : Nat := 0
  body : String := ""
  cols : Nat := 0

private structure Scan where
  parts : List Piece := []
  cur : Piece := {}
  mode : Mode := .plain
  alnum : Bool := false
  afterDash : Bool := false

private def flush (s : Scan) : Scan :=
  if s.cur.body.isEmpty then s
  else { parts := s.cur :: s.parts }

private def control (s : Scan) (c : Char) (m : Mode) : Scan :=
  { s with mode := m, cur := { s.cur with body := s.cur.body.push c } }

-- Split overlong words into continuation-sized pieces before packing.
-- Always consume a whole character even if wider than the available room.
private def step (room : Nat) (s : Scan) (c : Char) : Scan :=
  match s.mode with
  | .esc => control s c (if c == '[' then .csi else if c == ']' then .osc else .plain)
  | .csi => control s c (if '@' <= c && c <= '~' then .plain else .csi)
  | .osc => control s c (if c == '\x07' then .plain else if c == '\x1b' then .oscEsc else .osc)
  | .oscEsc => control s c (if c == '\\' then .plain else .osc)
  | .plain =>
    if c == '\x1b' then control s c .esc
    else if c == ' ' then
      let t := flush s
      { t with cur := { gap := t.cur.gap + 1 } }
    else
      let n := cells c
      let a := c.isAlphanum || c.toNat >= 128
      let dash := c == '-' && s.alnum
      let t := if (s.afterDash && a) ||
          (n > 0 && s.cur.cols > 0 && s.cur.cols + n > room) then flush s else s
      { t with
        alnum := a
        afterDash := dash
        cur := { t.cur with body := t.cur.body.push c, cols := t.cur.cols + n } }

private def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

private structure Lines where
  done : List String := []
  row : String
  left : Nat

private def put (indent : String) (room : Nat) (ls : Lines) (p : Piece) : Lines :=
  let len := p.gap + p.cols
  if len <= ls.left || (ls.row.isEmpty && p.gap == 0) then
    { ls with row := ls.row ++ spaces p.gap ++ p.body, left := ls.left - len }
  else
    { done := ls.row :: ls.done, row := indent ++ p.body, left := room - p.cols }

def wrap (w : Wrap) (line : String) : List String :=
  match w.width with
  | none => [line]
  | some width =>
    if line.isEmpty then [""]
    else
      -- Bound padding allocations independently of command-line numbers.
      let first := min 4096 w.first
      let rest := min 4096 w.rest
      let room := max 1 (width - rest)
      let pieces := (flush (line.toList.foldl (step room) {})).parts.reverse
      let ls := pieces.foldl (put (spaces rest) room)
        { row := spaces first, left := width - first }
      (ls.row :: ls.done).reverse

end Bahn.WrapText
