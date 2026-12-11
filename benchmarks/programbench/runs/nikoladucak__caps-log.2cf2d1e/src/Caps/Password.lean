import Caps.Types
namespace Caps.Password

-- A background row is SGR-styled text, not a raw byte grid. Parse it into
-- cells before compositing: cutting a string at a byte/CSI boundary is not
-- the same as cutting a row at a screen column.
private def esc := "\x1b["
private def sgr (s : String) := esc ++ s ++ "m"

private structure Ink where
  bold : Bool := false
  dim : Bool := false
  italic : Bool := false
  under : Bool := false
  blink : Bool := false
  rev : Bool := false
  strike : Bool := false
  fg : String := "39"
  bg : String := "49"
  deriving BEq, Inhabited

private structure Cell where
  c : Char := ' '
  ink : Ink := {}
  deriving Inhabited

private abbrev Row := Array Cell
private abbrev Grid := Array Row
private def cell (row : Row) (x : Nat) : Cell := row[x]?.getD {}
private def rowAt (g : Grid) (y : Nat) : Row := g[y]?.getD #[]
private def glyph (g : Grid) (x y : Nat) : Char := (cell (rowAt g y) x).c
private def plain (r : Row) : String := String.ofList (r.toList.map Cell.c)

private def setCodes (a : Ink) : List Nat → Ink
  | [] => a
  | 38 :: 5 :: n :: ns => setCodes {a with fg := "38;5;" ++ toString n} ns
  | 48 :: 5 :: n :: ns => setCodes {a with bg := "48;5;" ++ toString n} ns
  | 38 :: 2 :: r :: g :: b :: ns =>
      setCodes {a with fg := String.intercalate ";" (["38", "2"] ++ [r,g,b].map toString)} ns
  | 48 :: 2 :: r :: g :: b :: ns =>
      setCodes {a with bg := String.intercalate ";" (["48", "2"] ++ [r,g,b].map toString)} ns
  | n :: ns =>
    let b : Ink := match n with
      | 0  => {}
      | 1  => {a with bold := true}
      | 2  => {a with dim := true}
      | 3  => {a with italic := true}
      | 4  => {a with under := true}
      | 5  => {a with blink := true}
      | 7  => {a with rev := true}
      | 9  => {a with strike := true}
      | 22 => {a with bold := false, dim := false}
      | 23 => {a with italic := false}
      | 24 => {a with under := false}
      | 25 => {a with blink := false}
      | 27 => {a with rev := false}
      | 29 => {a with strike := false}
      | _  =>
        if (30 ≤ n && n ≤ 39) || (90 ≤ n && n ≤ 97) then {a with fg := toString n}
        else if (40 ≤ n && n ≤ 49) || (100 ≤ n && n ≤ 107) then {a with bg := toString n}
        else a
    setCodes b ns

private inductive Scan where
  | normal
  | escape
  | csi (params : String)

private def scanRow (cs : List Char) (state : Scan) (a : Ink) (out : Row) : Row :=
  match cs with
  | [] => out
  | c :: rest => match state with
    | .normal =>
      if c == '\x1b' then scanRow rest .escape a out
      else if c.toNat < 32 then scanRow rest .normal a out
      else scanRow rest .normal a (out.push ⟨c, a⟩)
    | .escape => scanRow rest (if c == '[' then .csi "" else .normal) a out
    | .csi params =>
      if c == 'm' then
        let ns := (params.splitOn ";").map (fun n => n.toNat?.getD 0)
        scanRow rest .normal (setCodes a ns) out
      else if c.toNat ≥ 64 && c.toNat ≤ 126 then scanRow rest .normal a out
      else scanRow rest (.csi (params.push c)) a out

private def parseGrid (s : String) (cols rows : Nat) : Grid := Id.run do
  let lines := (s.splitOn "\n").toArray
  let mut g := #[]
  for y in [:rows] do
    let r := scanRow ((lines[y]?.getD "").toList) .normal {} #[]
    g := g.push ((r.extract 0 cols) ++ Array.replicate (cols-r.size) ({} : Cell))
  return g

private def toggle (before after : Bool) (on off : String) :=
  if before == after then "" else sgr (if after then on else off)

private def inkDiff (a b : Ink) : String := Id.run do
  let mut s := ""
  if a.bold != b.bold || a.dim != b.dim then
    if (a.bold && !b.bold) || (a.dim && !b.dim) then s := s ++ sgr "22"
    if b.bold then s := s ++ sgr "1"
    if b.dim then s := s ++ sgr "2"
  s := s ++ toggle a.italic b.italic "3" "23" ++ toggle a.under b.under "4" "24"
        ++ toggle a.blink b.blink "5" "25" ++ toggle a.rev b.rev "7" "27"
        ++ toggle a.strike b.strike "9" "29"
  if a.fg != b.fg || a.bg != b.bg then s := s ++ sgr b.fg ++ sgr b.bg
  return s

private def printRow (r : Row) : String := Id.run do
  let mut a : Ink := {}
  let mut s := ""
  for p in r do
    if p.ink != a then s := s ++ inkDiff a p.ink
    s := s.push p.c
    a := p.ink
  return s ++ inkDiff a {}

private def printGrid (g : Grid) := String.intercalate "\r\n" (g.toList.map printRow)

-- Identify the panels by their actual borders; narrow screens can clip the
-- list options, and wide screens center the whole annual layout in a margin.
private structure Panels where
  top : Nat
  left : Nat
  tags : Nat
  cal : Nat
  stop : Nat

private def findPanels (g : Grid) : Option Panels := Id.run do
  for y in [:g.size] do
    let row := rowAt g y
    let txt := plain row
    if txt.contains "╭Sec" && txt.contains "╭Tag" then
      let starts := (List.range row.size).filter (fun x => (cell row x).c == '╭')
      if let l :: t :: k :: _ := starts then
        let stop := (List.range g.size).find? (fun j => j > y && glyph g l j == '╰')
        return some ⟨y, l, t, k, stop.getD g.size⟩
  return none

private def previewBox (g : Grid) (p : Panels) : Option (Nat × Nat) := Id.run do
  for y in [p.stop+1:g.size] do
    let r := rowAt g y
    if (cell r p.left).c == '╭' then
      if let some x := (List.range r.size).find? (fun i => i > p.cal && (cell r i).c == '╮') then
        return some (y, x)
  return none

private def dimInk : Ink := {dim := true}

-- Before authentication there are no loaded options, selected section/tag,
-- or dated preview. This conversion also accepts already-empty panels.
private def preGrid (g : Grid) : Grid := Id.run do
  let some p := findPanels g | return g
  let prev := previewBox g p
  let mut out := g
  for y in [p.top:g.size] do
    let mut r := rowAt g y
    if y ≤ p.stop then
      for x in [p.left:p.cal] do
        let edge := y == p.top || y == p.stop || x == p.left || x+1 == p.tags ||
                    x == p.tags || x+1 == p.cal
        let c := if edge then (cell r x).c else ' '
        r := r.setIfInBounds x ⟨c, dimInk⟩
    if let some (start, right) := prev then
      if y > start && (cell r p.left).c == '│' && (cell r right).c == '│' then
        let label := "log preview".toList.toArray
        for x in [p.left+1:right] do
          let c := if y == start+1 then label[x-(p.left+1)]?.getD ' ' else ' '
          r := r.setIfInBounds x ⟨c, dimInk⟩
    out := out.setIfInBounds y r
  return out


/-- Annual rows of the locked repository before the modal opens (no cursor or terminal controls beyond SGR). -/
def prepare (background : String) (cols rows : Nat) : String :=
  printGrid (preGrid (parseGrid background cols rows))


private def title := "Enter password for log files:".toList.toArray
private def submitLabel := "Submit".toList.toArray

private structure Layout where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  fieldX : Nat
  fieldW : Nat
  n : Nat
  caret : Nat
  button : Bool

-- Caret is a byte offset. A focused editor with its caret past the final
-- bullet needs a trailing space to hold the cursor. The button stretches to
-- the field width; both grow the enclosing dialog past its minimum width.
private def layoutAt (cols rows n caret : Nat) (button : Bool) : Layout := Id.run do
  let caret := min n caret
  let field := max 8 (n + (if n == caret then 1 else 0))
  let w := min cols ((max field title.size) + 2)
  let h := min rows 8
  let x := (cols-w)/2
  let y := (rows-h)/2
  let fieldW := min (w-2) field
  return ⟨x, y, w, h, x+1+(w-2-fieldW)/2, fieldW, n, caret, button⟩

private def layout (cols rows : Nat) (input : String) (button : Bool) : Layout :=
  layoutAt cols rows input.utf8ByteSize input.utf8ByteSize button

private def inBox (p : Layout) (x y : Nat) : Bool :=
  x ≥ p.x && x < p.x+p.w && y ≥ p.y && y < p.y+p.h

private def editorInk (p : Layout) : Ink :=
  {dim := p.n == 0, rev := !p.button, fg := "97"}

private def dialogCell (p : Layout) (x y : Nat) : Cell := Id.run do
  let dx := x-p.x
  let dy := y-p.y
  if p.h < 2 || p.w < 2 then return {}
  if dy == 0 then return ⟨if dx == 0 then '╭' else if dx+1 == p.w then '╮' else '─', {}⟩
  if dy+1 == p.h then return ⟨if dx == 0 then '╰' else if dx+1 == p.w then '╯' else '─', {}⟩
  if dx == 0 || dx+1 == p.w then return ⟨'│', {}⟩
  if dy == 1 then return ⟨title[dx-1]?.getD ' ', {}⟩
  if dy == 2 then return ⟨'─', {}⟩
  if x < p.fieldX || x ≥ p.fieldX + p.fieldW then return {}
  let i := x - p.fieldX
  if dy == 3 then
    let bullets := if !p.button && p.caret == p.n then min p.n (p.fieldW-1) else min p.n p.fieldW
    return ⟨if i < bullets then '•' else ' ', editorInk p⟩
  let btnH := p.h-5
  if btnH < 2 || p.fieldW < 2 then return {}
  let a : Ink := {rev := p.button}
  if dy == 4 then return ⟨if i == 0 then '┌' else if i+1 == p.fieldW then '┐' else '─', a⟩
  if dy+2 == p.h then return ⟨if i == 0 then '└' else if i+1 == p.fieldW then '┘' else '─', a⟩
  return ⟨if i == 0 || i+1 == p.fieldW then '│' else submitLabel[i-1]?.getD ' ', a⟩

private def shade (p : Cell) : Cell :=
  {p with ink := {p.ink with dim := true, fg := if p.ink.fg == "39" then "38;5;59" else p.ink.fg}}

-- The reference joins straight segments to adjoining perpendicular
-- segments, but not to the curved corners of an adjacent box. A tee
-- already in the annual raster has a primary line and a joined branch;
-- rebuild the joins in the one-cell halo as well as inside the dialog.
private def stroke : Char → Char
  | '┬' | '┴' => '─'
  | '├' | '┤' => '│'
  | c => c

private def joinAt (g : Grid) (x y : Nat) (c : Char) : Char :=
  match stroke c with
  | '─' =>
    let up := y > 0 && stroke (glyph g x (y-1)) == '│'
    let dn := stroke (glyph g x (y+1)) == '│'
    if up && dn then '┼' else if up then '┴' else if dn then '┬' else '─'
  | '│' =>
    let l := x > 0 && stroke (glyph g (x-1) y) == '─'
    let r := stroke (glyph g (x+1) y) == '─'
    if l && r then '┼' else if l then '┤' else if r then '├' else '│'
  | _ => c

private def raster (g : Grid) (p : Layout) : Grid := Id.run do
  let mut layers : Grid := #[]
  for y in [:g.size] do
    let row := rowAt g y
    let mut r : Row := #[]
    for x in [:row.size] do
      let px := if inBox p x y then dialogCell p x y else shade (cell row x)
      r := r.push px
    layers := layers.push r
  let mut image := layers
  for y in [p.y-1:min g.size (p.y+p.h+1)] do
    let mut r := rowAt layers y
    for x in [p.x-1:min r.size (p.x+p.w+1)] do
      let q := cell r x
      let corner := (x < p.x || x ≥ p.x+p.w) && (y < p.y || y ≥ p.y+p.h)
      if !corner then
        r := r.setIfInBounds x {q with c := joinAt layers x y q.c}
    image := image.setIfInBounds y r
  return image

private def dir (d : String) (n : Nat) : String :=
  if n == 0 then "" else esc ++ toString n ++ d

private def rise (rows : Nat) : String :=
  "\r" ++ String.join (List.replicate (rows-1) (esc ++ "1A"))

private structure Cursor where
  x : Nat
  y : Nat
  visible : Bool := false

private def dialogCursor (p : Layout) : Cursor :=
  let visible := p.n != 0 && !p.button
  -- With no visible caret the focus cursor is the bottom right corner
  -- of the focused component (the textbox or the entire Submit button).
  let textW := p.n + (if p.caret == p.n then 1 else 0)
  let scroll := min (textW-p.fieldW) (p.caret-(p.fieldW-1)/2)
  let cx := if visible then p.fieldX + p.caret-scroll else p.fieldX+p.fieldW-1
  let cy := p.y + min (if p.button then 6 else 3) (p.h-2)
  ⟨cx, cy, visible⟩

private def position (cols rows : Nat) (c : Cursor) : String :=
  dir "A" (rows-1-c.y) ++ dir "D" (cols-1-c.x) ++
    (if c.visible then esc ++ "?25h" ++ esc ++ "5 q" else esc ++ "?25l") ++ "\x00"

private def unwind (cols rows : Nat) (c : Cursor) : String :=
  dir "B" (rows-1-c.y) ++ dir "C" (cols-1-c.x)

private def termOff := "\x1b[?1006l\x1b[?1015l\x1b[?1003l\x1b[?1000l\x1b[?7h\x1b[?1049l\x1b[?25h\x1b[1 q\x00\r"

-- Find the focused calendar week before the password panel has any focus.
-- Its invisible cursor is at the right of the first 3-column day cell in
-- the week. Tiny widths sometimes clip out today's red day entirely.
private def weekStart (r : Row) (x : Nat) : Nat :=
  ((List.range x).reverse.find? (fun i => (cell r i).c == '│')).getD 0

private def monthNames :=
  #["January", "February", "March", "April", "May", "June", "July",
    "August", "September", "October", "November", "December"]

private def onScreenMonth (g : Grid) (cal : Nat) (name : String) : Option (Nat × Nat) := Id.run do
  if name.isEmpty then return none
  for y in [1:g.size] do
    let r := rowAt g y
    for x in [cal:r.size] do
      if (cell r x).c == '╭' then
        let chars := (r.extract (x+1) (x+1+name.length)).toList.map Cell.c
        let letters := String.ofList (chars.takeWhile Char.isAlpha)
        if !letters.isEmpty && name.startsWith letters then return some (x, y)
  return none

private def weekRow (year month day : Nat) (sunday : Bool) : Nat := Id.run do
  let y := year - 1
  let before := #[0,31,59,90,120,151,181,212,243,273,304,334]
  let leap := year%4 == 0 && (year%100 != 0 || year%400 == 0)
  let offset := 365*y + y/4 - y/100 + y/400 + before[month-1]?.getD 0
                + (if month > 2 && leap then 1 else 0)
  let first := (offset + (if sunday then 1 else 0)) % 7
  return (first + day - 1) / 7

private def annualCursor (g : Grid) : Cursor := Id.run do
  for y in [:g.size] do
    let r := rowAt g y
    if let some i := (List.range r.size).find? (fun x => (cell r x).ink.fg == "31") then
      return ⟨weekStart r i + 3, y, false⟩
  let header := plain (rowAt g 0)
  let after := (header.splitOn "Today is: ")[1]?.getD ""
  let nums := ((after.splitOn ".").map (fun s => s.trimAscii.toString.toNat?)).toArray
  let day := nums[0]?.join.getD 0
  let month := nums[1]?.join.getD 0
  let year := nums[2]?.join.getD 0
  let p := findPanels g
  let k := p.map (·.cal) |>.getD 0
  if year > 0 && month > 0 && day > 0 then
    if let some (x, y) := onScreenMonth g k (monthNames[month-1]?.getD "") then
      let sunday := glyph g (x+2) (y+1) == 'S'
      return ⟨x+3, y+2+weekRow year month day sunday, false⟩
  for y in [1:g.size] do
    let r := rowAt g y
    for x in ((List.range r.size).drop k).reverse do
      if (cell r x).c != '│' then continue
      let tail := (r.extract (x+1) (x+4)).toList.map Cell.c
      let digits := (tail.dropWhile (· == ' ')).takeWhile Char.isDigit
      if let some d := (String.ofList digits).toNat? then
        if d ≤ day && day < d+7 then return ⟨x+3, y, false⟩
  return ⟨k+4, g.size/2, false⟩

private def firstScreen (g : Grid) (cols rows : Nat) (c : Cursor) :=
  "\r" ++ esc ++ "2K" ++ printGrid g ++ position cols rows c

private def paintFrom (g : Grid) (cols rows : Nat) (old : Cursor) (p : Layout) :=
  unwind cols rows old ++ rise rows ++ printGrid (raster g p) ++ position cols rows (dialogCursor p)

/-- First (annual-only) frame; provided separately for immediate piped interrupts. -/
def opening (background : String) (cols rows : Nat) : String :=
  let g := preGrid (parseGrid background cols rows)
  firstScreen g cols rows (annualCursor g)

/-- Leave the annual-only frame without opening the prompt. -/
def openingCleanup (background : String) (cols rows : Nat) : String :=
  let g := preGrid (parseGrid background cols rows)
  unwind cols rows (annualCursor g) ++ termOff

/-- Paint the modal after an explicitly emitted opening frame. -/
def fromOpening (background : String) (cols rows : Nat) (input : String) (button : Bool) : String :=
  let g := preGrid (parseGrid background cols rows)
  paintFrom g cols rows (annualCursor g) (layout cols rows input button)

/-- Exact transition from one dialog state to another; the prefix undoes the
    previous frame's cursor movement, not the new frame's. -/
def redraw (background : String) (cols rows : Nat) (oldInput : String) (oldButton : Bool)
    (input : String) (button : Bool) : String :=
  let g := preGrid (parseGrid background cols rows)
  let prev := layout cols rows oldInput oldButton
  paintFrom g cols rows (dialogCursor prev) (layout cols rows input button)

/-- Call with prev=false immediately after the terminal startup sequence.
    This emits the locked annual view, then the dialog. With prev=true we
    repaint an existing dialog (exact prefix for unchanged input/focus; use
    redraw if previous-state cursor bytes matter). In both cases the full
    viewport is rewound before painting. Does not touch the terminal itself. -/
def frame (prev : Bool) (background : String) (cols rows : Nat) (input : String) (button : Bool) : String :=
  let g := preGrid (parseGrid background cols rows)
  let p := layout cols rows input button
  if prev then paintFrom g cols rows (dialogCursor p) p
  else
    let c := annualCursor g
    firstScreen g cols rows c ++ paintFrom g cols rows c p

/-- Restore the current frame's cursor and leave alternate-screen/input modes.
    No error message and no termios syscall is included. -/
def cleanup (cols rows : Nat) (input : String) (button : Bool) : String :=
  unwind cols rows (dialogCursor (layout cols rows input button)) ++ termOff

/-- Byte-exact redraw for callers that track an insertion caret within the
    password (byte offsets, clamped to the supplied strings). -/
def redrawAt (background : String) (cols rows : Nat)
    (oldInput : String) (oldCaret : Nat) (oldButton : Bool)
    (input : String) (caret : Nat) (button : Bool) : String :=
  let g := preGrid (parseGrid background cols rows)
  let prev := layoutAt cols rows oldInput.utf8ByteSize oldCaret oldButton
  paintFrom g cols rows (dialogCursor prev) (layoutAt cols rows input.utf8ByteSize caret button)

/-- Like cleanup, using the insertion caret of the last painted frame. -/
def cleanupAt (cols rows : Nat) (input : String) (caret : Nat) (button : Bool) : String :=
  unwind cols rows (dialogCursor (layoutAt cols rows input.utf8ByteSize caret button)) ++ termOff

/-- Apply to the frame string when emitting to a basic-color terminal.
    The default frame uses indexed gray as on xterm-256color; the same gray
    quantizes to bright black on a 16-color terminal. -/
def basicColors (s : String) : String := s.replace (sgr "38;5;59") (sgr "90")

private def commonMark (c : Char) : Bool :=
  let n := c.toNat
  (n ≥ 0x300 && n ≤ 0x36f) || (n ≥ 0x1ab0 && n ≤ 0x1aff) ||
  (n ≥ 0x1dc0 && n ≤ 0x1dff) || (n ≥ 0x20d0 && n ≤ 0x20ff) ||
  (n ≥ 0xfe00 && n ≤ 0xfe0f) || (n ≥ 0xfe20 && n ≤ 0xfe2f)

/-- Optional simple end-of-text editor, one decoded event at a time.
    The caller handles focus (Tab/Backtab toggle) and exit (Enter/Ctrl-C).
    For mid-string editing use the caller's text model and redrawAt instead. -/
def editAtEnd (input : String) (button : Bool) (key : String) : String :=
  if button then input
  else if key == "\x7f" || key == "\x08" then
    String.ofList (((input.toList.reverse.dropWhile commonMark).drop 1).reverse)
  else if key == "\x15" then ""
  else if key.toList.all (fun c => c.toNat ≥ 32 && c.toNat != 127) then input ++ key
  else input

/-- Password content is not interpolated into the terminal stream, even
    when it contains control characters; only its encoded length is used. -/
theorem frame_masked (prev : Bool) (background : String) (cols rows : Nat)
    (s t : String) (button : Bool) (h : s.utf8ByteSize = t.utf8ByteSize) :
    frame prev background cols rows s button = frame prev background cols rows t button := by
  simp only [frame, layout, h]

end Caps.Password
