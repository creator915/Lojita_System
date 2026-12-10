import CapsLog.ScreenTheme
namespace CapsLog.Frame

open CapsLog.ScreenTheme

structure Span where
  txt : String
  sgr : String := ""
  deriving Inhabited

abbrev Line := List Span
abbrev Block := List Line

def plain (s : String) : Line := [⟨s,""⟩]
def ink (sgr txt : String) : Line := [⟨txt,sgr⟩]
def copies (n : Nat) (c : Char) := String.ofList (List.replicate n c)

private def between (n lo hi : Nat) := lo ≤ n && n ≤ hi

/-- Replace controls *before* measuring or emitting. No input escape,
    carriage return, C1 CSI/OSC, or bidi override survives this boundary. -/
def safeChar (c : Char) : Char :=
  let n := c.toNat
  if c == '\t' then ' '
  else if n < 32 || between n 127 159 || n == 0x061C ||
          between n 0x200B 0x200F || between n 0x2028 0x202E ||
          between n 0x2060 0x206F || n == 0xFEFF then '�'
  else c

/-- Conservative terminal cell widths for common combining, CJK and emoji
    ranges. Exact emoji grapheme widths depend on the user's terminal. -/
def cells (c : Char) : Nat :=
  let n := c.toNat
  if between n 0x0300 0x036F || between n 0x1AB0 0x1AFF || between n 0x1DC0 0x1DFF ||
     between n 0x20D0 0x20FF || between n 0xFE00 0xFE0F || between n 0xFE20 0xFE2F ||
     between n 0xE0100 0xE01EF then 0
  else if between n 0x1100 0x115F || n == 0x2329 || n == 0x232A ||
          between n 0x2E80 0xA4CF || between n 0xAC00 0xD7A3 || between n 0xF900 0xFAFF ||
          between n 0xFE10 0xFE19 || between n 0xFE30 0xFE6F || between n 0xFF01 0xFF60 ||
          between n 0xFFE0 0xFFE6 || between n 0x1F000 0x1FAFF || between n 0x20000 0x3FFFD then 2
  else 1

private abbrev Run := String × List Char

private def toRuns (l : Line) : List Run := l.map (fun s => (s.sgr,s.txt.toList))

private def takeChars (narrow : Bool) : List Char → Nat → List Char → String × Nat × List Char
  | [], room, acc => (String.ofList acc.reverse, room, [])
  | c::cs, room, acc =>
    let safe := safeChar c
    let ch := if narrow && cells safe == 2 then '�' else safe
    let w := cells ch
    if w > room then (String.ofList acc.reverse, room, c::cs)
    else takeChars narrow cs (room-w) (ch::acc)

/-- Split at a display-cell boundary while keeping SGR out of text. -/
private def split (narrow : Bool) : List Run → Nat → Line × Nat × List Run
  | [], room => ([],room,[])
  | (sgr,cs)::rs, room =>
    let (chunk, room', todo) := takeChars narrow cs room []
    let here := if chunk.isEmpty then [] else ink sgr chunk
    if todo.isEmpty then
      let (rest, free, later) := split narrow rs room'
      (here ++ rest,free,later)
    else (here, room', (sgr,todo)::rs)

def fit (w : Nat) (l : Line) (filler : Char := ' ') : Line :=
  let (out,room,_) := split (w == 1) (toRuns l) w
  out ++ (if room == 0 then [] else plain (copies room filler))

private def wrapMore (w : Nat) : Nat → List Run → Block
  | 0, _ => []
  | n+1, rs =>
    let (pre,_,post) := split (w == 1) rs w
    pre :: (if post.isEmpty then [] else wrapMore w n post)

def wrap (w h : Nat) (l : Line) : Block :=
  if w == 0 then [] else wrapMore w h (toRuns l)

def fillRows (h : Nat) (b : Block) : Block :=
  let b' := b.take h
  b' ++ List.replicate (h - b'.length) []

def beside (wLeft h : Nat) (left right : Block) : Block :=
  (fillRows h left).zipWith (fun l r => fit wLeft l ++ r) (fillRows h right)

private structure Glyphs where
  tl : Char
  tr : Char
  bl : Char
  br : Char
  h : Char
  v : Char

private def glyphs : Border → Glyphs
  | .light => ⟨'┌','┐','└','┘','─','│'⟩
  | .heavy => ⟨'┏','┓','┗','┛','━','┃'⟩
  | .double => ⟨'╔','╗','╚','╝','═','║'⟩
  | .dashed => ⟨'┌','┐','└','┘','┄','┆'⟩
  | .rounded => ⟨'╭','╮','╰','╯','─','│'⟩
  | .empty => ⟨' ',' ',' ',' ',' ',' '⟩

def box (b : Border) (title : String) (active : Bool) (w h : Nat) (body : Block) : Block := Id.run do
  if h == 0 then return []
  let heading := if active then ink "96;1" title else ink "1" title
  if h == 1 || w < 3 then return fillRows h (fit w heading :: body)
  let g := glyphs b
  let n := w - 2
  let topLine := plain (String.singleton g.tl) ++ fit n (plain " " ++ heading ++ plain " ") g.h ++ plain (String.singleton g.tr)
  let bottom := plain (String.singleton g.bl ++ copies n g.h ++ String.singleton g.br)
  let side := plain (String.singleton g.v)
  let inner := (fillRows (h-2) body).map (fun line => side ++ fit n line ++ side)
  return [topLine] ++ inner ++ [bottom]

private def encodeSpan (s : Span) : String :=
  if s.sgr.isEmpty || !s.sgr.toList.all (fun c => c.isDigit || c == ';') then s.txt
  else "\x1b[" ++ s.sgr ++ "m" ++ s.txt ++ "\x1b[0m"

/-- The frame has no cursor-control commands or trailing newline. The only
    escapes are generated SGR; the parent handles home, clear and CRLF. -/
def encode (w h : Nat) (b : Block) : String :=
  if w == 0 || h == 0 then "" else
    String.intercalate "\n" ((fillRows h b).map (fun l => String.join ((fit w l).map encodeSpan)))

end CapsLog.Frame
