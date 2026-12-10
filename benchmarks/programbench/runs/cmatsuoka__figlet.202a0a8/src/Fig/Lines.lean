import Fig.Types
import Std.Data.HashMap.Basic
namespace Fig.Lines

open Fig.Types

private def glyphWidth (g : Glyph) : Nat :=
  (g.getD 0 #[]).size

private def alignment (cfg : Config) (font : Font) : Justify :=
  match cfg.justify with
  | .auto =>
    match cfg.direction with
    | .ltr => .left
    | .rtl => .right
    | .auto => if font.rtl then .right else .left
  | j => j

private structure Page where
  font : Font
  width : Nat
  backward : Bool
  align : Justify
  emptyLine : Glyph
  missing : Glyph
  add : Glyph → Nat → Glyph → Glyph

-- Clip only for the special case of a single glyph that failed to fit.
-- Measure in FIGcolumns before converting the row to FLF bytes or to UTF-8.
private def printGlyph (p : Page) (out : Array UInt8) (g : Glyph)
    (raw : Bool := false) : Array UInt8 := Id.run do
  let mut buf := out
  for i in [:p.font.height] do
    let row := g[i]?.getD #[]
    let r := if p.width != 1 && row.size ≥ p.width then
      if raw && p.backward then row.extract (row.size - (p.width - 1)) row.size
      else row.extract 0 (p.width - 1)
    else row
    let pad := match p.align with
      | .right => p.width - 1 - r.size
      | .center => (p.width - r.size) / 2
      | _ => 0
    for _ in [:pad] do
      buf := buf.push 32
    let paint := fun c => if c == p.font.hardblank then ' ' else c
    for b in (String.ofList (r.toList.map paint)).toUTF8.data do
      buf := buf.push b
    buf := buf.push 10
  return buf

-- If a later character overflows, break before the *whole* run of separating
-- blanks and lay out the following word again. Its smushing on a fresh line
-- need not agree with its appearance on the end of the old one.
private structure BreakMark where
  beforeBlanks : Glyph
  wordRev : List Glyph := []

private structure Buffer where
  out : Array UInt8
  line : Glyph
  prevWidth : Nat := 0
  used : Bool := false
  lastWasWord : Bool := false
  mark : Option BreakMark := none
  -- A line has just been printed due to overflow, not to an input newline.
  -- Skip separators, but restore the initial state at a real newline.
  skipping : Bool := false

private def emit (p : Page) (s : Buffer) (g : Glyph) (raw : Bool := false) : Buffer :=
  { out := printGlyph p s.out g raw, line := p.emptyLine, skipping := true }

private def tryJoin (p : Page) (s : Buffer) (g : Glyph) : Option Glyph :=
  let joined := p.add s.line s.prevWidth g
  if glyphWidth joined ≤ p.width - 1 then some joined else none

private def keepWordChar (s : Buffer) (g joined : Glyph) : Buffer :=
  { s with line := joined, prevWidth := glyphWidth g, used := glyphWidth joined > 0,
           lastWasWord := true, skipping := false,
           mark := s.mark.map fun m => { m with wordRev := g :: m.wordRev } }

-- No word boundary to roll back to. Retry after a hard break, or print the
-- original (not fitted) glyph if even the first character is too wide.
private def hardOverflow (p : Page) (s : Buffer) (g : Glyph) : Buffer :=
  if s.used then
    let fresh := emit p s s.line
    match tryJoin p fresh g with
    | some v => keepWordChar fresh g v
    | none => emit p fresh g true
  else
    { (emit p s g true) with line := s.line }

private def hardAdd (p : Page) (s : Buffer) (g : Glyph) : Buffer :=
  match tryJoin p s g with
  | some v => keepWordChar s g v
  | none => hardOverflow p s g

private def addWordChar (p : Page) (s : Buffer) (g : Glyph) : Buffer :=
  match tryJoin p s g with
  | some v => keepWordChar s g v
  | none =>
    match s.mark with
    | none => hardOverflow p s g
    | some m =>
      let fresh := emit p s m.beforeBlanks
      let s' := m.wordRev.reverse.foldl (hardAdd p) fresh
      hardAdd p s' g

private def addBlank (p : Page) (s : Buffer) (g : Glyph) : Buffer :=
  if s.skipping then s else
    -- An indent isn't a word separator. Preserve it on a hard-wrapped line.
    let m := if s.lastWasWord then some { beforeBlanks := s.line : BreakMark } else s.mark
    match tryJoin p s g with
    | some v =>
      { s with line := v, prevWidth := glyphWidth g, used := glyphWidth v > 0,
               lastWasWord := false, mark := m }
    | none =>
      match m with
      | some b => emit p s b.beforeBlanks
      | none => if s.used then emit p s s.line else emit p s g true

private def glyphFor (p : Page) (c : Int) : Glyph :=
  p.font.glyphs[c]?.getD p.missing

private def step (p : Page) (s : Buffer) (c : Int) : Buffer :=
  if c == 10 then
    { out := if s.skipping then s.out else printGlyph p s.out s.line,
      line := p.emptyLine }
  else
    let g := glyphFor p c
    if c == 32 then addBlank p s g
    else addWordChar p s g

-- FIGlet has a single horizontal blank, including tab. The other ASCII
-- whitespace controls act as line feeds; CRLF therefore gives two breaks.
private def normalize (c : Int) : Option Int :=
  if c == 9 then some 32
  else if 10 ≤ c ∧ c ≤ 13 then some 10
  else if (0 ≤ c ∧ c < 32) ∨ c = 127 then none
  else some c

-- Output that can be committed is drained after every chunk. Only the
-- line being fitted (and its most recent word-break candidate) stays live.
structure Formatter where
  private page : Page
  private buffer : Buffer

def start (cfg : Config) (font : Font) (add : Glyph → Nat → Glyph → Glyph) : Formatter :=
  let emptyLine : Glyph := Array.replicate font.height #[]
  let back := cfg.direction == .rtl || (cfg.direction == .auto && font.rtl)
  let p : Page := { font, width := cfg.width, backward := back, align := alignment cfg font,
                    emptyLine, missing := font.glyphs[(0 : Int)]?.getD emptyLine, add }
  ⟨p, { out := #[], line := emptyLine }⟩

def feed (f : Formatter) (cs : List Int) : Formatter × List UInt8 :=
  let s := cs.foldl (fun s c => match normalize c with
    | some v => step f.page s v
    | none => s) f.buffer
  (⟨f.page,{s with out := #[]}⟩, s.out.toList)

def finish (f : Formatter) : List UInt8 :=
  if glyphWidth f.buffer.line > 0 then (printGlyph f.page #[] f.buffer.line).toList else []

def render (cfg : Config) (font : Font) (input : List Int)
    (add : Glyph → Nat → Glyph → Glyph) : List UInt8 :=
  let (f,out) := feed (start cfg font add) input
  out ++ finish f

end Fig.Lines
