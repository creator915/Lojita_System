import Bat.Types
namespace Bat.Layout
open Bat.Types

private def spaces (n : Nat) := repeatChar n ' '

private def styled (sgr s : String) :=
  if sgr.isEmpty || sgr == "escape" || s.isEmpty then s else "\x1b[" ++ sgr ++ "m" ++ s ++ "\x1b[0m"

private def ansi (c : Config) := c.theme.toLower == "ansi"

private def enabled (c : Config) (s : String) := c.styles.contains s

private def inks (c : Config) : String × String :=
  match c.theme with
  | "1337" => if c.truecolor then ("38;5;238", "48;2;61;61;61") else ("38;5;238", "48;5;237")
  | "Catppuccin Frappe" => if c.truecolor then ("38;2;131;139;167", "48;2;65;69;89") else ("38;5;103", "48;5;238")
  | "Catppuccin Latte" => if c.truecolor then ("38;2;140;143;161", "48;2;204;208;218") else ("38;5;246", "48;5;252")
  | "Catppuccin Macchiato" => if c.truecolor then ("38;2;128;135;162", "48;2;54;58;79") else ("38;5;103", "48;5;237")
  | "Catppuccin Mocha" => if c.truecolor then ("38;2;127;132;156", "48;2;49;50;68") else ("38;5;103", "48;5;236")
  | "Coldark-Cold" => if c.truecolor then ("38;2;60;82;109", "48;2;208;218;231") else ("38;5;239", "48;5;253")
  | "Coldark-Dark" => if c.truecolor then ("38;2;141;161;185", "48;2;33;48;67") else ("38;5;109", "48;5;236")
  | "DarkNeon" => if c.truecolor then ("38;5;238", "48;2;255;255;255") else ("38;5;238", "48;5;231")
  | "Dracula" => if c.truecolor then ("38;5;238", "48;2;68;71;90") else ("38;5;238", "48;5;238")
  | "GitHub" => if c.truecolor then ("38;5;238", "48;2;248;238;199") else ("38;5;238", "48;5;230")
  | "Monokai Extended Bright" => if c.truecolor then ("38;5;238", "48;2;62;61;50") else ("38;5;238", "48;5;237")
  | "Monokai Extended Light" => if c.truecolor then ("38;2;131;148;150", "48;2;230;227;196") else ("38;5;246", "48;5;188")
  | "Monokai Extended Origin" => if c.truecolor then ("38;2;248;248;242", "48;2;62;61;50") else ("38;5;231", "48;5;237")
  | "Nord" => if c.truecolor then ("38;2;216;222;233", "48;2;67;76;94") else ("38;5;253", "48;5;239")
  | "OneHalfDark" => if c.truecolor then ("38;2;145;155;170", "48;2;49;54;64") else ("38;5;247", "48;5;237")
  | "OneHalfLight" => if c.truecolor then ("38;2;212;212;212", "48;2;240;240;240") else ("38;5;188", "48;5;255")
  | "Solarized (dark)" => if c.truecolor then ("38;5;238", "48;2;28;209;255") else ("38;5;238", "48;5;45")
  | "Solarized (light)" => if c.truecolor then ("38;5;238", "48;2;63;61;56") else ("38;5;238", "48;5;237")
  | "Sublime Snazzy" => if c.truecolor then ("38;5;238", "48;2;0;0;0") else ("38;5;238", "48;5;16")
  | "TwoDark" => if c.truecolor then ("38;2;116;115;105", "48;2;43;49;58") else ("38;5;243", "48;5;236")
  | "Visual Studio Dark+" => if c.truecolor then ("38;5;238", "48;2;15;15;15") else ("38;5;238", "48;5;233")
  | "ansi" => if c.truecolor then ("", "") else ("", "")
  | "base16" => if c.truecolor then ("38;5;8", "48;5;8") else ("38;5;8", "48;5;8")
  | "base16-256" => if c.truecolor then ("38;5;8", "48;5;8") else ("38;5;8", "48;5;8")
  | "gruvbox-dark" => if c.truecolor then ("38;2;146;131;116", "48;2;60;56;54") else ("38;5;102", "48;5;237")
  | "gruvbox-light" => if c.truecolor then ("38;2;146;131;116", "48;2;235;219;178") else ("38;5;102", "48;5;223")
  | "zenburn" => if c.truecolor then ("38;2;222;222;222", "48;2;32;32;32") else ("38;5;253", "48;5;234")
  | _ => if c.truecolor then ("38;2;131;148;150", "48;2;51;51;51") else ("38;5;246", "48;5;236")

private def muted (c : Config) (s : String) :=
  if !c.color then s else styled (inks c).1 s

private def shade (c : Config) := (inks c).2

-- Widths include the space to the right of each panel.
private structure Panel where
  numbers : Bool
  changes : Bool
  grid : Bool
  left : Nat
  content : Nat

private def panels (c : Config) (info : Info) : Panel :=
  let nums := enabled c "numbers"
  let git := info.git && enabled c "changes"
  let left := (if nums then 5 else 0) + (if git then 2 else 0)
  let grid := enabled c "grid"
  let width := left + (if grid && left > 0 then 2 else 0)
  if width + 5 > c.width then ⟨false, false, grid, 0, max 1 c.width⟩
  else ⟨nums, git, grid, left, c.width - width⟩

private def bar (c : Config) (p : Panel) :=
  if p.grid && p.left > 0 then muted c "│" ++ " " else ""

private def rule (c : Config) (p : Panel) (joint : String) :=
  if !p.grid then "" else
  let s := if p.left == 0 then repeatChar c.width '─'
           else repeatChar p.left '─' ++ joint ++ repeatChar (c.width - p.left - 1) '─'
  muted c s ++ "\n"

private def mark (c : Config) (s : String) :=
  if s.isEmpty then " " else
  if !c.color then s else styled (if s == "+" then "32" else if s == "~" then "33" else "31") s

private def gutter (c : Config) (p : Panel) (line : Line) :=
  let n := toString line.number
  let ns := spaces (4 - n.length) ++ n
  let label := if !p.numbers then "" else
    muted c ns ++ " "
  label ++ (if p.changes then mark c line.change ++ " " else "") ++ bar c p

private def indent (c : Config) (p : Panel) :=
  (if p.numbers then muted c "    " ++ " " else "") ++
    (if p.changes then "  " else "") ++ bar c p

private def fileSize (n : Nat) :=
  if n < 1024 then toString n ++ " B" else
  let (d, u) := if n < 1048576 then (1024, "KiB")
    else if n < 1073741824 then (1048576, "MiB")
    else (1073741824, "GiB")
  let k := (n * 10 + d / 2) / d
  toString (k / 10) ++ "." ++ toString (k % 10) ++ " " ++ u

private def chunksOf (s : String) (n : Nat) (pad : String) := Id.run do
  let mut result := ""
  let mut rest := s.toList
  for _ in [:s.length] do
    if rest.isEmpty then break
    result := result ++ pad ++ String.ofList (rest.take n) ++ "\n"
    rest := rest.drop n
  return result

private def header (c : Config) (p : Panel) (i : Info) :=
  let name := enabled c "header-filename"
  let size := enabled c "header-filesize"
  let pad := spaces p.left ++ (if p.grid && p.left > 0 then muted c "│ " else "")
  let bold := fun s => if c.color then styled "1" s else s
  let tag := if i.binary then "   <BINARY>" else if i.empty then "   <EMPTY>" else ""
  let pre := if i.name == "STDIN" && i.size.isNone then "" else "File: "
  let a := if name then chunksOf (pre ++ bold i.name ++ tag) p.content pad else ""
  let b := if size then chunksOf ("Size: " ++ bold ((i.size.map fileSize).getD "-")) p.content pad else ""
  let before := if i.first || p.grid then "" else if enabled c "rule" then muted c (repeatChar c.width '─') ++ "\n"
                else if name || size then "\n" else ""
  let showBody := !i.binary || c.showAll || getOpt c.opts "binary" == "as-text"
  let mid := if (name || size) && !i.empty && showBody then rule c p "┼" else ""
  before ++ rule c p "┬" ++ a ++ b ++ mid

private def charWidth (ch : Char) : Nat :=
  let x := ch.toNat
  let bt := fun a b => a <= x && x <= b
  if x < 32 || bt 0x7f 0x9f then 2
  else if x < 0x300 then 1
  else if bt 0x300 0x36f || bt 0x483 0x489 || bt 0x591 0x5bd ||
    bt 0x64b 0x65f || bt 0x1160 0x11ff || bt 0x1ab0 0x1aff ||
    bt 0x1dc0 0x1dff || bt 0x200b 0x200f || bt 0x202a 0x202e ||
    bt 0x2060 0x206f || bt 0x20d0 0x20ff || bt 0x3099 0x309a ||
    bt 0xfe00 0xfe0f || bt 0xfe20 0xfe2f || x == 0xfeff ||
    bt 0x1f3fb 0x1f3ff || bt 0xe0000 0xe01ef then 0
  else if bt 0x1100 0x115f || bt 0x2329 0x232a || bt 0x231a 0x231b ||
    bt 0x2648 0x2653 || bt 0x270a 0x270b || x == 0x2705 || x == 0x2728 ||
    x == 0x274c || x == 0x2b50 || bt 0x2e80 0xa4cf && x != 0x303f ||
    bt 0xac00 0xd7a3 || bt 0xf900 0xfaff || bt 0xfe10 0xfe19 ||
    bt 0xfe30 0xfe6f || bt 0xff01 0xff60 || bt 0xffe0 0xffe6 ||
    bt 0x16fe0 0x18dff || bt 0x1b000 0x1b2ff || bt 0x1f200 0x1f251 ||
    bt 0x1f300 0x1faff || bt 0x20000 0x3fffd then 2
  else 1

-- Keep raw terminal sequences verbatim but don't charge columns for them.
private inductive Esc where
  | normal | start | csi | osc | st

private structure Glyph where
  ch : Char
  width : Nat
  index : Nat
  sgr : String
  gap : Bool

private structure Scan where
  esc : Esc := .normal
  joinNext : Bool := false
  rev : List Glyph := []

private def scanChar (idx : Nat) (sgr : String) (s : Scan) (ch : Char) : Scan :=
  let esc : Esc := match s.esc with
    | .normal => if ch == '\x1b' then .start else .normal
    | .start => if ch == '[' then .csi else if ch == ']' || ch == 'P' then .osc else .normal
    | .csi => if '@' <= ch && ch <= '~' then .normal else .csi
    | .osc => if ch == '\x07' then .normal else if ch == '\x1b' then .st else .osc
    | .st => if ch == '\\' then .normal else .osc
  let visible := match s.esc with | .normal => ch != '\x1b' | _ => false
  let w := if !visible || s.joinNext then 0 else charWidth ch
  let gap := visible && (ch.isWhitespace || ch.toNat == 0x3000)
  let joinNext := if visible then ch.toNat == 0x200d else s.joinNext
  ⟨esc, joinNext, ⟨ch, w, idx, sgr, gap⟩ :: s.rev⟩

private def glyphs (spans : List Span) :=
  let scanned := spans.zipIdx.foldl (fun s item =>
    item.1.1.foldl (scanChar item.2 item.1.2) s) ({} : Scan)
  scanned.rev.reverse

private def onShade (bg fg : String) :=
  if fg == "escape" then "" else if bg.isEmpty then fg else if fg.isEmpty then bg else bg ++ ";" ++ fg

private structure Row where
  result : String := ""
  width : Nat := 0
  index : Nat := 0
  sgr : String := ""
  run : String := ""

private def flush (r : Row) := r.result ++ styled r.sgr r.run

private def newline (pad : String) (r : Row) : Row :=
  { result := flush r ++ "\n" ++ pad }

private def put (bg pad : String) (limit : Nat) (r : Row) (g : Glyph) : Row :=
  let r := if limit > 0 && g.width > 0 && r.width > 0 && r.width + g.width > limit
    then newline pad r else r
  if r.index == g.index && !r.run.isEmpty then
    { r with width := r.width + g.width, run := r.run.push g.ch }
  else
    ⟨flush r, r.width + g.width, g.index, onShade bg g.sgr, String.singleton g.ch⟩

-- Split at the last gap inside a filled row, otherwise at the hard margin.
private def byWords (bg pad : String) (limit : Nat) (gs : List Glyph) := Id.run do
  let mut r : Row := {}
  let mut rev : List Glyph := []
  let mut w := 0
  let mut cut := 0
  let mut tailWidth := 0
  for g in gs do
    if w + g.width > limit && w > 0 then
      let keep := if cut > 0 && !g.gap then rev.length - cut else 0
      let line := if cut > 0 && !g.gap then rev.drop (keep+1) else rev
      r := newline pad (line.reverse.foldl (put bg pad 0) r)
      rev := rev.take keep
      w := if keep == 0 then 0 else tailWidth
      cut := 0
    if g.gap && w > 0 then
      cut := rev.length + 1
      tailWidth := 0
    else tailWidth := tailWidth + g.width
    rev := g :: rev
    w := w + g.width
  return rev.reverse.foldl (put bg pad limit) r

private def body (c : Config) (p : Panel) (line : Line) :=
  let bg := if line.highlighted then shade c else ""
  if c.wrapMode == "never" && bg.isEmpty then
    line.spans.foldl (fun acc s => acc ++ (if c.color then styled s.2 s.1 else s.1)) ""
  else
    let gs := glyphs (if c.color then line.spans else line.spans.map fun s => (s.1, if s.2 == "escape" then "escape" else ""))
    let pad := indent c p ++ if line.highlighted && ansi c then "\x1b[4m" else ""
    let r := if c.wrapMode == "word" then byWords bg pad p.content gs
      else gs.foldl (put bg pad (if c.wrapMode == "never" then 0 else p.content)) {}
    let fill := if bg.isEmpty || ansi c || (line.eol.isEmpty && c.wrapMode == "never") then "" else "\x1b[" ++ bg ++ "m" ++ spaces (p.content - r.width) ++ "\x1b[0m"
    flush r ++ fill

private def snip (c : Config) (p : Panel) :=
  if !enabled c "snip" then "" else
  let left := (if p.numbers then " ..." else "") ++ (if p.changes then "  " else "") ++
    (if p.grid && p.left > 0 then " │ " else "")
  let room := c.width - left.length
  let n := (room - 1) / 4
  let seg := fun k => String.join (List.replicate k "─ ")
  muted c (left ++ seg n ++ "8<" ++ String.join (List.replicate (room / 2 - n - 1) " ─")) ++ "\n"

private def renderLine (c : Config) (p : Panel) (line : Line) :=
  let gap := if line.snip then snip c p else ""
  let eol := if c.wrapMode != "never" || (line.eol.isEmpty && !c.styles.isEmpty)
    then "\n" else line.eol
  let underline := ansi c && line.highlighted
  gap ++ gutter c p line ++ (if underline && c.showAll then "\x1b[4m" else "") ++ body c p line ++ eol ++
    if underline then "\x1b[24m" else ""

def render (c : Config) (info : Info) (lines : List Line) : String :=
  let headerOn := enabled c "header-filename" || enabled c "header-filesize"
  let skip := info.binary && !c.showAll && getOpt c.opts "binary" != "as-text"
  if !headerOn && info.empty then "" else
  if !headerOn && skip then
    let p := panels c info
    let fromName := if info.name == "STDIN" && info.size.isNone then "STDIN" else "file '" ++ info.name ++ "'"
    (if !info.first && enabled c "rule" && !p.grid then muted c (repeatChar c.width '─') ++ "\n" else "") ++
    "\x1b[33m[bat warning]\x1b[0m: Binary content from " ++ fromName ++ " will not be printed to the terminal (but will be present if the output of 'bat' is piped). You can use 'bat -A' to show the binary file contents.\n"
  else
  let p := panels c info
  let h := header c p info
  let result := lines.foldl (fun out l => out ++ renderLine c p l) h
  result ++ rule c p "┴"

end Bat.Layout
