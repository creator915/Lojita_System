import Std
import Ag.Types
import Ag.RenderBase
import Ag.RenderDiff
namespace Ag.RenderDiag
open Ag.Types Ag.RenderBase

def severity (v : String) : String := match v with
  | "info" => "note" | "hint" => "help" | _ => v

def severityInk (v : String) : String := match v with
  | "warning" => "33" | "error" => "31" | "info" => "32" | _ => "36"

def brightInk (v : String) : String := match v with
  | "warning" => "11" | "error" => "9" | "info" => "10" | _ => "14"

def title (h : Hit) : String := severity h.severity ++ (if (h.ruleId.getD "").isEmpty then "" else "[" ++ h.ruleId.getD "" ++ "]")

def dpaint (color : Bool) (code v : String) : String :=
  if color then reset ++ paint true code v else v

def header (color : Bool) (h : Hit) : String :=
  if !color then title h ++ ": " ++ h.message ++ "\n" else
    reset ++ esc ++ "1m" ++ paint true ("38;5;" ++ brightInk h.severity) (title h) ++
      paint true "1" (": " ++ h.message) ++ "\n"

def github (path : String) (s : Source) (h : Hit) : String :=
  if h.severity == "hint" || h.severity == "off" then "" else
  let k := if h.severity == "info" then "notice" else h.severity
  "::" ++ k ++ " file=" ++ path ++ ",line=" ++ toString (s.line h.span.lo+1) ++ ",endLine=" ++
    toString (s.line h.span.hi+1) ++ ",title=" ++ h.ruleId.getD "" ++ "::" ++ h.message ++ "\n"

-- Rust lines() behavior: remove a single LF and its CR at each line end.
def logicalLines (v : String) : List String :=
  (Ag.RenderDiff.withEol v).map fun l =>
    if l.endsWith "\n" then ((l.dropEnd 1).toString.dropSuffix "\r").toString else l

structure MarkStyle where
  code : Bool := false
  bold : Bool := false
  italic : Bool := false
  strike : Bool := false
  level : Nat := 0
  deriving Inhabited

def brush (color : Bool) (s : MarkStyle) (v : String) : String := Id.run do
  if !color then return v
  let foreground := if s.code then "252" else match s.level with
    | 1 => "254" | 2 => "253" | 3 => "252" | _ => ""
  let fg := if foreground.isEmpty then "" else esc ++ "38;5;" ++ foreground ++ "m"
  let bg := if s.code then esc ++ "48;5;237m" else ""
  let attrs := (if s.bold || s.level == 1 then esc ++ "1m" else "") ++
               (if s.italic then esc ++ "3m" else "") ++ (if s.level > 0 then esc ++ "4m" else "") ++
               (if s.strike then esc ++ "9m" else "")
  if !attrs.isEmpty then return bg ++ fg ++ attrs ++ v ++ reset
  if s.code then return bg ++ fg ++ v ++ esc ++ "49m" ++ esc ++ "39m"
  return v

def inlineNote (color : Bool) (s : MarkStyle) (line : String) : String :=
  let flush := fun st (buf : String) acc => if buf.isEmpty then acc else acc ++ brush color st buf
  let rec go : List Char → MarkStyle → String → String → String
    | [], st, buf, acc => flush st buf acc
    | '\\' :: c :: cs, st, buf, acc =>
      if !st.code && ['*','~','\\', '`'].contains c then go cs st (buf.push c) acc
      else go (c :: cs) st (buf.push '\\') acc
    | '\x60' :: cs, st, buf, acc => go cs {st with code := !st.code} "" (flush st buf acc)
    | '*' :: '*' :: cs, st, buf, acc =>
      if st.code then go cs st (buf ++ "**") acc else
        go cs {st with bold := !st.bold} "" (flush st buf acc)
    | '*' :: cs, st, buf, acc =>
      if st.code then go cs st (buf.push '*') acc else
        go cs {st with italic := !st.italic} "" (flush st buf acc)
    | '~' :: '~' :: cs, st, buf, acc =>
      if st.code then go cs st (buf ++ "~~") acc else
        go cs {st with strike := !st.strike} "" (flush st buf acc)
    | c :: cs, st, buf, acc => go cs st (buf.push c) acc
  go line.toList s "" ""

inductive NoteRow where | prose (s : String) | literal (s : String)

def noteLine (color : Bool) (line : String) : String := Id.run do
  let hs := (line.takeWhile (· == '#')).toString.length
  if hs != 0 && (line.drop hs).startsWith " " then
    return inlineNote color {level := hs} (line.drop (hs+1)).toString
  if line.length ≥ 3 && line.toList.all (· == '-') then return ""
  if line.startsWith "> " then
    let quote := if color then esc ++ "38;5;244m" ++ paint true "1" "▐" else "▐"
    return quote ++ " " ++ inlineNote color {} (line.drop 2).toString
  let indent := leadingSpaces line
  if (line.drop indent).startsWith "* " then
    let bullet := if color then esc ++ "38;5;240m•" ++ esc ++ "39m" else "•"
    return spaces indent ++ bullet ++ " " ++ inlineNote color {} (line.drop (indent+2)).toString
  return inlineNote color {} line

def noteLines (color : Bool) (v : String) : List String := Id.run do
  let mut fenced := false
  let mut rows := #[]
  for line in logicalLines v do
    if line.startsWith "\x60\x60\x60" then fenced := !fenced
    else if fenced then rows := rows.push (NoteRow.literal line)
    else if line.startsWith "    " then rows := rows.push (.literal (line.drop 4).toString)
    else if line.startsWith "\t" then rows := rows.push (.literal (line.drop 1).toString)
    else rows := rows.push (.prose (noteLine color line))
  let mut lines := #[]
  let mut block : Array String := #[]
  let mut width := 0
  for row in rows.push (.prose "") do
    match row with
    | .literal l =>
      block := block.push l
      width := max width l.length
    | .prose l =>
      for lit in block do
        let pad := spaces (width-lit.length)
        let pad := if pad.isEmpty then "" else brush color {code := true} pad
        lines := lines.push (brush color {code := true} lit ++ pad)
      block := #[]
      width := 0
      lines := lines.push l
  return lines.pop.toList

def reportNote (color : Bool) (width : Nat) (v : String) : String :=
  match noteLines color v with
  | [] => ""
  | first :: rest =>
    spaces width ++ dpaint color "36" "=" ++ " " ++ first ++ "\n" ++
      String.join (rest.map fun l => spaces (width+2) ++ l ++ "\n")

def between (n a b : Nat) := decide (a ≤ n ∧ n ≤ b)

-- Character-cell widths for gutters/carets (offsets in the API remain UTF-8 bytes).
def cellWidth (c : Char) (col : Nat) : Nat :=
  let u := c.toNat
  if c == '\t' then 4 - col % 4
  else if u < 32 || between u 0x7f 0x9f || between u 0x300 0x36f ||
      between u 0x1ab0 0x1aff || between u 0x1dc0 0x1dff || between u 0x200b 0x200f ||
      between u 0x202a 0x202e || between u 0x20d0 0x20ff || between u 0xfe00 0xfe0f ||
      between u 0xfe20 0xfe2f then 0
  else if between u 0x1100 0x115f || between u 0x2329 0x232a || between u 0x2e80 0xa4cf ||
      between u 0xac00 0xd7a3 || between u 0xf900 0xfaff || between u 0xfe10 0xfe19 ||
      between u 0xfe30 0xfe6f || between u 0xff01 0xff60 || between u 0xffe0 0xffe6 ||
      between u 0x1f300 0x1faff || between u 0x20000 0x3fffd then 2
  else 1

def expandTabs (s : String) (start := 0) : Nat × String := Id.run do
  let mut col := start
  let mut out := ""
  for c in s.toList do
    let w := cellWidth c col
    out := if c == '\t' then out ++ spaces w else out.push c
    col := col+w
  return (col,out)

structure Label where
  primary : Bool
  lo : Nat
  hi : Nat
  startCol : Nat
  endCol : Nat
  left : Bool
  msg : String := ""
  deriving Inhabited

def mkLabel (s : Source) (isP : Bool) (r : Span) : Label :=
  let lo := s.line r.lo
  let hi := s.line r.hi
  let beforeStart := sub s (s.beginLine lo) r.lo
  ⟨isP, lo, hi, (expandTabs beforeStart).1, (expandTabs (sub s (s.beginLine hi) r.hi)).1,
    beforeStart.toList.all Char.isWhitespace,""⟩

def singleMarks (color : Bool) (primaryCode : String) (singles : List Label) : String := Id.run do
  let limit := singles.foldl (fun k v => max k (max (v.startCol+1) v.endCol)) 0
  if limit == 0 then return ""
  let mut out := ""
  let mut buf := ""
  let mut last := 0
  let flush := fun (acc : String) (kind : Nat) (body : String) =>
    if kind == 0 || !color then acc ++ body else
      acc ++ paint true (if kind == 1 then primaryCode else "36") body
  for j in [:limit] do
    let here := singles.filter (fun v => v.startCol ≤ j && j < max (v.startCol+1) v.endCol)
    let kind := if here.any Label.primary then 1 else if here.isEmpty then 0 else 2
    if kind != last then
      out := flush out last buf
      if kind != 0 && last == 0 && color then out := out ++ reset
      last := kind
      buf := ""
    buf := buf.push (if kind == 1 then '^' else if kind == 2 then '-' else ' ')
  return flush out last buf

def labelCode (primaryCode : String) (v : Label) := if v.primary then primaryCode else "36"

def markNotes (color : Bool) (primaryCode margin : String) (ss : List Label) : String := Id.run do
  let ms := (ss.filter (fun x => !x.msg.isEmpty)).mergeSort (fun a b => a.startCol >= b.startCol)
  let right := ss.foldl (fun z l => max z (max (l.startCol+1) l.endCol)) 0
  let inlineMsg := ms.head?.filter (fun x => x.endCol == right)
  let mut out := inlineMsg.elim "" (fun v => " " ++ v.msg)
  let rest := if inlineMsg.isSome then ms.drop 1 else ms
  if !rest.isEmpty then
    let ends := (ss.map Label.startCol).foldl max 0
    out := out ++ "\n" ++ margin
    for pos in [:ends+1] do
      let mark := rest.find? (·.startCol == pos)
      out := out ++ mark.elim " " (fun l => dpaint color (labelCode primaryCode l) "│")
  for i in [:rest.length] do
    let m := rest[i]!
    out := out ++ "\n" ++ margin
    for j in [:m.startCol] do
      let mark := (rest.drop (i+1)).find? (·.startCol == j)
      out := out ++ mark.elim " " (fun l => dpaint color (labelCode primaryCode l) "│")
    out := out ++ m.msg
  return out

def rails (color : Bool) (primaryCode : String) (ls : List Label) (line : Nat) (atText : Bool) : String :=
  String.join <| ls.map fun v =>
    if atText && line == v.lo && v.left then " " ++ dpaint color (labelCode primaryCode v) "╭"
    else if v.lo < line && line ≤ v.hi then " " ++ dpaint color (labelCode primaryCode v) "│"
    else "  "

def connector (color : Bool) (primaryCode : String) (ls : Array Label) (i line : Nat) : String := Id.run do
  let v := ls[i]!
  let first := v.lo == line
  let code := labelCode primaryCode v
  let mut out := ""
  for j in [:ls.size] do
    let t := ls[j]!
    if j == i then
      out := out ++ " " ++ dpaint color code (if first then "╭" else "╰")
    else
      let through := (t.lo < line || (t.lo == line && j < i)) &&
                     (line < t.hi || (line == t.hi && j > i))
      out := out ++ (if j < i then " " else dpaint color code "─")
      if through then out := out ++ dpaint color (labelCode primaryCode t) "│"
      else out := out ++ (if j < i then " " else dpaint color code "─")
  let pos := if first then v.startCol+1 else v.endCol
  return out ++ dpaint color code (times '─' pos ++ (if v.primary then "^" else "'"))

def sourceText (s : Source) (line : Nat) (r : Span) (color : Bool) (primaryCode : String) : String :=
  let lo := s.beginLine line
  let raw := s.textLine line
  let raw := (raw.dropSuffix "\r").toString
  let hi := lo+raw.utf8ByteSize
  let p := max lo r.lo
  let q := min hi r.hi
  if q ≤ p then (expandTabs raw).2 else
    let (w,a) := expandTabs (sub s lo p)
    let (ww,b) := expandTabs (sub s p q) w
    a ++ dpaint color primaryCode b ++ (expandTabs (sub s q hi) ww).2

def rich (o : Opts) (path : String) (s : Source) (h : Hit) : String := Id.run do
  let color := showColor o
  let code := severityInk h.severity
  let marks := h.highlights
  let anchor := h.primaryMarks.head?.orElse (fun _ => marks.head?)
  let some focal := anchor | return header color h ++ h.note.elim "" (reportNote color 1) ++ "\n"
  let primary := mkLabel s true focal.span
  let labels := marks.map (fun m => {mkLabel s (m.style == "primary") m.span with msg := m.message.getD ""})
  let multi := labels.filter fun v => v.lo != v.hi
  let ma := multi.toArray
  let lo := labels.foldl (fun n v => min n v.lo) primary.lo
  let hi := labels.foldl (fun n v => max n v.hi) primary.hi
  let width := (toString (hi+1)).length
  let blank := spaces (width+1)
  let rule := dpaint color "36" "│"
  let emptyMargin := blank ++ rule ++ spaces (multi.length*2) ++ "\n"
  let mut out := header color h ++ blank ++ dpaint color "36" "┌─" ++ " " ++ s.loc path focal.span.lo ++ "\n" ++ emptyMargin
  let b := before o
  let a := after o
  let visible := fun i => labels.any (fun v => v.lo ≤ i && i ≤ v.hi && (i ≤ v.lo+b || v.hi ≤ i+a))
  let mut skipped := false
  for line in [lo:hi+1] do
    if !(visible line || (visible (line-1) && visible (line+1))) then
      if !skipped then
        out := out ++ blank ++ dpaint color "36" "·" ++ rails color code multi line false ++ "\n"
      skipped := true
    else
      skipped := false
      let idn := dpaint color "36" (padLeft (toString (line+1)) width)
      out := out ++ idn ++ " " ++ rule ++ rails color code multi line true ++ " " ++ sourceText s line (if focal.style == "primary" then focal.span else ({} : Span)) color code ++ "\n"
      let ss := labels.filter fun v => v.lo == line && v.hi == line
      if !ss.isEmpty then
        out := out ++ blank ++ rule ++ rails color code multi line false ++ " " ++ singleMarks color code ss ++ markNotes color code (blank ++ rule ++ rails color code multi line false ++ " ") ss ++ "\n"
      for j in [:ma.size] do
        let m := ma[j]!
        if (m.lo == line && !m.left) || m.hi == line then
          out := out ++ blank ++ rule ++ connector color code ma j line ++ "\n"
  if let some note := h.note then
    out := out ++ emptyMargin ++ reportNote color (width+1) note
  return out ++ "\n"

def diag (o : Opts) (path : String) (s : Source) (h : Hit) : String :=
  let style := o.get "report-style" "rich"
  if style == "medium" || style == "short" then
    h.primaryMarks.head?.elim "" (fun m => s.loc path m.span.lo ++ ": ") ++ header (showColor o) h ++
      (if style == "short" then "" else h.note.elim "" (reportNote (showColor o) 1))
  else rich o path s h

def fixDiag (o : Opts) (path src : String) (s : Source) (h : Hit) : String :=
  let style := o.get "report-style" "rich"
  let richMode := style != "medium" && style != "short"
  let color := showColor o
  let ink := match h.severity with
    | "error" => "1;31" | "warning" => "1;33" | "hint" => "1;2" | _ => "1"
  let hdr := paint color ink (title h ++ ":") ++ " " ++ paint color "1" h.message ++ "\n"
  (if richMode then heading color path else s.loc path h.span.lo ++ ": ") ++ hdr ++
    (if richMode then Ag.RenderDiff.diff o src (edits s [h]).1 else "") ++
    (if style == "short" then "" else h.note.elim "" (fun v => paint color "3" "Note:" ++ "\n" ++ String.join ((noteLines color v).map (· ++ "\n")) ++ "\n"))

end Ag.RenderDiag
