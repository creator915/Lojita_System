import Rum.Types
namespace Rum.Blocks
open Rum.Types

private def opt (d : Doc) (k fallback : String) : String :=
  (get d.opts k fallback).toLower

private def number (d : Doc) (k : String) (fallback : Nat) : Nat :=
  (get d.opts k).toNat?.getD fallback

private def nextOffset (d : Doc) (l : Line) : Nat :=
  if l.no < d.lines.size then (d.line (l.no+1)).offset else d.src.utf8ByteSize

private def newline (d : Doc) (l : Line) : String :=
  if nextOffset d l == l.stop then "" else
  if nextOffset d l == l.stop + 2 then "\r\n" else "\n"

private def insertNL (pos : Nat) : Option Fix := some ⟨pos, pos, "\n"⟩

private structure Marker where
  sym : String
  value : Option Nat
  gap : Nat
  deriving Inhabited

private def Marker.ordered (m : Marker) := m.value.isSome

private def marker (s : String) : Option Marker := Id.run do
  let digits := (s.takeWhile Char.isDigit).toString
  let t := cut s digits.length
  let c := firstN t 1
  if digits.isEmpty then
    unless ["-", "*", "+"].contains c do return none
  else
    unless digits.length ≤ 9 && (c == "." || c == ")") do return none
  let r := cut t 1
  let gap := r.length - (lstrip r).length
  if gap == 0 && !r.isEmpty then return none
  return some ⟨digits ++ c, digits.toNat?, gap⟩

private def horizontal (s : String) : Bool :=
  let c := firstN s 1
  ["*", "-", "_"].contains c &&
    let body := s.toList.filter (fun x => x != ' ' && x != '\t')
    body.length ≥ 3 && body.all (fun x => String.singleton x == c)

private structure Block where
  line : Line
  depth : Nat := 0
  base : Nat := 0
  indent : Nat := 0
  body : String := ""
  hr : Bool := false
  item : Option Marker := none
  quotes : List (Nat × Nat) := []
  deriving Inhabited

-- Retain character positions through nested quotes. The first space after
-- each '>' belongs to the quote itself, not to the list indentation.
private def parse (l : Line) : Block := Id.run do
  if l.skip then return { line := l }
  let mut base := 0
  let mut trail := []
  let mut n := 0
  let mut body := lstrip l.text
  let mut ind := l.indent
  for _ in [0:l.text.length] do
    if ind > 3 || !body.startsWith ">" then break
    let r := cut body 1
    let start := base + ind + 1
    body := lstrip r
    let gap := r.length - body.length
    if gap > 1 && gap < 5 && !body.isEmpty then
      trail := (start+1, gap-1) :: trail
    n := n+1
    base := start + min gap 1
    ind := gap-1
  let hr := horizontal body
  return ⟨l, n, base, ind, body, hr, if hr then none else marker body, trail⟩

private def Block.ordered (b : Block) : Bool :=
  (b.item.map Marker.ordered).getD false

private def Block.blank (b : Block) := b.line.blank || (b.depth > 0 && b.body.isEmpty)

private def Block.column (b : Block) := b.base + b.indent

private def continuation (a b c : Block) : Bool :=
  a.item.isSome && b.item.isNone && c.item.isSome && !b.line.skip &&
    !b.blank && !b.hr && !b.body.startsWith "#" && a.depth == b.depth &&
    b.depth == c.depth && a.ordered == c.ordered

private def duplicate (d : Doc) (b : Block) (m : Marker) : Option Issue := do
  let rest := lstrip (cut b.body m.sym.length)
  let m' ← marker rest
  guard (m.sym == m'.sym && m'.gap > 0)
  let l := b.line
  let new := firstN l.text (b.column + m.sym.length + m.gap) ++
    lstrip (cut rest m'.sym.length) ++ newline d l
  return warn 69 l (b.column+1)
    s!"Duplicate list marker '{m.sym} {m'.sym}' - likely copy-paste error"
    (some ⟨l.offset, nextOffset d l, new⟩)

private def styleSymbol (style fallback : String) : String :=
  match style with
  | "dash" | "-" => "-"
  | "plus" | "+" => "+"
  | "asterisk" | "star" | "*" => "*"
  | _ => fallback

private structure Level where
  actual : Nat
  expected : Nat
  marker : Marker
  index : Nat
  deriving Inhabited

private def listIssues (d : Doc) (b : Block) (m : Marker) (first : String)
    (stack : List Level) (multi : Bool) : List Level × List Issue := Id.run do
  let l := b.line
  let mut out := []
  let upper := stack.dropWhile (fun p => p.actual ≥ b.indent)
  let sibling := stack.find? (fun p => p.actual == b.indent)
  let idx := match sibling with
    | some p => if p.marker.ordered == m.ordered then p.index+1 else 0
    | none => 0
  let depth := upper.length
  let step := number d "MD007.indent" 2
  let extra := if opt d "MD007.start-indented" "false" == "true" then
      number d "MD007.start-indent" step else 0
  let target := match upper with
    | [] => extra
    | p :: _ =>
      if p.marker.ordered then p.actual + p.marker.sym.length + max 1 p.marker.gap
      else p.expected + step
  let atIndent := fun n => edit l b.base b.indent (repeatStr " " n)
  if let some p := stack.head? then
    if p.actual > b.indent && sibling.isNone && target != b.indent && b.indent > 0 &&
        m.ordered == p.marker.ordered then
      out := warn 5 l (b.base+1)
        s!"Expected indentation of {target} spaces, found {b.indent}" (atIndent target) :: out
  if !m.ordered then
    let style := opt d "MD004.style" "consistent"
    let defaultSym := if style == "sublist" then
        (["-", "*", "+"][depth % 3]?).getD "-"
      else first
    let expected := styleSymbol style defaultSym
    if m.sym != expected && style != "any" then
      out := warn 4 l (b.column+1)
        s!"List marker '{m.sym}' does not match expected style '{expected}'"
        (edit l b.column 1 expected) :: out
    if target != b.indent then
      out := warn 7 l (b.base+1)
        s!"Expected {target} spaces for indent depth {depth}, found {b.indent}"
        (atIndent target) :: out
  if m.gap > 0 && !(strip (cut b.body m.sym.length)).isEmpty then
    let key := "MD030." ++ (if m.ordered then "ol" else "ul") ++
      (if multi then "-multi" else "-single")
    let goal := number d key 1
    if m.gap != goal then
      out := warn 30 l (b.column+m.sym.length+1)
        s!"Spaces after list markers (Expected: {goal}; Actual: {m.gap})"
        (edit l (b.column+m.sym.length) m.gap (repeatStr " " goal)) :: out
  if let some i := duplicate d b m then out := i :: out
  return (⟨b.indent, target, m, idx⟩ :: upper, out)

private def boundaries (d : Doc) (pp p b n nn : Block) : List Issue := Id.run do
  let l := b.line
  let mut out := []
  if p.item.isSome && p.indent == b.indent && p.ordered != b.ordered && p.depth == b.depth then
    out := warn 32 l 1 "List should be preceded by blank line" (insertNL l.offset) :: out
  if n.item.isSome && n.indent == b.indent && n.ordered != b.ordered && n.depth == b.depth then
    out := warn 32 l 1 "List should be followed by blank line" (insertNL n.line.offset) :: out
  if b.depth == 0 && p.item.isNone && !p.blank && !continuation pp p b &&
      p.depth == 0 && p.line.kind != "front" && p.line.kind != "comment" &&
      (p.indent == 0 || b.indent == 0) then
    out := warn 32 l 1 "List should be preceded by blank line" (insertNL l.offset) :: out
  if b.depth == 0 && n.depth == 0 && n.item.isNone && !n.blank &&
      !continuation b n nn && n.line.kind != "comment" &&
      (get d.opts "MD032.allow-lazy-continuation" == "false" || n.line.skip || n.body.startsWith "#" || n.hr || nn.item.isSome) &&
      (n.indent < b.indent + (b.item.getD default).sym.length + 1 ||
        (nn.item.isSome && nn.indent == 0 && nn.ordered != b.ordered)) &&
      !(b.indent > 0 && nn.blank && !n.body.startsWith "#" && !n.line.skip) then
    out := warn 32 l 1 "List should be followed by blank line" (insertNL n.line.offset) :: out
  return out

private def shellIssue (d : Doc) (op : Line) (lang : String) (stop : Nat) :
    Option Issue := Id.run do
  unless ["bash", "sh", "zsh", "shell", "console", "shell-session", "fish", "terminal",
          "shellscript", "shellsession", "shell-script"].contains lang do return none
  let mut beginLine : Line := default
  let mut cmd := ""
  let mut endPos := 0
  let mut replacement := ""
  let mut blanks := ""
  for i in [op.no+1:stop] do
    let l := d.line i
    if l.blank then
      if beginLine.no > 0 then blanks := blanks ++ l.text ++ newline d l
    else
      let s := lstrip l.text
      unless s.startsWith "$ " do return none
      if beginLine.no == 0 then
        beginLine := l
        cmd := strip (cut s 2)
      replacement := replacement ++ blanks ++ firstN l.text l.indent ++ cut s 2 ++ newline d l
      blanks := ""
      endPos := nextOffset d l
  if cmd.isEmpty then return none
  return some (warn 14 beginLine (beginLine.indent+1)
    s!"Command '{cmd}' should show output (add example output or remove $ prompt)"
    (some ⟨beginLine.offset, endPos, replacement⟩))

private structure Fence where
  line : Line
  mark : String
  start : Nat
  lang : String
  deriving Inhabited

private def readFence (l : Line) : Fence := Id.run do
  let start := (l.text.toList.takeWhile (fun c => c != '`' && c != '~')).length
  let tail := cut l.text start
  let fence := (tail.takeWhile (fun c => if tail.startsWith "~" then c == '~' else c == '`')).toString
  let lang := ((strip (cut tail fence.length)).takeWhile (!·.isWhitespace)).toString.toLower
  return ⟨l, fence, start, lang⟩

private def fenceIssues (d : Doc) (p n : Line) (f : Fence) (first : String) :
    List Issue := Id.run do
  let l := f.line
  let col := f.start + 1
  let mut out := []
  if l.kind == "open" && f.lang.isEmpty then
    let lang := "text"
    out := warn 40 l col "Code block (```) missing language"
      (whole l (firstN l.text f.start ++ f.mark ++ lang)) :: out
  let style := opt d "MD048.style" "consistent"
  let preferred := match style with
    | "tilde" | "tildes" => "~"
    | "backtick" | "backticks" => "`"
    | _ => first
  unless f.mark.startsWith preferred || style == "any" do
    let target := repeatStr preferred f.mark.length
    let newLine := firstN l.text f.start ++ target ++ cut l.text (f.start + f.mark.length)
    out := warn 48 l col s!"Code fence style: use {target} instead of {f.mark}"
      (whole l newLine) :: out
  if l.kind == "open" && !p.blank && p.kind != "front" then
    out := warn 31 l col "No blank line before fenced code block"
      (insertNL l.offset) :: out
  if l.kind == "close" && !n.blank then
    out := warn 31 l col "No blank line after fenced code block"
      (insertNL l.stop) :: out
  if l.kind == "open" && ["","md","markdown"].contains f.lang then
    for i in [l.no:d.lines.size] do
      let inner := d.lines[i]!
      if inner.kind != "code" then break
      if (strip inner.text).startsWith f.mark then
        let suggested := f.mark ++ firstN f.mark 1
        out := warn 70 l col s!"Nested {f.mark} at line {inner.no} closes block prematurely — use {suggested} for outer fence" :: out
        break
  return out

private def hrIssues (d : Doc) (p b n : Block) (first : String) :
    List Issue := Id.run do
  let mut out := []
  let l := b.line
  let style := get d.opts "MD035.style" "consistent"
  let target := if style == "consistent" then first else style
  if strip b.body != target && style != "any" then
    out := warn 35 l (b.column+1) s!"Horizontal rule style should be \"{target}\""
      (edit l b.column 0 target) :: out
  if !p.blank && p.depth == b.depth && p.line.kind != "front" then
    out := warn 65 l 1 "Missing blank line before horizontal rule" (insertNL l.offset) :: out
  if !n.blank && n.depth == b.depth then
    out := warn 65 l (l.text.length+1) "Missing blank line after horizontal rule"
      (insertNL l.stop) :: out
  return out

private def quoteIssues (d : Doc) (pp p b : Block) : List Issue := Id.run do
  let l := b.line
  let mut out := []
  if p.item.isNone || p.depth == b.depth then
    for (pos, width) in b.quotes do
      if b.item.isNone || width == 1 then
        out := warn 27 l (pos+1) "Multiple spaces after quote marker (>)"
          (edit l pos width "") :: out
  if p.line.blank && pp.depth > 0 then
    out := warn 28 p.line 1 s!"Blank line inside blockquote (level {b.depth})" (whole p.line ">") :: out
  return out

private def numbering (d : Doc) (blocks : Array Block) : List Issue := Id.run do
  let mut issues := []
  let mut lines := #[]
  for b in blocks.push default do
    if b.ordered then
      lines := lines.push b
    else if b.line.no == 0 || !b.blank then
      let style := get d.opts "MD029.style" "one-or-ordered"
      let configured := !["one-or-ordered","one_or_ordered"].contains style
      let base := (lines[0]?.bind (fun x => x.item.bind (·.value))).getD 1
      let uniform := lines.all (fun x => x.item.bind (·.value) == some 1)
      if !uniform || configured then
        for x in lines, idx in [:lines.size] do
          let val := (x.item.bind (·.value)).getD 1
          let goal := if style == "one" then 1 else if style == "zero" then 0 else base + idx
          if val != goal then
            let desc := if configured then "configured style '" ++ style ++ "'" else "list style 'ordered'"
            issues := warn 29 x.line (x.column+1)
              s!"Ordered list item number {val} does not match {desc} (expected {goal})"
              (edit x.line x.column (toString val).length (toString goal)) :: issues
      lines := #[]
  return issues

def check (d : Doc) : List Issue := Id.run do
  let blocks := d.lines.map parse
  let mut out : List Issue := []
  let mut firstHR := ""
  let backs := d.lines.countP (fun l => l.kind == "open" && (strip l.text).startsWith "```")
  let tildes := d.lines.countP (fun l => l.kind == "open" && (strip l.text).startsWith "~~~")
  let firstFence := if backs+tildes == 0 then "" else if backs >= tildes then "`" else "~"
  let bullets := blocks.toList.filterMap fun b => if b.line.skip || b.ordered then none else b.item.map Marker.sym
  if !bullets.isEmpty then out := numbering d blocks
  let firstBullet := ["*","+"].foldl (fun best sym => if bullets.count sym > bullets.count best then sym else best) "-"
  let mut opened : Option Fence := none
  let mut stack : List Level := []
  let mut p : Block := default
  let mut pp : Block := default
  for b in blocks do
    let l := b.line
    let n := blocks[l.no]?.getD default
    let nn := blocks[l.no+1]?.getD default
    if l.kind == "open" || l.kind == "close" then
      let f := readFence l
      out := fenceIssues d p.line n.line f firstFence ++ out
      if l.kind == "open" then
        opened := some f
      else
        if let some op := opened then
          if let some w := shellIssue d op.line op.lang l.no then out := w :: out
        opened := none
      if l.indent == 0 then stack := []
    else if !l.skip then
      if b.depth > 0 then out := quoteIssues d pp p b ++ out
      if b.depth != p.depth then stack := []
      if b.hr && b.indent < 4 then
        -- A dash underline immediately after text is a setext heading.
        unless b.body.startsWith "-" && !(strip b.body).contains " " &&
            !p.blank && p.depth == b.depth && p.item.isNone && !p.hr do
          if firstHR.isEmpty then firstHR := strip b.body
          out := hrIssues d p b n firstHR ++ out
        stack := []
      else if let some m := b.item then
        unless stack.isEmpty && b.indent ≥ 4 do
          let multi := !n.blank && n.item.isNone && n.indent > b.indent
          let (levels, issues) := listIssues d b m firstBullet stack multi
          stack := levels
          out := issues ++ boundaries d pp p b n nn ++ out
      else
        if b.blank then
          if n.indent == 0 || n.blank then stack := []
        else if b.indent == 0 && !continuation p b n then stack := []
    pp := p
    p := b
  if !firstFence.isEmpty || get d.opts "MD046.style" == "fenced" then
    for b in blocks do
      let l := b.line
      if !l.skip && !l.blank && (l.indent >= 4 || l.text.startsWith "\t") &&
          (d.line (l.no-1)).blank && b.item.isNone then
        out := warn 46 l 1 "Use fenced code blocks" (edit l 0 0 ("\u0060\u0060\u0060\n" ++ lstrip l.text)) :: out
  if let some f := opened then
    if f.line.no == d.lines.size then return out.reverse
    let sep := "\n"
    let close := sep ++ firstN f.line.text f.start ++ f.mark
    let pos := d.src.utf8ByteSize
    out := warn 46 f.line (f.start+1) s!"Code block opened with '{f.mark}' but never closed"
      (some ⟨pos, pos, close⟩) :: out
  return out.reverse

end Rum.Blocks
