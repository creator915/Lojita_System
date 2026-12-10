import Std
import Tmd.Types
import Tmd.Unicode
import Tmd.ScreenInk
import Tmd.Graphics
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Tmd.Tui

open Tmd.Types LojitaCtx.Posix LojitaCtx.Io

structure Link where
  label : String
  target : String
  deriving Inhabited

structure Inline where
  text : String := ""
  links : List Link := []
  deriving Inhabited

-- Consume through a matched closing delimiter, respecting nesting and escaping.
private def through (op cl : Char) : List Char → List Char → Nat → Option (String × List Char)
  | [], _, _ => none
  | '\\' :: c :: rest, acc, d => through op cl rest (c :: acc) d
  | c :: rest, acc, d =>
    if c == cl && d == 0 then some (String.ofList acc.reverse, rest)
    else through op cl rest (c :: acc) (if c == op then d+1 else if c == cl then d-1 else d)

private def destination (s : String) : String :=
  let cs := (strip s).toList
  if cs.head? == some '<' then String.ofList (cs.tail.takeWhile (· != '>'))
  else String.ofList (cs.takeWhile (!·.isWhitespace))

private def inlineLink (cs : List Char) : Option (Link × List Char) := do
  let (label, '(' :: rest) ← through '[' ']' cs [] 0 | none
  let (dest, tail) ← through '(' ')' rest [] 0
  return (⟨label, destination dest⟩, tail)

-- Keep the readable code span; markup inside it is literal, not a link.
private def spanEnd (tick : Char) (width : Nat) : Nat → List Char → List Char →
    Option (String × List Char)
  | 0, _, _ | _, [], _ => none
  | n+1, c :: cs, acc =>
    if c == tick then
      let more := cs.takeWhile (· == tick)
      let rest := cs.drop more.length
      if more.length + 1 == width then some (String.ofList acc.reverse, rest)
      else spanEnd tick width n rest (more ++ c :: acc)
    else spanEnd tick width n cs (c :: acc)

private def scanInline (fuel : Nat) (cs : List Char) (acc : String) (rev : List Link) : Inline :=
  match fuel, cs with
  | 0, _ | _, [] => ⟨acc, rev.reverse⟩
  | n+1, '\\' :: c :: tail => scanInline n tail (acc.push c) rev
  | n+1, '!' :: '[' :: tail =>
    match inlineLink tail with
    | some (ln, rest) => scanInline n rest (acc ++ "[image: " ++ ln.label ++ "]") (ln :: rev)
    | none => scanInline n tail (acc ++ "![") rev
  | n+1, '[' :: tail =>
    match inlineLink tail with
    | some (ln, rest) => scanInline n rest (acc ++ ln.label) (ln :: rev)
    | none => scanInline n tail (acc.push '[') rev
  | n+1, c :: tail =>
    if c.toNat == 96 then
      let more := tail.takeWhile (· == c)
      let rest := tail.drop more.length
      match spanEnd c (more.length+1) n rest [] with
      | some (body, afterSpan) => scanInline n afterSpan (acc ++ body) rev
      | none => scanInline n rest (acc ++ rep (more.length+1) c) rev
    else if c == '*' || c == '_' then
      let width := if tail.head? == some c then 2 else 1
      let rest := tail.drop (width-1)
      let startsWord := c == '*' || acc.isEmpty || !(acc.toList.getLast?.getD ' ').isAlphanum
      if startsWord && !(rest.head?.getD ' ').isWhitespace then
        match spanEnd c width n rest [] with
        | some (body, afterSpan) => scanInline n afterSpan (acc ++ body) rev
        | none => scanInline n rest (acc ++ rep width c) rev
      else scanInline n rest (acc ++ rep width c) rev
    else scanInline n tail (acc.push c) rev

def inlineText (s : String) : Inline := scanInline s.length s.toList "" []

inductive Face where
  | normal | heading | quote | code | fence | bullet | todo | checked | rule
  deriving BEq, Inhabited

structure Row where
  raw : String := ""
  text : String := ""
  face : Face := .normal
  links : List Link := []
  deriving Inhabited

structure Node where
  title : String
  row : Nat
  parents : List Nat
  children : Bool := false
  deriving Inhabited

structure Document where
  file : Option String := none
  rows : Array Row := #[]
  nodes : Array Node := #[]
  links : Array (Nat × Link) := #[]
  original : String := ""
  finalLF : Bool := false
  edited : Bool := false
  deriving Inhabited

private def indentChar (c : Char) := c == ' ' || c == '\t'
private def withoutCR (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

private def bulletWidth : List Char → Nat
  | '-' :: c :: _ | '+' :: c :: _ | '*' :: c :: _ => if indentChar c then 1 else 0
  | cs =>
    let digits := cs.takeWhile Char.isDigit
    match cs.drop digits.length with
    | stop :: sp :: _ =>
      if !digits.isEmpty && (stop == '.' || stop == ')') && indentChar sp then digits.length + 1 else 0
    | _ => 0

private def taskBox (raw : String) : Option (Nat × Bool) := do
  let cs := raw.toList
  let lead := cs.takeWhile indentChar
  let body := cs.drop lead.length
  let marker := bulletWidth body
  if marker == 0 then none else
    let spaces := (body.drop marker).takeWhile indentChar
    let i := lead.length + marker + spaces.length
    match cs.drop i with
    | '[' :: c :: ']' :: rest =>
      if (c == ' ' || c == 'x' || c == 'X') && (rest.head?.getD ' ').isWhitespace then
        some (i+1, c != ' ')
      else none
    | _ => none

private def fenceMark (s : String) : Option (Char × Nat × String) := do
  let cs := s.toList
  let indent := cs.takeWhile (· == ' ')
  if indent.length > 3 then none else
    let tail := cs.drop indent.length
    let c ← tail.head?
    let n := (tail.takeWhile (· == c)).length
    if (c.toNat == 96 || c == '~') && n >= 3 then some (c, n, strip (String.ofList (tail.drop n)))
    else none

private def plainRow (raw : String) : Row := Id.run do
  let s := withoutCR raw
  let body := s.trimAsciiStart.toString
  let inl := inlineText s
  if let some (_, chk) := taskBox s then
    return ⟨raw, inl.text, if chk then .checked else .todo, inl.links⟩
  if body.startsWith ">" then
    let qt := inlineText ((body.drop 1).trimAsciiStart.toString)
    return ⟨raw, "│ " ++ qt.text, .quote, qt.links⟩
  if bulletWidth body.toList != 0 then return ⟨raw, inl.text, .bullet, inl.links⟩
  let trim := strip s
  if trim.length >= 3 && (['-','*','_'].any fun x => trim.toList.all (· == x)) then
    return ⟨raw, "────────────", .rule, []⟩
  return ⟨raw, inl.text, .normal, inl.links⟩

private def outlineNodes (hs : List H) (numRows : Nat) : Array Node := Id.run do
  let zeroBased := hs.any (fun h => h.line == 0)
  let mut stack : List (Nat × Nat) := []
  let mut out : Array Node := #[]
  for h in hs do
    stack := stack.dropWhile (fun p => p.1 >= h.level)
    if let some (_, i) := stack.head? then out := out.modify i (fun n => {n with children := true})
    let i := out.size
    let row := min (numRows-1) (if zeroBased then h.line else h.line - 1)
    out := out.push ⟨(inlineText h.title).text, row, stack.map Prod.snd, false⟩
    stack := (h.level, i) :: stack
  return out

def document (src : String) (hs : List H) (file : Option String) : Document := Id.run do
  let ls := src.splitOn "\n"
  let finalLF := src.endsWith "\n"
  let ls := if finalLF then ls.dropLast else ls
  let nodes := outlineNodes hs ls.length
  let mut hi := 0
  let mut rows : Array Row := #[]
  let mut links : Array (Nat × Link) := #[]
  let mut fence : Option (Char × Nat) := none
  for raw in ls do
    let row := rows.size
    let s := withoutCR raw
    let mark := fenceMark s
    let head? := nodes[hi]?
    let isHead := head?.any (fun h => h.row == row)
    let mut r : Row := {}
    if isHead then
      let h := head?.getD default
      r := ⟨raw, h.title, .heading, (inlineText s).links⟩
      hi := hi+1
    else if let some (c,n) := fence then
      if mark.any (fun (ch,w,t) => c == ch && w >= n && t.isEmpty) then
        fence := none
        r := ⟨raw, "└─", .fence, []⟩
      else r := ⟨raw, "│ " ++ s, .code, []⟩
    else if let some (c,n,lang) := mark then
      fence := some (c,n)
      r := ⟨raw, "┌─ " ++ lang, .fence, []⟩
    else if s.startsWith "    " || s.startsWith "\t" then
      if (taskBox s).isSome then r := plainRow raw else r := ⟨raw,s,.code,[]⟩
    else r := plainRow raw
    rows := rows.push r
    for l in r.links do links := links.push (row,l)
  return {file, rows, nodes, links, original := src, finalLF}

def Document.serialize (d : Document) : String :=
  String.intercalate "\n" (d.rows.toList.map Row.raw) ++ (if d.finalLF then "\n" else "")

def Document.flipTask (d : Document) (i : Nat) : Option Document := do
  let r ← d.rows[i]?
  if r.face != .todo && r.face != .checked then none else
    let (col, chk) ← taskBox r.raw
    let cs := r.raw.toList
    let raw := String.ofList (cs.take col ++ (if chk then ' ' else 'x') :: cs.drop (col+1))
    return {d with rows := d.rows.setIfInBounds i (plainRow raw), edited := true}

-- Store the original fields, not a normalized reprint of the table. A commit
-- can splice a single field and leave other fields, padding and CRLF intact.
structure PipeRow where
  opening : String := ""
  fields : Array String := #[]
  closing : String := ""
  cr : String := ""
  deriving Inhabited

private def parsePipeRow (raw : String) : Option PipeRow := Id.run do
  let mut parts : Array String := #[]
  let mut field := ""
  let mut escaped := false
  for c in (withoutCR raw).toList do
    if c == '|' && !escaped then
      parts := parts.push field
      field := ""
    else field := field.push c
    escaped := c == '\\' && !escaped
  if parts.isEmpty then return none
  parts := parts.push field
  let first := parts[0]?.getD ""
  let last := parts.back?.getD ""
  let l := first.toList.all indentChar
  let r := last.toList.all indentChar
  let fields := parts.extract (if l then 1 else 0) (parts.size - (if r then 1 else 0))
  if fields.isEmpty then return none
  return some {opening := if l then first ++ "|" else "", fields,
               closing := if r then "|" ++ last else "", cr := if raw.endsWith "\r" then "\r" else ""}

private def PipeRow.source (p : PipeRow) : String :=
  p.opening ++ String.intercalate "|" p.fields.toList ++ p.closing ++ p.cr

private def alignmentField (raw : String) : Bool :=
  let cs := (strip raw).toList
  let a := if cs.head? == some ':' then cs.tail else cs
  let dashes := if a.getLast? == some ':' then a.dropLast else a
  !dashes.isEmpty && dashes.all (· == '-')

-- The editor exposes literal pipes. Before a pipe, 2n+1 backslashes encode
-- n literal backslashes plus the pipe. Before a structural delimiter, 2n
-- encode n backslashes. Other Markdown escapes are left as source text.
private def decodeField (s : String) (endsAtPipe : Bool) : String := Id.run do
  let mut value := ""
  let mut count := 0
  for c in s.toList do
    if c == '\\' then count := count + 1
    else
      value := (value ++ rep (if c == '|' then count/2 else count) '\\').push c
      count := 0
  return value ++ rep (if endsAtPipe then count/2 else count) '\\'

private def encodeField (s : String) (endsAtPipe : Bool) : String := Id.run do
  let mut raw := ""
  let mut count := 0
  for c in s.toList do
    if c == '\\' then count := count+1
    else
      raw := (raw ++ rep (if c == '|' then count*2+1 else count) '\\').push c
      count := 0
  return raw ++ rep (if endsAtPipe then count*2 else count) '\\'

private def fieldParts (raw : String) : String × String × String :=
  let chars := raw.toList
  let lead := chars.takeWhile indentChar
  let rest := chars.drop lead.length
  let trail := rest.reverse.takeWhile indentChar
  (String.ofList lead, String.ofList (rest.take (rest.length-trail.length)), String.ofList trail.reverse)

private def PipeRow.value (p : PipeRow) (x : Nat) : String :=
  let (_,payload,trail) := fieldParts (p.fields[x]?.getD "")
  decodeField payload (trail.isEmpty && (x+1 < p.fields.size || !p.closing.isEmpty))

private def PipeRow.setValue (p : PipeRow) (x : Nat) (value : String) : Option PipeRow := do
  let old ← p.fields[x]?
  if value.contains '\r' || value.contains '\n' then none else
    let (lead,_,trail) := fieldParts old
    let (_,text,_) := fieldParts value
    if text == p.value x then return p
    -- Without these guards, an empty edge cell in an unframed row ("a|b")
    -- would be mistaken for an optional leading/trailing delimiter on reload.
    let l := if x == 0 && text.isEmpty && p.opening.isEmpty then "|" else p.opening
    let r := if x+1 == p.fields.size && text.isEmpty && p.closing.isEmpty then "|" else p.closing
    let field := lead ++ encodeField text (trail.isEmpty && (x+1 < p.fields.size || !r.isEmpty)) ++ trail
    return {p with opening := l, fields := p.fields.setIfInBounds x field, closing := r}

structure Grid where
  firstLine : Nat := 0
  lines : Array PipeRow := #[]     -- Header followed by body rows; never the alignment row.
  width : Nat := 0
  y : Nat := 0
  x : Nat := 0
  draft : String := ""
  cursor : Nat := 0
  deriving Inhabited

private def Grid.lineAt (g : Grid) (y : Nat) :=
  g.firstLine + y + (if y == 0 then 0 else 1)

private def Grid.field (g : Grid) := (g.lines[g.y]?.getD {}).value g.x

private def sourcePipe (d : Document) (i : Nat) : Option PipeRow := do
  let r ← d.rows[i]?
  match r.face with
  | .code | .fence | .heading | .quote => none
  | _ => parsePipeRow r.raw

private def startsTable (d : Document) (i : Nat) : Option PipeRow := do
  let header ← sourcePipe d i
  let sep ← sourcePipe d (i+1)
  if sep.fields.size == header.fields.size && sep.fields.all alignmentField &&
      !header.fields.all alignmentField then some header else none

def tableAt (d : Document) (line : Nat) : Option Grid := Id.run do
  if (sourcePipe d line).isNone then return none
  let mut i := line
  for _ in [:line+1] do
    if let some head := startsTable d i then
      let mut lines := #[head]
      let mut cols := head.fields.size
      for j in [i+2:d.rows.size] do
        let some r := sourcePipe d j | break
        if (startsTable d j).isSome then break
        lines := lines.push r
        cols := max cols r.fields.size
      let y := line - (i+1)
      if y < lines.size then return some {firstLine := i, lines, width := cols, y}
    if i == 0 || (sourcePipe d (i-1)).isNone then break
    i := i-1
  return none

def Grid.commit (g : Grid) (d : Document) : Option (Grid × Document) := do
  let row ← g.lines[g.y]?
  let changed ← row.setValue g.x g.draft
  let i := g.lineAt g.y
  let original ← d.rows[i]?
  let raw := changed.source
  let next := {g with lines := g.lines.setIfInBounds g.y changed, draft := "", cursor := 0}
  if raw == original.raw then return (next,d)
  let rendered := plainRow raw
  let links := (d.links.filter (fun q => q.1 < i)) ++ (rendered.links.map (i, ·)).toArray ++
               (d.links.filter (fun q => q.1 > i))
  return (next,{d with rows := d.rows.setIfInBounds i rendered, links, edited := true})

inductive Key where
  | char (ch : Char)
  | up | down | left | right | first | last | prevPage | nextPage
  | enter | tab | backTab | escape | backspace | deleteChar | clearText | interrupt | redraw | help | ignore
  deriving BEq, Inhabited

inductive Decoder where
  | plain | esc | csi (params : String) | ss3
  | utf (bytes : List UInt8) (missing : Nat)
  deriving BEq, Inhabited

private def startByte (b : UInt8) : Decoder × List Key :=
  match b.toNat with
  | 3 => (.plain,[.interrupt])
  | 4 | 6 => (.plain,[.nextPage])
  | 2 => (.plain,[.prevPage])
  | 8 | 127 => (.plain,[.backspace])
  | 9 => (.plain,[.tab])
  | 10 | 13 => (.plain,[.enter])
  | 12 => (.plain,[.redraw])
  | 21 => (.plain,[.clearText])
  | 27 => (.esc,[])
  | n => if n >= 32 && n < 127 then (.plain,[.char (Char.ofNat n)])
         else if n >= 194 && n <= 244 then (.utf [b] (if n < 224 then 1 else if n < 240 then 2 else 3),[])
         else (.plain,[])

private def specialKey (ch : Char) (p : String) : Key :=
  match ch with
  | 'A' => .up | 'B' => .down | 'C' => .right | 'D' => .left
  | 'H' => .first | 'F' => .last | 'Z' => .backTab
  | '~' =>
    match (p.splitOn ";").head? with
    | some "1" | some "7" => .first
    | some "4" | some "8" => .last
    | some "3" => .deleteChar
    | some "5" => .prevPage | some "6" => .nextPage
    | some "11" => .help
    | _ => .ignore
  | 'P' => .help
  | _ => .ignore

private def feedByte (s : Decoder) (b : UInt8) : Decoder × List Key :=
  let c := Char.ofNat b.toNat
  match s with
  | .plain => startByte b
  | .esc =>
    if c == '[' then (.csi "",[])
    else if c == 'O' then (.ss3,[])
    else let (next, keys) := startByte b; (next,.escape :: keys)
  | .ss3 => (.plain,[specialKey c ""])
  | .csi p =>
    if b >= 64 && b <= 126 then (.plain,[specialKey c p])
    else if b == 27 then (.esc,[])
    else if b >= 32 && b < 64 && p.length < 24 then (.csi (p.push c),[])
    else (.plain,[])
  | .utf bs n =>
    if b < 128 || b >= 192 then startByte b
    else if n <= 1 then
      let chars := ((String.fromUTF8? (bs ++ [b]).toByteArray).getD "").toList
      (.plain,chars.map Key.char)
    else (.utf (bs ++ [b]) (n-1),[])

def decode (s : Decoder) (bs : List UInt8) : Decoder × List Key := Id.run do
  let mut st := s
  let mut rev := []
  for b in bs do
    let (next, keys) := feedByte st b
    st := next
    rev := keys.reverse ++ rev
  return (st,rev.reverse)

inductive Pane where
  | tree | body | files
  deriving BEq, Inhabited

inductive Mode where
  | browse | query | help | themes | links | table | editCell | tableHelp
  deriving BEq, Inhabited

inductive Intent where
  | idle | quit | loadDoc (path fragment : String) | saveDoc (path : String)
  deriving Inhabited

abbrev Thumbnailer := ByteArray → Nat → Nat → Option ScreenInk.Thumb

structure Config where
  opts : Opts
  dir : String := ""
  paths : Array String := #[]
  scan : Option (String → List H) := none
  decodeThumb : Option Thumbnailer := none

structure UI where
  doc : Document := {}
  pane : Pane := .tree
  mode : Mode := .browse
  grid : Grid := {}
  heading : Nat := 0
  row : Nat := 0
  pan : Nat := 0
  folded : List Nat := []
  fileSel : Nat := 0
  fileFilter : String := ""
  choice : Nat := 0
  queryText : String := ""
  findText : String := ""
  findPane : Pane := .tree
  origin : Nat := 0
  prevFilter : String := ""
  theme : String := "default"
  overlays : List (String × Graphics.Tile) := []
  pictures : List (String × Option ScreenInk.Thumb) := []
  rgb : Bool := false
  color : Bool := true
  note : String := ""
  size : Winsize := {}
  intent : Intent := .idle
  deriving Inhabited

def themeNames : List String := ["OceanDark","Nord","Dracula","Solarized","Monokai","Gruvbox","TokyoNight","CatppuccinMocha"]

def initial (opts : Opts) : UI := {
  theme := opts.theme.getD "OceanDark"
  rgb := opts.colorMode == some "rgb"
  color := !(["none","never","off","monochrome"].contains (opts.colorMode.getD "").toLower)
}

private def contentHeight (u : UI) := max 1 (u.size.rows - 4)

private def atHeading (d : Document) (row : Nat) : Nat := Id.run do
  let mut best := 0
  for i in [:d.nodes.size] do
    if d.nodes[i]!.row > row then break
    best := i
  return best

def gotoHeading (u : UI) (id : Nat) : UI :=
  let i := min (u.doc.nodes.size-1) id
  match u.doc.nodes[i]? with
  | none => u
  | some h => {u with heading := i, row := h.row, pan := 0,
                       folded := u.folded.filter (!h.parents.contains ·)}

def gotoRow (u : UI) (line : Nat) : UI :=
  let r := min (u.doc.rows.size-1) line
  let i := atHeading u.doc r
  let parents := (u.doc.nodes[i]?.getD default).parents
  {u with row := r, heading := i, pan := 0, folded := u.folded.filter (!parents.contains ·)}

def withDoc (u : UI) (opts : Opts) (d : Document) : UI :=
  let pane := if d.nodes.isEmpty || opts.atLine.isSome then Pane.body else Pane.tree
  let v := {u with doc := d, pane, mode := .browse, grid := {}, folded := [], findText := "",
                   choice := 0, note := "", intent := .idle}
  gotoRow v ((opts.atLine.getD 1)-1)

def visibleHeads (u : UI) : List Nat :=
  (List.range u.doc.nodes.size).filter fun i => !(u.doc.nodes[i]!.parents.any (u.folded.contains ·))

private def includes (needle hay : String) := (Unicode.lower hay).contains (Unicode.lower needle)

def fileList (cfg : Config) (u : UI) : List String :=
  if u.fileFilter.isEmpty then cfg.paths.toList
  else cfg.paths.toList.filter (includes u.fileFilter ·)

private def currentPos (u : UI) : Nat := match u.pane with
  | .files => u.fileSel | .tree => u.heading | .body => u.row

private def joinPath (dir path : String) : String :=
  if path.startsWith "/" || dir == "." || dir.isEmpty then path
  else (if dir.endsWith "/" then dir else dir ++ "/") ++ path

private def pathIn (dir p : String) : String :=
  let dropDot := fun (s : String) => if s.startsWith "./" then (s.drop 2).toString else s
  let d := dropDot dir
  let f := dropDot p
  if d == "." || d.isEmpty || f.startsWith (if d.endsWith "/" then d else d ++ "/") then p
  else joinPath dir p

private def chooseFile (cfg : Config) (u : UI) : UI :=
  match (fileList cfg u)[u.fileSel]? with
  | some p => {u with mode := .browse, intent := .loadDoc (pathIn cfg.dir p) ""}
  | none => {u with note := "No matching files"}

private def clippedMove (p n : Nat) (down : Bool) (amount : Nat) :=
  min (n-1) (if down then p+amount else p-amount)

def move (cfg : Config) (u : UI) (down : Bool) (amount : Nat) : UI :=
  match u.pane with
  | .files => {u with fileSel := clippedMove u.fileSel (fileList cfg u).length down amount}
  | .body => gotoRow u (clippedMove u.row u.doc.rows.size down amount)
  | .tree =>
    let vis := visibleHeads u
    let n := clippedMove (vis.idxOf u.heading) vis.length down amount
    gotoHeading u (vis[n]?.getD 0)

private def finishMove (cfg : Config) (u : UI) (toEnd : Bool) : UI :=
  let amount := match u.pane with
    | .files => cfg.paths.size | .body => u.doc.rows.size | .tree => u.doc.nodes.size
  move cfg u toEnd amount

private def toggleFold (u : UI) : UI :=
  if (u.doc.nodes[u.heading]?.getD default).children then
    if u.folded.contains u.heading then {u with folded := u.folded.erase u.heading}
    else {u with folded := u.heading :: u.folded}
  else u

private def sideMove (u : UI) (right : Bool) : UI := Id.run do
  if u.pane == .files then return u
  if u.pane == .body then
    let line := (u.doc.rows[u.row]?.getD default).text
    return {u with pan := if right then min (line.length*2) (u.pan+8) else u.pan-8}
  let n := u.doc.nodes[u.heading]?.getD default
  if right then
    if u.folded.contains u.heading then return toggleFold u
    if n.children then return gotoHeading u (u.heading+1)
    return {u with pane := .body}
  if n.children && !u.folded.contains u.heading then return toggleFold u
  if let some p := n.parents.head? then return gotoHeading u p
  return u

private def switchPane (u : UI) : UI :=
  match u.pane with
  | .files => u
  | .tree => {u with pane := .body}
  | .body => {u with pane := .tree, pan := 0}

private def matchesFor (u : UI) (p : Pane) (q : String) : List Nat :=
  match p with
  | .tree => (List.range u.doc.nodes.size).filter (fun i => includes q u.doc.nodes[i]!.title)
  | .body => (List.range u.doc.rows.size).filter (fun i =>
      let r := u.doc.rows[i]!
      includes q r.text || includes q r.raw)
  | .files => []

private def takeMatch (u : UI) (p : Pane) (q : String) (start : Nat) (forward equalOK : Bool) : UI :=
  let hits := matchesFor u p q
  let seq := if forward then hits else hits.reverse
  let match? := (seq.find? (fun i =>
    (if forward then i > start else i < start) || (equalOK && i == start))).orElse (fun _ => seq.head?)
  match match? with
  | none => {u with note := "No matches"}
  | some i =>
    let v := {u with pane := p, note := toString (hits.idxOf i + 1) ++ "/" ++ toString hits.length ++ " matches"}
    if p == .tree then gotoHeading v i else gotoRow v i

private def beginQuery (u : UI) (p : Pane) : UI :=
  let v := {u with pane := p}
  {v with mode := .query, queryText := if p == .files then v.fileFilter else "",
          prevFilter := u.fileFilter, origin := currentPos v, note := ""}

private def editQuery (u : UI) (q : String) : UI :=
  let v := {u with queryText := q, note := ""}
  if u.pane == .files then {v with fileFilter := q, fileSel := 0}
  else if q.isEmpty then
    if u.pane == .tree then gotoHeading v u.origin else gotoRow v u.origin
  else takeMatch v u.pane q u.origin true true

private def queryKey (cfg : Config) (u : UI) (key : Key) : UI :=
  match key with
  | .escape =>
    let v := {u with mode := .browse, note := ""}
    match u.pane with
    | .files => {v with fileFilter := u.prevFilter, fileSel := u.origin}
    | .tree => gotoHeading v u.origin | .body => gotoRow v u.origin
  | .enter =>
    if u.pane == .files then chooseFile cfg u
    else {u with mode := .browse, findText := u.queryText, findPane := u.pane}
  | .up | .down =>
    if u.pane == .files then move cfg u (key == .down) 1 else u
  | .backspace => editQuery u ((u.queryText.dropEnd 1).toString)
  | .clearText => editQuery u ""
  | .char c => if u.queryText.length < 1024 then editQuery u (u.queryText.push c) else u
  | _ => u

private def nextMatch (u : UI) (forward : Bool) : UI :=
  if u.findText.isEmpty || u.pane == .files then {u with note := "Use / to search"}
  else takeMatch u u.findPane u.findText (if u.findPane == .body then u.row else u.heading) forward false

private abbrev slug := Unicode.slug

private def jumpFragment (u : UI) (frag : String) : UI :=
  let q := slug (frag.replace "%20" " ")
  let found := u.doc.nodes.findIdx? (fun n => slug n.title == q)
  match found with
  | some i => gotoHeading {u with pane := .body, note := ""} i
  | none => {u with note := "Heading not found: #" ++ frag}

private def linkTo (cfg : Config) (u : UI) (row : Nat) (ln : Link) : UI := Id.run do
  let u := gotoRow {u with mode := .browse, pane := .body} row
  if ln.target.startsWith "#" then return jumpFragment u (ln.target.drop 1).toString
  let pieces := ln.target.splitOn "#"
  let dest := pieces.head?.getD ""
  let frag := String.intercalate "#" pieces.tail
  if cfg.scan.isSome && !dest.contains ":" && !dest.isEmpty then
    let file := u.doc.file.getD ""
    let dir := String.intercalate "/" (file.splitOn "/").dropLast
    let candidate := joinPath (if dir.isEmpty && file.startsWith "/" then "/" else dir) dest
    if (u.doc.file.isSome && !dest.startsWith "/" && (dest.toLower.endsWith ".md" || dest.toLower.endsWith ".markdown")) || cfg.paths.any (fun p => pathIn cfg.dir p == candidate) then
      return {u with intent := .loadDoc candidate frag}
  return {u with note := "Link: " ++ ln.target}

private def linksMode (u : UI) : UI :=
  if u.doc.links.isEmpty then {u with note := "No links in this document"}
  else {u with mode := .links, choice := (u.doc.links.findIdx? (fun x => x.1 >= u.row)).getD 0}

private def taskAction (u : UI) : UI :=
  match u.doc.flipTask u.row with
  | some d => {u with doc := d, note := if d.file.isSome then "Task toggled  ·  w to save" else "Task toggled"}
  | none => {u with note := "No task on this line"}

private def openTable (u : UI) (showError : Bool) : UI :=
  match tableAt u.doc u.row with
  | some g => {gotoRow u (g.lineAt g.y) with grid := g, mode := .table, note := ""}
  | none => if showError then {u with note := "No pipe table on this line"} else u

private def activate (cfg : Config) (u : UI) : UI :=
  match u.pane with
  | .files => chooseFile cfg u
  | .tree => {gotoHeading u u.heading with pane := .body}
  | .body =>
    let r := u.doc.rows[u.row]?.getD default
    match r.links with
    | [ln] => linkTo cfg u u.row ln
    | _ :: _ => linksMode u
    | [] => if r.face == .todo || r.face == .checked then taskAction u else openTable u false

private def space (cfg : Config) (u : UI) : UI :=
  match u.pane with
  | .files => chooseFile cfg u
  | .tree => toggleFold u
  | .body =>
    if (u.doc.rows[u.row]?.getD default).face == .todo || (u.doc.rows[u.row]?.getD default).face == .checked
    then taskAction u else move cfg u true (contentHeight u)

private def wantSave (u : UI) : UI :=
  if !u.doc.edited then {u with note := "No changes to save"}
  else match u.doc.file with
    | some p => if p != "-" then {u with intent := .saveDoc p} else {u with note := "No file to save"}
    | none => {u with note := "No file to save"}

private def gridPoint (u : UI) (y x : Nat) : UI :=
  let g := u.grid
  let y := min y (g.lines.size-1)
  let width := (g.lines[y]?.getD {}).fields.size
  let g := {g with y, x := min x (width-1)}
  {gotoRow u (g.lineAt y) with grid := g, note := ""}

private def tabCell (u : UI) (forward : Bool) : UI :=
  let g := u.grid
  let n := (g.lines[g.y]?.getD {}).fields.size
  if forward then
    if g.x+1 < n then gridPoint u g.y (g.x+1)
    else if g.y+1 < g.lines.size then gridPoint u (g.y+1) 0 else u
  else if g.x > 0 then gridPoint u g.y (g.x-1)
  else if g.y > 0 then gridPoint u (g.y-1) g.width else u

private def beginCell (u : UI) (replaceText : Bool) : UI :=
  let draft := if replaceText then "" else u.grid.field
  {u with mode := .editCell, note := "", grid := {u.grid with draft, cursor := draft.length}}

private def endCell (u : UI) (commit : Bool) : UI :=
  if !commit then
    {u with mode := .table, grid := {u.grid with draft := "", cursor := 0}, note := "Cell edit cancelled"}
  else
    match u.grid.commit u.doc with
    | some (g,d) =>
      {u with doc := d, mode := .table, grid := g,
              note := if d.edited then "Cell committed in memory  ·  w to save  ·  Esc back" else ""}
    | none => {u with note := "Unable to commit cell"}

private def cellKey (u : UI) (k : Key) : UI :=
  let g := u.grid
  let p := min g.cursor g.draft.length
  let cursor := fun n => {u with grid := {g with cursor := n}}
  let splice := fun (atPos erase : Nat) (add : String) =>
    let chars := g.draft.toList
    let s := String.ofList (chars.take atPos ++ add.toList ++ chars.drop (atPos+erase))
    {u with grid := {g with draft := s, cursor := atPos+add.length}}
  match k with
  | .escape => endCell u false
  | .enter => endCell u true
  | .tab | .backTab =>
    let v := endCell u true
    if v.mode == .table then tabCell v (k == .tab) else v
  | .left => cursor (p-1) | .right => cursor (min (p+1) g.draft.length)
  | .first => cursor 0 | .last => cursor g.draft.length
  | .backspace => if p == 0 then u else splice (p-1) 1 ""
  | .deleteChar => splice p 1 ""
  | .clearText => {u with grid := {g with draft := "", cursor := 0}}
  | .char c => if c.toNat >= 32 && !(127 <= c.toNat && c.toNat <= 159) then
                  splice p 0 (String.singleton c) else u
  | _ => u

private def tableKey (u : UI) (k : Key) : UI :=
  let g := u.grid
  match k with
  | .char 'h' | .left => gridPoint u g.y (g.x-1)
  | .char 'l' | .right => gridPoint u g.y (g.x+1)
  | .char 'k' | .up => gridPoint u (g.y-1) g.x
  | .char 'j' | .down => gridPoint u (g.y+1) g.x
  | .tab | .backTab => tabCell u (k == .tab)
  | .char 'g' => gridPoint u 0 g.x | .char 'G' => gridPoint u g.lines.size g.x
  | .first => gridPoint u g.y 0 | .last => gridPoint u g.y g.width
  | .prevPage | .clearText => gridPoint u (g.y-contentHeight u) g.x
  | .nextPage => gridPoint u (g.y+contentHeight u) g.x
  | .enter | .char 'i' | .char 'e' => beginCell u false
  | .char 'r' => beginCell u true
  | .escape | .char 'q' => {u with mode := .browse, grid := {}, note := ""}
  | .char '?' | .help => {u with mode := .tableHelp, choice := 0}
  | .char 'w' =>
    let v := wantSave u
    match v.intent with
    | .saveDoc _ => {v with mode := .browse, grid := {}}
    | _ => v
  | _ => u

private def showThemes (u : UI) : UI :=
  {u with mode := .themes, choice := min (themeNames.length-1) ((themeNames.map String.toLower).idxOf u.theme.toLower)}

private def tableKeys : List String := [
  "Pipe tables", "e (content)      Open the table on this line",
  "h/j/k/l, arrows  Select a cell; up from the body reaches the header",
  "Tab / Shift-Tab  Next / previous cell, across rows",
  "g/G, Home/End    First/last row, first/last column",
  "Enter, e, i      Edit selected cell (r replaces it)",
  "←/→, Home/End    Move the text cursor while editing",
  "Bksp, Del, ^U    Delete left, delete right, or clear the cell",
  "Type | literally; the editor escapes it in Markdown.",
  "Enter in edit    Commit in memory; Tab commits and moves",
  "Esc in edit      Discard draft; Esc in table returns to content",
  "w outside edit   Explicitly save committed edits to the file"
]

def helpLines (pane : Pane) : List String :=
  (if pane == .files then [
    "Files", "j/k, ↑/↓          Select a Markdown file", "g/G, Home/End    First / last file",
    "/                Filter filenames", "Enter, Space     Open selected file", "Esc              Clear filter / quit"
  ] else [
    "Navigation", "Tab              Switch outline / content", "j/k, ↑/↓          Move down / up",
    "g/G, Home/End    First / last", "PgUp/PgDn        Scroll a page",
    "h/l, ←/→          Fold/parent or expand/child; pan in content", "Space            Toggle fold, task, or page down",
    "Enter            Jump to heading / follow link", "z / Z            Fold / expand all headings",
    "/                Search the focused pane", "s                Search document content", "n / N            Next / previous match",
    "o                Browse links", "x                Toggle a task on this line", "w                Save committed edits to the file",
    "Esc              Back to outline or file picker"
  ] ++ [""] ++ tableKeys) ++ ["", "t                Select a theme", "?                Show / hide this help", "q                Quit"]

private def modalKey (cfg : Config) (u : UI) (k : Key) : UI :=
  let n := match u.mode with
    | .themes => themeNames.length | .links => u.doc.links.size | .help => (helpLines u.pane).length
    | .tableHelp => tableKeys.length | _ => 0
  let up := fun (a : Nat) => {u with choice := u.choice-a}
  let down := fun (a : Nat) => {u with choice := min (n-1) (u.choice+a)}
  match k with
  | .escape | .char '?' | .help | .char 'q' => {u with mode := if u.mode == .tableHelp then .table else .browse}
  | .up | .char 'k' => up 1 | .down | .char 'j' => down 1
  | .prevPage | .clearText => up (contentHeight u) | .nextPage => down (contentHeight u)
  | .first | .char 'g' => {u with choice := 0} | .last | .char 'G' => {u with choice := n-1}
  | .enter | .char ' ' =>
    if u.mode == .themes then
      let name := themeNames[u.choice]?.getD "default"
      {u with mode := .browse, theme := name, note := "Theme: " ++ name}
    else if u.mode == .links then
      match u.doc.links[u.choice]? with
      | some (row,ln) => linkTo cfg u row ln
      | none => {u with mode := .browse}
    else {u with mode := if u.mode == .tableHelp then .table else .browse}
  | _ => u

private def browseKey (cfg : Config) (u : UI) (k : Key) : UI :=
  match k with
  | .char 'q' | .char 'Q' => {u with intent := .quit}
  | .escape | .backspace =>
    if u.pane == .files then
      if u.fileFilter.isEmpty then {u with intent := .quit} else {u with fileFilter := "", fileSel := 0}
    else if u.pane == .body && !u.doc.nodes.isEmpty then {u with pane := .tree}
    else if !cfg.paths.isEmpty then {u with pane := .files}
    else u
  | .char '?' | .help => {u with mode := .help, choice := 0}
  | .tab | .backTab => switchPane u
  | .char 'e' => if u.pane == .body then openTable u true else u
  | .enter => activate cfg u | .char ' ' => space cfg u
  | .char 'j' | .down => move cfg u true 1 | .char 'k' | .up => move cfg u false 1
  | .char 'h' | .left => sideMove u false | .char 'l' | .right => sideMove u true
  | .char 'g' | .first => finishMove cfg u false | .char 'G' | .last => finishMove cfg u true
  | .prevPage | .clearText => move cfg u false (contentHeight u)
  | .nextPage => move cfg u true (contentHeight u)
  | .char '/' => beginQuery u u.pane
  | .char 's' => beginQuery u (if u.pane == .files then .files else .body)
  | .char 'n' => nextMatch u true | .char 'N' => nextMatch u false
  | .char 'z' =>
    let top := (u.doc.nodes[u.heading]?.getD default).parents.getLast?.getD u.heading
    gotoHeading {u with folded := (List.range u.doc.nodes.size).filter (fun i => u.doc.nodes[i]!.children)} top
  | .char 'Z' => {u with folded := []}
  | .char 't' | .char 'T' => showThemes u
  | .char 'o' => if u.pane == .files then chooseFile cfg u else linksMode u
  | .char 'x' => if u.pane == .body then taskAction u else u
  | .char 'w' => if u.pane != .files then wantSave u else u
  | _ => u

private def keyName : Key → String
  | .char ' ' => "Space"
  | .char c => String.singleton c
  | .up => "Up" | .down => "Down" | .left => "Left" | .right => "Right"
  | .tab => "Tab" | .backTab => "BackTab" | .enter => "Enter" | .escape => "Esc"
  | .first => "Home" | .last => "End" | .prevPage => "PageUp" | .nextPage => "PageDown"
  | .help => "F1" | .backspace => "Backspace" | _ => ""

private def boundKey (cfg : Config) (k : Key) : Key :=
  let key := keyName k
  let binding := cfg.opts.keymap.find? fun (s,_) =>
    if s.length == 1 then s == key else s.toLower == key.toLower
  match binding.map Prod.snd with
  | some a => match a.replace "-" "_" with
    | "quit" | "exit" => .char 'q'
    | "up" | "move_up" | "prev" | "previous" => .up
    | "down" | "move_down" | "next" => .down
    | "left" | "collapse" => .left
    | "right" | "expand" => .right
    | "first" | "top" | "go_to_top" => .first
    | "last" | "bottom" | "go_to_bottom" => .last
    | "page_up" => .prevPage | "page_down" => .nextPage
    | "open" | "activate" | "select" | "follow_link" => .enter
    | "toggle" | "toggle_fold" | "toggle_collapse" => .char ' '
    | "switch_pane" | "toggle_pane" | "focus_next" => .tab
    | "search" | "search_headings" | "filter" => .char '/'
    | "search_content" => .char 's'
    | "next_match" => .char 'n' | "prev_match" => .char 'N'
    | "help" | "show_help" => .help | "theme" | "select_theme" => .char 't'
    | "edit_table" => .char 'e' | "toggle_checkbox" => .char 'x'
    | "save" | "write" => .char 'w'
    | _ => k
  | none => k

def handle (cfg : Config) (u : UI) (k : Key) : UI :=
  if k == .interrupt then {u with intent := .quit}
  else match u.mode with
    | .browse => browseKey cfg {u with note := ""} (boundKey cfg k)
    | .query => queryKey cfg u k
    | .table => tableKey u k | .editCell => cellKey u k
    | _ => modalKey cfg u k

private def between (n a b : Nat) := n >= a && n <= b

private def displayWidth (c : Char) : Nat :=
  let n := c.toNat
  if between n 0x300 0x36f || between n 0x1ab0 0x1aff || between n 0x1dc0 0x1dff ||
     between n 0xfe00 0xfe0f || between n 0xfe20 0xfe2f || n == 0x200d then 0
  else if between n 0x1100 0x115f || between n 0x2e80 0xa4cf || between n 0xac00 0xd7a3 ||
          between n 0xf900 0xfaff || between n 0xfe10 0xfe19 || between n 0xfe30 0xfe6f ||
          between n 0xff01 0xff60 || between n 0xffe0 0xffe6 || between n 0x1f300 0x1faff ||
          between n 0x20000 0x3fffd then 2
  else 1

-- All document, path, and query strings enter the ANSI stream only through this cell.
-- Never emit source control characters, even on an error/status line.
def cell (s : String) (w : Nat) (offset : Nat := 0) : String := Id.run do
  let mut col := 0
  let mut used := 0
  let mut out := ""
  for c in s.toList do
    let n := c.toNat
    let clean := if n < 32 || between n 0x7f 0x9f || between n 0x202a 0x202e || between n 0x2066 0x2069
                 then ' ' else c
    let width := if c == '\t' then 4-col%4 else displayWidth clean
    if width == 0 then
      if col > offset && used > 0 then out := out.push clean
    else
      if col >= offset+w then break
      let overlap := min (col+width) (offset+w) - max offset col
      if overlap > 0 then
        if overlap == width && c != '\t' then out := out.push clean
        else out := out ++ rep overlap ' '
        used := used + overlap
      col := col+width
  return out ++ rep (w-used) ' '

private def csi := "\x1b["
private def styled (code text : String) : String :=
  if code.isEmpty then text else csi ++ code ++ "m" ++ text ++ csi ++ "0m"

private def chromatic (u : UI) : Bool :=
  u.color && !(["mono","monochrome","none"].contains u.theme.toLower)

private def accent (u : UI) : String :=
  if !chromatic u then "" else ScreenInk.rgbParam true (ScreenInk.themeAccent u.theme) u.rgb

private def findNeedle (u : UI) (p : Pane) : String :=
  if u.mode == .query && u.pane == p then u.queryText
  else if u.findPane == p then u.findText else ""

private def selectedInk (u : UI) (active : Bool) : String :=
  if !active then accent u else
    let hue := accent u
    if hue.isEmpty then "7" else "7;1;" ++ hue

private def rowInk (u : UI) (r : Row) : String :=
  match r.face with
  | .heading => if chromatic u then "1;" ++ accent u else "1"
  | .quote | .checked => "2"
  | .code | .fence => if chromatic u then "33" else ""
  | .todo => if chromatic u then "32" else ""
  | .rule => accent u
  | _ => if !r.links.isEmpty && chromatic u then "36" else ""

private def boundStart (sel count slots : Nat) : Nat :=
  min (count-slots) (sel - slots/2)

private def boxTitle (u : UI) (title : String) (width : Nat) (active : Bool) : String :=
  let inner := width-2
  let used := min inner (title.length+4)
  let label := cell ("─ " ++ title ++ " ") used
  let line := if width == 1 then "┌" else "┌" ++ label ++ rep (inner-used) '─' ++ "┐"
  styled (if active then accent u else "") line

private def boxBottom (width : Nat) : String :=
  if width <= 1 then "└" else "└" ++ rep (width-2) '─' ++ "┘"

private def boxed (width : Nat) (inner : String) : String :=
  if width <= 1 then "│" else "│" ++ inner ++ "│"

private def outlineItem (u : UI) (inner : Nat) (id? : Option Nat) : String :=
  match id? with
  | none => rep inner ' '
  | some i =>
    let n := u.doc.nodes[i]!
    let cursor := i == u.heading
    let lead := (if cursor then "› " else "  ") ++ rep (2*n.parents.length) ' '
    let tw := if n.children then (if u.folded.contains i then "▸ " else "▾ ") else "  "
    let ink := if cursor then selectedInk u (u.pane == .tree) else ""
    styled ink (ScreenInk.highlight (cell (lead ++ tw ++ n.title) inner) (findNeedle u .tree) ink)

private def webTarget (url : String) : Bool :=
  (url.startsWith "https://" || url.startsWith "http://" || url.startsWith "mailto:") &&
    url.length <= 2048 && !url.toList.any (fun c =>
      c.isWhitespace || c.toNat < 32 || (c.toNat >= 127 && c.toNat <= 159))

private def clickTarget (uri text : String) : String :=
  if !webTarget uri then text else "\x1b]8;;" ++ uri ++ "\x1b\\" ++ text ++ "\x1b]8;;\x1b\\"

private def bodyItem (u : UI) (inner i : Nat) : String :=
  match u.doc.rows[i]? with
  | none => rep inner ' '
  | some r =>
    let on := i == u.row && u.pane == .body
    let lead := if on then "› " else "  "
    let used := min inner 2
    let text := cell lead used ++ cell r.text (inner-used) u.pan
    let q := findNeedle u .body
    let ink := if on then selectedInk u true else rowInk u r
    if r.face == .code && chromatic u && !on && q.isEmpty then ScreenInk.codeLine u.theme u.rgb text
    else
      let t := styled ink (ScreenInk.highlight text q ink)
      match r.links with | [ln] => clickTarget ln.target t | _ => t

private def imagePath (u : UI) (r : Row) : Option String := do
  if r.face == .code || r.face == .fence then none else
  let _ :: tail :: _ := r.raw.splitOn "![" | none
  let (ln,_) ← inlineLink tail.toList
  let path := ln.target.replace "%20" " "
  if path.isEmpty || path.startsWith "/" || path.contains ":" ||
     (path.splitOn "/").contains ".." || path.toList.any (fun c => c.toNat < 32) then none
  else
    let dir := String.intercalate "/" ((u.doc.file.getD "").splitOn "/").dropLast
    return joinPath dir path

private def bodyScreen (u : UI) (w slots start col : Nat) : Array String × String := Id.run do
  let mut out := #[]
  let mut graphics := ""
  for i in [start:min u.doc.rows.size (start+slots)] do
    if out.size >= slots then break
    out := out.push (bodyItem u w i)
    if let some path := imagePath u u.doc.rows[i]! then
      if let some tile := u.overlays.lookup path then
        if tile.w <= w && out.size + tile.h <= slots then
          graphics := graphics ++ csi ++ toString (3+out.size) ++ ";" ++ toString col ++ "H" ++ tile.data
          for _ in [:tile.h] do out := out.push (rep w ' ')
          continue
      if let some (some pic) := u.pictures.lookup path then
        for line in pic do
          if out.size >= slots then break
          out := out.push (ScreenInk.pixelLine line w u.rgb)
  return (out,graphics)

private def nextPicture (cfg : Config) (u : UI) : Option String := Id.run do
  if cfg.decodeThumb.isNone || cfg.opts.noImages || !u.color || u.pane == .files ||
    (u.mode != .query && u.mode != .browse) then return none
  let slots := contentHeight u
  let start := min (u.doc.rows.size-slots) u.row
  for i in [start:min u.doc.rows.size (start+min 30 slots)] do
    if let some p := imagePath u u.doc.rows[i]! then
      if !u.pictures.any (fun x => x.1 == p) then return some p
  return none

private def documentBox (u : UI) (w slots : Nat) : List String := Id.run do
  let split := w >= 38
  let outline := split || u.pane == .tree
  let content := split || u.pane == .body
  let lw := if split then max 15 (min 46 (w/3)) else if outline then w else 0
  let rw := w - lw
  let vis := visibleHeads u
  let startL := boundStart (vis.idxOf u.heading) vis.length slots
  let ids := (vis.drop startL).take slots |>.toArray
  let startR := min (u.doc.rows.size-slots) u.row
  let (drawn, gfx) := if content then bodyScreen u (rw-2) slots startR (lw+2) else (#[],"")
  let mut lines := #[]
  let titleL := if outline then boxTitle u "Outline" lw (u.pane == .tree) else ""
  let titleR := if content then boxTitle u "Content" rw (u.pane == .body) else ""
  lines := lines.push (titleL ++ titleR)
  for j in [:slots] do
    let ol := if outline then
      boxed lw (if j == 0 && vis.isEmpty then cell "  No headings" (lw-2) else outlineItem u (lw-2) ids[j]?)
      else ""
    let body := if content then boxed rw (drawn[j]?.getD (rep (rw-2) ' ')) else ""
    lines := lines.push (ol ++ body)
  let bottom := (if outline then boxBottom lw else "") ++ (if content then boxBottom rw else "")
  let restore := if gfx.isEmpty then "" else "\x1b7" ++ gfx ++ "\x1b8"
  return (lines.push (bottom ++ restore)).toList

private def entriesBox (u : UI) (title blank : String) (items : Array String) (sel w slots : Nat)
    (isHelp : Bool := false) : List String := Id.run do
  let start := if isHelp then min sel (items.size-slots) else boundStart sel items.size slots
  let mut lines := #[boxTitle u title w true]
  for j in [:slots] do
    let i := start+j
    let on := !isHelp && i == sel
    let inner := match items[i]? with
      | none => cell (if j == 0 then blank else "") (w-2)
      | some s => styled (if on then selectedInk u true else "") (cell ((if on then "› " else "  ") ++ s) (w-2))
    lines := lines.push (boxed w inner)
  return (lines.push (boxBottom w)).toList

private def editingValue (g : Grid) (w : Nat) : String :=
  let chars := g.draft.toList
  let left := chars.take g.cursor
  let pos := left.foldl (fun n c => n + if c == '\t' then 4-n%4 else displayWidth c) 0
  cell (String.ofList (left ++ '▏' :: chars.drop g.cursor)) w (pos+1-w)

private def gridTitle (g : Grid) : String :=
  let row := if g.y == 0 then "header" else "row " ++ toString g.y ++ "/" ++ toString (g.lines.size-1)
  "Table · " ++ row ++ " · column " ++ toString (g.x+1) ++ "/" ++ toString (g.lines[g.y]?.getD {}).fields.size

private def gridBox (u : UI) (w slots : Nat) : List String := Id.run do
  let g := u.grid
  let inner := w-2
  let nx := max 1 (min g.width ((inner+1)/12))
  let firstX := boundStart g.x g.width nx
  let colsSpace := inner-(nx-1)
  let editing := u.mode == .editCell
  let bar := slots >= 3
  let rows := slots - (if bar then 1 else 0)
  let startY := boundStart (g.y-1) (g.lines.size-1) (rows-1) + 1
  let mut out := #[boxTitle u (gridTitle g) w true]
  for j in [:rows] do
    let y := if rows == 1 then g.y else if j == 0 then 0 else startY+j-1
    let mut line := ""
    if let some r := g.lines[y]? then
      for k in [:nx] do
        let x := firstX+k
        let width := colsSpace/nx + (if k < colsSpace%nx then 1 else 0)
        let chosen := y == g.y && x == g.x
        let value := if chosen && editing then editingValue g width else cell (r.value x) width
        let ink := if chosen then selectedInk u true else if y == 0 then "1" else ""
        line := line ++ (if k == 0 then "" else "│") ++ styled ink value
    else line := rep inner ' '
    out := out.push (boxed w line)
  if bar then
    let label := if editing then " Edit: " else " Cell: "
    let leadW := min label.length inner
    let avail := inner-leadW
    let value := if editing then editingValue g avail else cell g.field avail
    out := out.push (boxed w (styled (accent u) (cell label leadW) ++ value))
  return (out.push (boxBottom w)).toList

private def paneTitle (p : Pane) : String := match p with
  | .files => "Files" | .tree => "Outline" | .body => "Content"

private def foot (u : UI) : String :=
  match u.mode with
  | .query =>
    "/" ++ (match u.pane with | .tree => "Headings" | .body => "Content" | .files => "Files") ++
      ": " ++ u.queryText ++ "▏" ++ (if u.note.isEmpty then "" else "   " ++ u.note)
  | .help | .tableHelp => " j/k scroll  ·  Esc close"
  | .table => if !u.note.isEmpty then " " ++ u.note else
      " hjkl/arrows move  Enter edit  r replace  w save  ? help  Esc back"
  | .editCell => " Enter commit  Esc cancel  ←/→ cursor  ^U clear  Tab commit + next"
  | .themes | .links => " j/k select  ·  Enter choose  ·  Esc cancel"
  | .browse =>
    if !u.note.isEmpty then " " ++ u.note else
    match u.pane with
    | .files => " j/k move  Enter open  / filter  ? help  q quit"
    | .tree => " j/k move  Space fold  Enter jump  Tab pane  / search  ? help  q quit"
    | .body => " j/k scroll  Tab outline  / search  e table  o links  x task  ? help  q quit"

private def header (cfg : Config) (u : UI) : String :=
  let name := if u.pane == .files then (if cfg.dir.isEmpty then "." else cfg.dir)
    else u.doc.file.getD "stdin"
  let loc := if u.pane == .files then toString (fileList cfg u).length ++ " files"
    else "line " ++ toString (u.row+1) ++ "/" ++ toString u.doc.rows.size
  " treemd  │  " ++ name ++ (if u.pane != .files && u.doc.edited then "*" else "") ++
    "  │  " ++ paneTitle u.pane ++ "  ·  " ++ loc

private def cleanupTiles (u : UI) : String := String.join (u.overlays.map (·.2.cleanup))

def render (cfg : Config) (u : UI) : String :=
  let w := u.size.cols
  let h := u.size.rows
  let slots := h-4
  let top := styled (selectedInk u true) (cell (header cfg u) w)
  let msg := styled "7" (cell (foot u) w)
  let status := if u.note.startsWith "Link: " then clickTarget ((u.note.drop 6).toString) msg else msg
  let middle : List String := match u.mode with
    | .table | .editCell => gridBox u w slots
    | .tableHelp => entriesBox u "Table keys" "" tableKeys.toArray u.choice w slots true
    | .help => entriesBox u "Key bindings" "" (helpLines u.pane).toArray u.choice w slots true
    | .themes => entriesBox u "Themes" "" themeNames.toArray u.choice w slots
    | .links => entriesBox u "Links" "No links" (u.doc.links.map fun (p : Nat × Link) => p.2.label ++ " → " ++ p.2.target) u.choice w slots
    | _ => if u.pane == .files then
        let title := if u.fileFilter.isEmpty then "Select a Markdown file" else "Files: " ++ u.fileFilter
        entriesBox u title "  No matching files" (fileList cfg u).toArray u.fileSel w slots
      else documentBox u w slots
  let lines := if h == 1 then [status] else [top] ++ middle.take (h-2) ++ [status]
  cleanupTiles u ++ csi ++ "H" ++ String.intercalate "\r\n" lines

private def hFd : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def ttyProblem := "Cannot open /dev/tty: No such device or address (os error 6). Interactive mode requires a terminal."

def noTerminal : String :=
  "Failed to enable raw mode: " ++ ttyProblem ++
  "\nNote: When piping input, ensure you have a controlling terminal.\nError: \n   0: \x1b[91m" ++
  ttyProblem ++ "\x1b[0m\n\nLocation:\n   \x1b[35msrc/main.rs\x1b[0m:\x1b[35m275\x1b[0m\n\nBacktrace omitted. Run with RUST_BACKTRACE=1 environment variable to display it.\nRun with RUST_BACKTRACE=full to include source snippets.\n"

structure Device where
  input : Fd
  output : Fd
  original : Termios
  owned : Option Fd

private def rawDevice (rd wr : Fd) (owned : Option Fd) (original : Termios) : FreeSys CoreCaps (Option Device) := do
  match ← FreeSys.call (PolyOp.setAttr (.ttyAttr rd .now (cfmakeraw original))).toSys hTty with
  | .ok _ => return some ⟨rd,wr,original,owned⟩
  | _ =>
    if let some fd := owned then
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
    return none

private def openTerminal : FreeSys CoreCaps (Option Device) := do
  let inAttr ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
  let outTty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  if let .ok attrs := inAttr then
    if let .ok true := outTty then return ← rawDevice 0 1 none attrs
  let res ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/tty")
      {access := .readWrite, cloexec := true} 0)).toSys hFs
  match res with
  | .ok fd =>
    match ← FreeSys.call (PolyOp.getAttr (.ttyAttr fd)).toSys hTty with
    | .ok attrs => return ← rawDevice fd fd (some fd) attrs
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
      return none
  | _ =>
    if let .ok attrs := inAttr then
      if let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty then
        return ← rawDevice 0 2 none attrs
    return none

private def terminalSize (t : Device) (fallback : Winsize) : FreeSys CoreCaps Winsize := do
  match ← FreeSys.call (PolyOp.getAttr (.ttyWinsize t.output)).toSys hTty with
  | .ok sz =>
    return ⟨if sz.rows == 0 then fallback.rows else min 200 sz.rows,
            if sz.cols == 0 then fallback.cols else min 512 sz.cols⟩
  | _ => return fallback

private def writer (fd : Fd) (text : String) : BufWriter := {fd, remaining := bytes text}

-- A split write carries its unwritten suffix into the next machine round.
-- Nonblocking output waits for POLLOUT rather than spinning.
private def flushRound (w : BufWriter) : FreeSys CoreCaps (BufWriter ⊕ Bool) := do
  if w.remaining.isEmpty then return .inr true
  let r ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hFd
  match r with
  | .err .EAGAIN | .wouldBlock _ =>
    match ← FreeSys.call (PolyOp.await (.poll [⟨w.fd,4⟩] none false)).toSys hFd with
    | .ok masks => if (masks.head?.getD 0) &&& 4 != 0 then return .inl w else return .inr false
    | .err .EINTR => return .inl w
    | _ => return .inr false
  | _ =>
    match w.receive r with
    | .ready next => if next.remaining.isEmpty then return .inr true else return .inl next
    | .stopped _ => return .inr false

structure Session where
  dev : Device
  ui : UI
  decoder : Decoder := .plain
  queued : List Key := []

inductive FileJob where
  | load (fragment : String)
  | compareBeforeSave (mode : FileMode)

inductive Stage where
  | draw (entering : Bool)
  | flush (w : BufWriter) (ending : Option UInt32)
  | openPicture (path : String) (entering : Bool)
  | loadPicture (path : String) (entering : Bool) (fd : Fd) (left : Nat) (buf : ByteArray)
  | waitKey
  | keys
  | inspectFile (path : String) (fragment : Option String)
  | reading (path : String) (job : FileJob) (progress : Option (Fd × ReadProgress))
  | saving (path text : String) (mode : FileMode) (state : FsLib.AtomicState)

inductive Driver where
  | start
  | noDevice (w : BufWriter)
  | run (s : Session) (stage : Stage)
  | restore (dev : Device) (code : UInt32)

private def enterScreen := "\x1b[?1049h\x1b[?25l\x1b[2J"
private def leaveScreen := "\x1b[0m\x1b[?25h\x1b[?1049l"

private def stop (s : Session) (code : UInt32) : Driver :=
  .run s (.flush (writer s.dev.output (cleanupTiles s.ui ++ leaveScreen)) (some code))

private def paint (cfg : Config) (s : Session) (sz : Winsize) (entering : Bool) : Driver :=
  let s := {s with ui := {s.ui with size := sz}}
  let screen := (if entering then enterScreen else "") ++ render cfg s.ui
  .run s (.flush (writer s.dev.output screen) none)

private def applyKeys (cfg : Config) (u : UI) : List Key → UI × List Key
  | [] => (u,[])
  | k :: ks =>
    let v := handle cfg u k
    match v.intent with
    | .idle => applyKeys cfg v ks
    | _ => (v,ks)

private def action (cfg : Config) (s : Session) : Driver :=
  let (u,ks) := applyKeys cfg s.ui s.queued
  let next := {s with ui := {u with intent := .idle}, queued := ks}
  match u.intent with
  | .quit => stop next 0
  | .idle => .run next (.draw false)
  | .loadDoc path frag => .run next (.inspectFile path (some frag))
  | .saveDoc path => .run next (.inspectFile path none)

private def readKeys (s : Session) : FreeSys CoreCaps Driver := do
  match ← FreeSys.call (PolyOp.observe (.stream s.dev.input 512 none)).toSys hFd with
  | .ok data =>
    if data.isEmpty then return stop s 0
    let (dec, ks) := decode s.decoder data.data.toList
    let next := {s with decoder := dec, queued := ks}
    return .run next (if ks.isEmpty then .waitKey else .keys)
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .run s .waitKey
  | _ => return stop s 1

private def onIdle (cfg : Config) (s : Session) (timeout : Bool) : FreeSys CoreCaps Driver := do
  if timeout then
    match s.decoder with
    | .esc => return .run {s with decoder := .plain, queued := [.escape]} .keys
    | .ss3 | .csi _ => return .run {s with decoder := .plain} .waitKey
    | _ => pure ()
  let sz ← terminalSize s.dev s.ui.size
  if sz == s.ui.size then return .run s .waitKey
  return paint cfg s sz false

private def waitForInput (cfg : Config) (s : Session) : FreeSys CoreCaps Driver := do
  if !s.queued.isEmpty then return .run s .keys
  let delay := match s.decoder with | .esc | .ss3 | .csi _ => 60 | _ => 450
  let r ← FreeSys.call (PolyOp.await (.poll [⟨s.dev.input,1⟩] (some delay) false)).toSys hFd
  match r with
  | .ok masks =>
    let m := masks.head?.getD 0
    if m &&& 1 != 0 then readKeys s
    else if m &&& 16 != 0 then return stop s 0
    else if m &&& 40 != 0 then return stop s 1
    else onIdle cfg s true
  | .err .EINTR | .wouldBlock _ => onIdle cfg s false
  | _ => return stop s 1

private def inform (s : Session) (msg : String) : Driver :=
  .run {s with ui := {s.ui with note := msg, mode := .browse}} (.draw false)

private def inspectFile (s : Session) (path : String) (fragment : Option String) : FreeSys CoreCaps Driver := do
  let stat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) fragment.isSome))).toSys hFs
  match stat with
  | .err .EINTR => return .run s (.inspectFile path fragment)
  | .ok info =>
    if info.kind != .regular then return inform s ("Not a regular file: " ++ path)
    if let some frag := fragment then return .run s (.reading path (.load frag) none)
    if info.nlink > 1 then return inform s "File has other hard links; not saved"
    let perm ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 2 true)).toSys hFs
    if let .ok _ := perm then return .run s (.reading path (.compareBeforeSave (info.mode % 512)) none)
    return inform s ("Not writable: " ++ path)
  | _ => return inform s ("Cannot open " ++ path)

private def receivedFile (cfg : Config) (s : Session) (path : String) (job : FileJob) (bs : Bytes) : Driver :=
  match job with
  | .load frag =>
    match String.fromUTF8? bs.toByteArray, cfg.scan with
    | some src, some scan =>
      let v := withDoc s.ui cfg.opts (document src (scan src) (some path))
      .run {s with ui := if frag.isEmpty then v else jumpFragment v frag} (.draw false)
    | _, _ => inform s ("Cannot read Markdown as UTF-8: " ++ path)
  | .compareBeforeSave mode =>
    if bs != bytes s.ui.doc.original then inform s "File has changed on disk; not saved"
    else
      let data := s.ui.doc.serialize
      .run s (.saving path data mode (FsLib.writeFileAtomic hFd hFs (bytes path) (bytes data) mode).init)

private def rememberPic (s : Session) (path : String) (entering : Bool) (pic : Option ScreenInk.Thumb) : Driver :=
  .run {s with ui := {s.ui with pictures := (path, pic) :: s.ui.pictures.take 63}} (.draw entering)

private def openPicture (s : Session) (path : String) (entering : Bool) : FreeSys CoreCaps Driver := do
  let fail := rememberPic s path entering none
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) false))).toSys hFs with
  | .ok st =>
    if st.kind != .regular || st.size == 0 || st.size > 16777216 then return fail
    match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {access := .readOnly, nofollow := true, nonblock := true, cloexec := true} 0)).toSys hFs with
    | .ok fd => return .run s (.loadPicture path entering fd st.size ByteArray.empty)
    | .err .EINTR => return .run s (.openPicture path entering)
    | _ => return fail
  | .err .EINTR => return .run s (.openPicture path entering)
  | _ => return fail

private def loadPicture (cfg : Config) (s : Session) (path : String) (entering : Bool)
    (fd : Fd) (left : Nat) (buf : ByteArray) : FreeSys CoreCaps Driver := do
  if left > 0 then
    match ← FreeSys.call (PolyOp.observe (.stream fd (min 65536 left) none)).toSys hFd with
    | .ok bs =>
      if !bs.isEmpty then return .run s (.loadPicture path entering fd (left-bs.size) ((bs : ByteArray).copySlice 0 buf buf.size bs.size false))
    | .err .EINTR => return .run s (.loadPicture path entering fd left buf)
    | _ => pure ()
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
  let maxW := min 40 (max 1 (s.ui.size.cols/2-2))
  let pic := cfg.decodeThumb.bind fun decode => decode buf maxW 8
  let tile := if cfg.opts.graphics.isEmpty then none else Graphics.native cfg.opts.graphics path buf pic maxW 8
  let ovs := match tile with
    | some t => (path,t) :: s.ui.overlays.take 3
    | none => s.ui.overlays
  return rememberPic {s with ui := {s.ui with overlays := ovs}} path entering pic

private def sessionRound (cfg : Config) (s : Session) : Stage → FreeSys CoreCaps Driver
  | .draw entering => do
    let sz ← terminalSize s.dev s.ui.size
    let s := {s with ui := {s.ui with size := sz}}
    if let some path := nextPicture cfg s.ui then return .run s (.openPicture path entering)
    return paint cfg s sz entering
  | .openPicture path entering => openPicture s path entering
  | .loadPicture path entering fd left buf => loadPicture cfg s path entering fd left buf
  | .keys => pure (action cfg s)
  | .waitKey => waitForInput cfg s
  | .flush w ending => do
    match ← flushRound w with
    | .inl rem => return .run s (.flush rem ending)
    | .inr ok =>
      if let some code := ending then return .restore s.dev (if ok then code else 1)
      if !ok then return stop s 1
      return .run s .waitKey
  | .inspectFile path frag => inspectFile s path frag
  | .reading path job progress => do
    match ← (FsLib.readFileAll hFd hFs (bytes path)).step progress with
    | .inl p => return .run s (.reading path job p)
    | .inr (.ok bs) => return receivedFile cfg s path job bs
    | .inr _ => return inform s ("Read failed: " ++ path)
  | .saving path data mode progress => do
    match ← (FsLib.writeFileAtomic hFd hFs (bytes path) (bytes data) mode).step progress with
    | .inl p => return .run s (.saving path data mode p)
    | .inr (.ok _) =>
      let v := {s.ui with doc := {s.ui.doc with original := data, edited := false}}
      return inform {s with ui := v} ("Saved " ++ path)
    | .inr _ => return inform s ("Save failed: " ++ path)

private def round (cfg : Config) (makeUI : Unit → UI) : Driver → FreeSys CoreCaps (Driver ⊕ UInt32)
  | .start => do
    match ← openTerminal with
    | none => return .inl (.noDevice (writer 2 noTerminal))
    | some dev => return .inl (.run {dev, ui := makeUI ()} (.draw true))
  | .noDevice w => do
    match ← flushRound w with
    | .inl rem => return .inl (.noDevice rem)
    | .inr _ => return .inr 1
  | .run s stage => do return .inl (← sessionRound cfg s stage)
  | .restore dev code => do
    let restored ← FreeSys.call (PolyOp.setAttr (.ttyAttr dev.input .now dev.original)).toSys hTty
    if let .err .EINTR := restored then return .inl (.restore dev code)
    if let some fd := dev.owned then
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
    if let .ok _ := restored then return .inr code
    return .inr 1

def fromFile (scan : String → List H) (opts : Opts) (src : String) (file : Option String)
    (decodeThumb : Option Thumbnailer := none) :
    PosixMachine CoreCaps Driver UInt32 :=
  let cfg : Config := {opts, paths := file.toList.toArray, scan := some scan, decodeThumb}
  ⟨.start, round cfg (fun _ => withDoc (initial opts) opts (document src (scan src) file))⟩

def viewer (opts : Opts) (src : String) (hs : List H) (file : Option String)
    (decodeThumb : Option Thumbnailer := none) :
    PosixMachine CoreCaps Driver UInt32 :=
  ⟨.start, round {opts,decodeThumb} (fun _ => withDoc (initial opts) opts (document src hs file))⟩

def picker (scan : String → List H) (opts : Opts) (dir : String) (paths : List String)
    (decodeThumb : Option Thumbnailer := none) :
    PosixMachine CoreCaps Driver UInt32 :=
  let cfg : Config := {opts, dir, paths := paths.toArray, scan := some scan, decodeThumb}
  ⟨.start, round cfg (fun _ => {initial opts with pane := .files})⟩


end Tmd.Tui









