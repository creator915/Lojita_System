import Quill.Types
namespace Quill.Markdown
open Quill.Types

private abbrev Lines := List String

private structure Parser where
  o : Opt
  inlineFn : InlineParser
  parse : String → J
  refs : Refs := {}
  collecting : Bool := false

private structure State where
  ids : List String := []
  explicitLinks : List (String × (String × String × J)) := []
  headings : List (String × (String × String × J)) := []
  notes : List (String × Lines) := []
  warnings : List String := []
  exampleNo : Nat := 1
  deriving Inhabited

private def Parser.cm (p : Parser) : Bool :=
  ["commonmark","commonmark_x","gfm"].contains p.o.reader

private def Parser.ext (p : Parser) (k : String) := p.o.ext k
private def Parser.il (p : Parser) (s : String) : List J :=
  if p.collecting then [] else p.inlineFn p.o p.refs s

private def first (ls : Lines) := ls.headD ""
private def blank (s : String) := trim s == ""
private def skip (ls : Lines) := ls.dropWhile blank
private def join (ls : Lines) := String.intercalate "\n" ls
private def head (s : String) := s.toList.headD ' '
private def count (s : String) (c : Char) := (s.toList.takeWhile (· == c)).length
private def indent (s : String) := count s ' '
private def norm (s : String) := (String.intercalate " " (words s)).toLower
private def inside (s : String) := take (s.length - 2) (drop 1 s)
private def unpad (s : String) := if s.startsWith " " then drop 1 s else s
private def short (s : String) : Bool := indent s < 4
private def allOf (s : String) (c : Char) := !s.isEmpty && s.toList.all (· == c)
private def rule (s : String) : Bool :=
  let t := (trim s).replace " " ""
  short s && t.length >= 3 && ['-','_','*'].any (allOf t)
private def setext (s : String) :=
  if !short s then 0 else if allOf (trim s) '=' then 1
  else if allOf (trim s) '-' then 2 else 0

private def atx (p : Parser) (s : String) : Nat :=
  let t := ltrim s
  let n := count t '#'
  if !short s || n > 6 || ((p.cm || p.ext "space_in_atx_header") &&
      !(head (drop n t)).isWhitespace) then 0 else n

private def trailingAttr (p : Parser) (ok : Bool) (s : String) : String × J :=
  let t := rtrim s
  if ok && t.endsWith "}" && t.contains "{" then
    let a := "{" ++ ((t.splitOn "{").getLast?.getD "")
    let b := take (t.length - a.length) t
    if b.endsWith "\\" then (t,noAttr) else (rtrim b,p.parse a)
  else (t,noAttr)

private def heading (p : Parser) (st : State) (n : Nat) (s : String) (hash : Bool) :
    J × State := Id.run do
  let (t, a) := trailingAttr p (p.ext "header_attributes" || p.ext "attributes") (trim s)
  let mut title := t
  if hash && t.endsWith "#" then
    let b := String.ofList ((t.toList.reverse.dropWhile (· == '#')).reverse)
    if !b.endsWith "\\" && (!p.cm || b.endsWith " " || b == "") then title := rtrim b
  let xs := p.inlineFn p.o p.refs title
  let txt := stringify (.arr xs)
  let mut id' := a.ident
  if id' == "" && (p.ext "auto_identifiers" || p.ext "gfm_auto_identifiers") then
    let base := slug p.o txt
    id' := base
    if st.ids.contains id' then
      for i in [:st.ids.length+1] do
        id' := base ++ "-" ++ toString (i+1)
        if !st.ids.contains id' then break
  let mut st' := st
  if id' != "" then
    if st.ids.contains id' then
      st' := {st' with warnings := ("[WARNING] Duplicate identifier '" ++ id' ++ "'\n") :: st'.warnings}
    st' := {st' with ids := id' :: st.ids}
    if p.ext "implicit_header_references" then
      let link := ("#" ++ id', "", noAttr)
      st' := {st' with headings := (norm title,link) :: (norm txt,link) :: st.headings}
  return (node "Header" [.num n, a.withId id', .arr xs], st')

private def codeOpen (p : Parser) (s : String) : Bool :=
  let t := ltrim s
  short s && ((t.startsWith "~~~" && (p.cm || p.ext "fenced_code_blocks")) ||
    (t.startsWith "```" && (p.cm || p.ext "backtick_code_blocks") &&
      !(drop (count t '`') t).contains '`'))

private def code (p : Parser) (s : String) (ls : Lines) : J × Lines := Id.run do
  let t := ltrim s
  let c := head t
  let n := count t c
  let info := trim (drop n t)
  let endLine := fun l => short l && count (trim l) c >= n && allOf (trim l) c
  let body := ls.takeWhile (!endLine ·)
  let rest := (ls.drop body.length).drop 1
  let content := join (body.map fun l => drop (min (indent l) (indent s)) l)
  if info.startsWith "{=" && info.endsWith "}" && p.ext "raw_attribute" then
    return (node "RawBlock" [.str (drop 1 (inside info)),.str content],rest)
  let a := if info.startsWith "{" && (p.ext "fenced_code_attributes" || p.ext "attributes")
    then p.parse info else if info == "" then noAttr else attr "" [first (words info)]
  return (node "CodeBlock" [a,.str content],rest)

private def divOpen (p : Parser) (s : String) : Option J := do
  let t := trim s
  guard (short s && p.ext "fenced_divs" && t.startsWith ":::")
  let rest := trim (drop (count t ':') t)
  let name := rtrim (String.ofList ((rest.toList.reverse.dropWhile (· == ':')).reverse))
  guard (name != "")
  if name.startsWith "{" && name.endsWith "}" then some (p.parse name)
  else if (words name).length == 1 then some (attr "" [name]) else none

private def divBody (p : Parser) (ls : Lines) : Lines × Lines := Id.run do
  let mut balance := 0
  let mut fence := ""
  let mut rev := []
  for s in ls do
    let t := trim s
    if fence != "" then
      if t.startsWith fence && allOf t (head fence) then fence := ""
    else if codeOpen p s then fence := rep (count t (head t)) (head t)
    else if (divOpen p s).isSome then balance := balance + 1
    else if short s && t.startsWith ":::" && allOf t ':' then
      if balance == 0 then break
      balance := balance - 1
    rev := s :: rev
  return (rev.reverse, ls.drop (rev.length+1))

private def labelDef (s : String) : Option (String × String) := do
  let t := ltrim s
  guard (short s && t.startsWith "[" && t.contains "]:")
  let (l,r) := splitOnce "]:" (drop 1 t)
  guard (!blank l && !l.contains ']')
  return (l,ltrim r)

private def titleLike (s : String) : Bool :=
  s.length >= 2 && ((s.startsWith "\"" && s.endsWith "\"") ||
    (s.startsWith "'" && s.endsWith "'") || (s.startsWith "(" && s.endsWith ")"))

private def refDef (p : Parser) (s : String) (ls : Lines) (st : State) :
    Option (State × Lines) := do
  let (label,val) ← labelDef s
  guard (!(label.startsWith "^" && p.ext "footnotes"))
  let mut rest := ls
  let mut v := val
  if v == "" then
    v := trim (first rest)
    rest := rest.drop 1
  guard (v != "")
  let (url,more) := if v.startsWith "<" && v.contains ">" then splitOnce ">" (drop 1 v)
    else splitOnce " " v
  let mut tail := trim more
  if tail == "" && titleLike (trim (first rest)) then
    tail := trim (first rest)
    rest := rest.drop 1
  let attrs := p.ext "link_attributes" || p.ext "attributes"
  if attrs && (trim (first rest)).startsWith "{" && (trim (first rest)).endsWith "}" then
    tail := tail ++ " " ++ trim (first rest)
    rest := rest.drop 1
  let (ti,a) := trailingAttr p attrs tail
  guard (ti == "" || titleLike ti)
  let key := norm label
  let link := ((url.replace " " "%20").replace "\\)" ")", inside ti, a)
  let old := st.explicitLinks.lookup key
  if old.isSome && p.cm then return (st,rest)
  let mut ws := st.warnings
  if let some prev := old then
    if prev.1 != link.1 || prev.2.1 != link.2.1 then
      ws := ("[WARNING] Duplicate link reference '" ++ label ++ "'\n") :: ws
  return ({st with explicitLinks := (key,link) :: st.explicitLinks, warnings := ws},rest)

private structure Marker where
  col : Nat
  body : String
  bullet : String := ""
  style : String := "DefaultStyle"
  delim : String := "DefaultDelim"
  start : Nat := 1
  deriving Inhabited

private def roman (s : String) : Nat := Id.run do
  let mut last := 0
  let mut n := 0
  for c in s.toLower.toList.reverse do
    let v := match c with
      | 'i' => 1 | 'v' => 5 | 'x' => 10 | 'l' => 50 | 'c' => 100
      | 'd' => 500 | 'm' => 1000 | _ => 0
    if v == 0 then return 0
    n := if v < last then n-v else n+v
    last := v
  return n

private def marker (p : Parser) (s : String) : Option Marker := do
  guard (short s && !blank s && !rule s)
  let t := ltrim s
  let raw := first (words t)
  let gap := indent (drop raw.length t)
  let space := if gap == 0 || gap > 4 then 1 else gap
  let col := indent s + raw.length + space
  let m : Marker := { col, body := drop col s }
  if ["*","+","-"].contains raw then return {m with bullet := raw}
  let fancy := p.ext "fancy_lists"
  let parens := raw.startsWith "("
  let dot := raw.endsWith "."
  guard ((dot && !parens) || (raw.endsWith ")" && (fancy || (p.cm && !parens))))
  let delim := if dot then "Period" else if parens then "TwoParens" else "OneParen"
  let x := if parens then inside raw else take (raw.length-1) raw
  guard (x != "")
  if x.toList.all Char.isDigit && (!p.cm || x.length <= 9) then
    return {m with delim, style := "Decimal", start := x.toNat?.getD 1}
  if x == "#" && fancy then return {m with delim}
  if x.startsWith "@" && p.ext "example_lists" then return {m with delim, style := "Example"}
  guard (fancy && x.toList.all Char.isAlpha)
  let upper := x == x.toUpper
  guard (!upper || !dot || gap >= 2)
  let caps := if upper then "Upper" else "Lower"
  if x.length == 1 && x.toLower != "i" then
    return {m with delim, style := caps ++ "Alpha", start := (head x.toLower).toNat - 96}
  let n := roman x
  guard (n > 0)
  return {m with delim, style := caps ++ "Roman", start := n}

private def defMark (p : Parser) (s : String) : Option Marker := do
  guard (short s && (p.ext "definition_lists" || p.ext "compact_definition_lists"))
  let t := ltrim s
  guard ((t.startsWith ": " || t.startsWith "~ ") && !blank (drop 1 t))
  let col := min 4 (indent s + 1 + indent (drop 1 t))
  return {col, body := drop col s}

private def quoteLine (s : String) := short s && (ltrim s).startsWith ">"
private def interrupts (p : Parser) (s : String) (nested : Bool) : Bool :=
  if !short s then false
  else if (p.cm || !p.ext "blank_before_header") && atx p s != 0 then true
  else if (p.cm || !p.ext "blank_before_blockquote") && quoteLine s then true
  else if (p.cm && (codeOpen p s || rule s)) || (divOpen p s).isSome then true
  else if nested || p.cm || p.ext "lists_without_preceding_blankline" then
    match marker p s with
    | some m => !p.cm || (m.start == 1 && !blank m.body)
    | none => false
  else false

private def quoteBody (p : Parser) (ls : Lines) : Lines × Lines := Id.run do
  let mut rev := []
  for s in ls do
    if quoteLine s then rev := unpad (drop 1 (ltrim s)) :: rev
    else if blank s || blank (first rev) || interrupts p s false then break
    else rev := s :: rev
  return (rev.reverse,ls.drop rev.length)

-- Leave trailing blank lines to the enclosing container. Internal blanks
-- survive here so nested blocks can make their own tightness decisions.
private def itemBody (p : Parser) (m : Marker) (ls : Lines) (kind : String) :
    Lines × Lines := Id.run do
  let mut rev := [m.body]
  let mut gap := 0
  for s in ls do
    if blank s then
      gap := gap+1
      continue
    let pad := indent s
    if pad >= m.col then
      rev := drop m.col s :: (List.replicate gap "" ++ rev)
      gap := 0
    else
      if gap > 0 || (marker p s).isSome || interrupts p s true || rule s ||
         (kind == "def" && (defMark p s).isSome) ||
         (kind == "note" && (labelDef s).isSome) then break
      rev := s :: rev
  return (rev.reverse, ls.drop (rev.length - 1))

private def compatible (p : Parser) (a b : Marker) :=
  if a.bullet != "" then b.bullet != "" && (!p.cm || a.bullet == b.bullet)
  else b.bullet == "" && a.delim == b.delim &&
    (a.style == b.style || b.style == "DefaultStyle" ||
     (a.style == "DefaultStyle" && b.style == "Decimal") ||
     (a.style.endsWith "Roman" && b.style.endsWith "Alpha"))

private def task (p : Parser) (m : Marker) : Marker :=
  let t := m.body
  if p.ext "task_lists" && ["[ ]","[x]","[X]"].contains (take 3 t) &&
      (head (drop 3 t)).isWhitespace then
    let box := if t.startsWith "[ ]" then "☐" else "☒"
    {m with body := box ++ drop 3 t}
  else m

private def items (p : Parser) (m : Marker) (ls : Lines) (definition : Bool) :
    List Lines × Bool × Lines := Id.run do
  let mut rev := []
  let mut rest := ls
  let mut loose := false
  for _ in ls do
    let xs := skip rest
    let some a := if definition then defMark p (first xs) else marker p (first xs) | break
    if !definition && !compatible p m a then break
    if blank (first rest) then loose := true
    let (body,tail) := itemBody p (if definition then a else task p a) (xs.drop 1)
      (if definition then "def" else "list")
    rev := body :: rev
    rest := tail
  return (rev.reverse,loose,rest)

private def compact (bs : List J) : J :=
  .arr (bs.map fun b => if b.t == "Para" then tag "Plain" b.c else b)

private def paragraph (p : Parser) (s : String) : J := Id.run do
  let xs := p.il (trim s)
  if p.ext "implicit_figures" then
    if let [img] := xs then
      if img.t == "Image" && !(img.arg 1).list.isEmpty then
        let a := img.arg 0
        let caption := J.arr [.null,.arr [tag "Plain" (img.arg 1)]]
        let body := node "Image" [a.withId "", img.arg 1, img.arg 2]
        return node "Figure" [attr a.ident,caption,.arr [node "Plain" [body]]]
  return node "Para" xs

private def pipes (s : String) : Lines := Id.run do
  let s := trim s
  let mut cells := []
  let mut acc := ""
  let mut esc := false
  let mut quoted := false
  for c in (if s.startsWith "|" then drop 1 s else s).toList do
    if !esc && c == '|' && !quoted then
      cells := trim acc :: cells
      acc := ""
    else
      if !esc && c == '`' then quoted := !quoted
      acc := acc.push c
    esc := c == '\\' && !esc
  if acc != "" || cells.isEmpty then cells := trim acc :: cells
  return cells.reverse

private def alignment (s : String) : String :=
  if s.startsWith ":" then if s.endsWith ":" then "AlignCenter" else "AlignLeft"
  else if s.endsWith ":" then "AlignRight" else "AlignDefault"

private def pipeRule (s : String) : Option Lines := do
  guard (short s && s.contains '-')
  let cols := pipes (s.replace "+" "|")
  guard (cols.all fun c => allOf (c.replace ":" "") '-' && !(drop 1 (take (c.length-1) c)).contains ':')
  return cols

private structure Table where
  aligns : Lines
  headers : Lines
  rows : List Lines
  rest : Lines

private def pipeTable (p : Parser) (ls : Lines) : Option Table := do
  guard (p.ext "pipe_tables")
  let l := first ls
  let l2 := first (ls.drop 1)
  guard (l.contains '|' || l2.contains '|')
  let noHead := !p.cm && l.contains '|' && (pipeRule l).isSome
  let cols ← pipeRule (if noHead then l else l2)
  let hs := if noHead then [] else pipes l
  guard (!p.cm || hs.length == cols.length)
  let xs := ls.drop (if noHead then 1 else 2)
  let body := xs.takeWhile fun t => t.contains '|' && !blank t
  guard (!noHead || !body.isEmpty)
  return ⟨cols.map alignment, hs, body.map pipes, xs.drop body.length⟩

-- Column starts and underline lengths for fixed-column simple tables.
private def spans (s : String) : List (Nat × Nat) := Id.run do
  let mut pos := 0
  let mut rev := []
  let mut len := 0
  for c in (s ++ " ").toList do
    if c == '-' then len := len+1
    else if len > 0 then
      rev := (pos-len,len) :: rev
      len := 0
    pos := pos+1
  return rev.reverse

private def simpleRule (s : String) :=
  s.toList.all (fun c => c == '-' || c == ' ') && (words s).length >= 2

private def simpleTable (p : Parser) (ls : Lines) : Option Table := do
  guard (p.ext "simple_tables")
  let noHead := simpleRule (first ls)
  let sep := if noHead then first ls else first (ls.drop 1)
  guard (simpleRule sep)
  let cs := spans sep
  let cells := fun (s : String) => cs.zipIdx.map fun ((n,_),i) =>
    let last := (cs[i+1]?.map Prod.fst).getD s.length
    trim (take (last-n) (drop n s))
  let xs := ls.drop (if noHead then 1 else 2)
  let rows := xs.takeWhile fun s => !blank s && !simpleRule s && !(rule s)
  guard (!rows.isEmpty)
  let tail := xs.drop rows.length
  let footer := simpleRule (first tail) || rule (first tail)
  guard (!noHead || footer)
  let sample := if noHead then first rows else first ls
  let aligns := cs.map fun (n,w) =>
    let t := take w (drop n sample)
    let left := t.startsWith " "
    let right := t.endsWith " " || t.length < w
    if blank t then "AlignDefault" else if left then
      if right then "AlignCenter" else "AlignRight"
    else if right then "AlignLeft" else "AlignDefault"
  return ⟨aligns, if noHead then [] else cells (first ls), rows.map cells,
          if footer then tail.drop 1 else tail⟩

private def tableCaption (p : Parser) (s : String) : Option String := do
  guard (p.ext "table_captions" && short s)
  let t := trim s
  guard (t.startsWith "Table:" || t.startsWith ": ")
  return trim (splitOnce ":" t).2

private def tableBlock (p : Parser) (ls : Lines) : Option (J × Lines) := do
  let before := tableCaption p (first ls)
  let xs := if before.isSome then skip (ls.drop 1) else ls
  let t ← pipeTable p xs <|> simpleTable p xs
  let mut rest := t.rest
  let mut cap := before.getD ""
  if before.isNone then
    if let some c := tableCaption p (first (skip rest)) then
      cap := c
      rest := (skip rest).drop 1
  let (txt,a) := trailingAttr p (p.ext "table_attributes") cap
  let caption := J.arr [.null,.arr (if txt == "" then [] else [node "Plain" (p.il txt)])]
  let cols := J.arr (t.aligns.map fun k => .arr [tag k,tag "ColWidthDefault"])
  let row := fun (cs : Lines) => J.arr [noAttr,.arr (t.aligns.zipIdx.map fun (_,i) =>
    let x := cs[i]?.getD ""
    let bs := if x == "" then [] else [node "Plain" (p.il x)]
    .arr [noAttr,tag "AlignDefault",.num 1,.num 1,.arr bs])]
  let hdr := J.arr [noAttr,.arr (if t.headers == [] then [] else [row t.headers])]
  let body := J.arr [noAttr,.num 0,.arr [],.arr (t.rows.map row)]
  return (node "Table" [a,caption,cols,hdr,.arr [body],.arr [noAttr,.arr []]], rest)

private def htmlTag (s : String) : String :=
  let t := (trim s).toLower
  if !t.startsWith "<" || !short s then "" else
  if t.startsWith "<!--" then "!--" else
  let u := drop (if t.startsWith "</" then 2 else 1) t
  let k := String.ofList (u.toList.takeWhile Char.isAlphanum)
  if [' ', '/', '>'].contains (head (drop k.length u)) &&
     (words "address article aside base blockquote body caption center col colgroup dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu nav noframes ol optgroup option p param pre script section source style summary table tbody td textarea tfoot th thead title tr track ul").contains k
  then k else ""

private def htmlAttr (s : String) : J := Id.run do
  let mut quote := ' '
  let mut buf := ""
  let mut parts := []
  for c in (drop 4 (trim s)).toList do
    if quote != ' ' then
      if quote == c then quote := ' ' else buf := buf.push c
    else if c == '"' || c == '\'' then quote := c
    else if c == '>' || c.isWhitespace then
      if buf != "" then parts := buf :: parts
      buf := ""
      if c == '>' then break
    else buf := buf.push c
  let kv := parts.reverse.map (splitOnce "=")
  attr ((kv.lookup "id").getD "") (words ((kv.lookup "class").getD ""))
    (kv.filter fun x => !["id","class","markdown"].contains x.1)

private def through (ls : Lines) (stop : String → Bool) : Lines × Lines :=
  let n := (ls.takeWhile (!stop ·)).length + 1
  (ls.take n,ls.drop n)

private def htmlDiv (s : String) (ls : Lines) : Option (Lines × Lines) := do
  let t := (trim s).toLower
  guard (t.startsWith "<div" && t.contains '>')
  let a := (splitOnce ">" (trim s)).2
  if a.endsWith "</div>" then return ([take (a.length-6) a],ls)
  let mut balance := 0
  let mut rev := []
  for x in ls do
    let u := (trim x).toLower
    if htmlTag x == "div" && u.startsWith "<div" then balance := balance + 1
    if u.endsWith "</div>" then
      if balance == 0 then
        let b := take ((rtrim x).length-6) x
        return (a :: (b :: rev).reverse,ls.drop (rev.length+1))
      balance := balance-1
    rev := x :: rev
  none

private def rawHtml (p : Parser) (k : String) (ls : Lines) : Lines × Lines :=
  let t := trim (first ls)
  if k == "!--" then through ls (·.contains "-->")
  else if ["script","pre","style","textarea"].contains k then
    through ls fun s => s.toLower.contains ("</" ++ k ++ ">")
  else if p.cm then (ls.takeWhile (!blank ·),ls.dropWhile (!blank ·))
  else if t.endsWith ">" && (t.startsWith "</" || p.ext "markdown_in_html_blocks" ||
           ["hr","base","link","col","source","param"].contains k) then ([t],ls.drop 1)
  else
    let (body,rest) := through ls (fun s => s.toLower.contains ("</" ++ k ++ ">"))
    if (first body.reverse).toLower.contains ("</" ++ k ++ ">") then (body,rest)
    else ([t],ls.drop 1)

private def rawTex (p : Parser) (ls : Lines) : Option (J × Lines) := do
  let s := trim (first ls)
  guard (p.ext "raw_tex" && s.startsWith "\\")
  if s.startsWith "\\begin{" && s.contains "}" then
    let name := (splitOnce "}" (drop 7 s)).1
    let (bs,rest) := through ls (·.contains ("\\end{" ++ name ++ "}"))
    guard ((first bs.reverse).contains ("\\end{" ++ name ++ "}"))
    return (node "RawBlock" [.str "latex",.str (join bs)],rest)
  if s.startsWith "\\start" then
    let name := first (words (drop 6 s))
    let (bs,rest) := through ls (·.contains ("\\stop" ++ name))
    return (node "RawBlock" [.str "context",.str (join bs)],rest)
  none

private def lineBlock (p : Parser) (ls : Lines) : Option (J × Lines) := do
  guard (p.ext "line_blocks")
  let mut rev : Lines := []
  let mut n := 0
  for x in ls do
    if x.startsWith "| " || trim x == "|" then
      let s := drop 2 x
      rev := (rep (indent s) '\u00a0' ++ trim s) :: rev
    else if x.startsWith " " && !blank x && !rev.isEmpty then
      rev := (first rev ++ " " ++ trim x) :: rev.drop 1
    else break
    n := n + 1
  guard (n > 0)
  return (node "LineBlock" (rev.reverse.map fun l => .arr (p.il l)), ls.drop n)

private def paraLines (p : Parser) (nested : Bool) (s : String) (ls : Lines) :
    String × Nat × Lines := Id.run do
  let mut rev := [ltrim s]
  for x in ls do
    if blank x then break
    let n := setext x
    if n > 0 && (p.cm || rev.length == 1) then
      return (join rev.reverse,n,ls.drop rev.length)
    if interrupts p x nested || (p.cm && htmlTag x != "") then break
    rev := ltrim x :: rev
  return (join rev.reverse,0,ls.drop (rev.length-1))

private abbrev Recur := Bool → Lines → State → List J × State
private abbrev Step := List J × Lines × State

private def listBlock (p : Parser) (sub : Recur) (m : Marker) (ls : Lines) (st : State)
    (term : Option String) : Step := Id.run do
  let (bodies,loose,tail) := items p m ls term.isSome
  let mut wide := loose
  let mut state := st
  let mut rev := []
  for body in bodies do
    let (bs,u) := sub true body state
    state := u
    if (bs.filter (·.t == "Para")).length > 1 ||
       (body.any blank && bs.length > 1 && (body.drop 1).any blank) then wide := true
    rev := bs :: rev
  let elems := rev.reverse.map fun bs => if wide then J.arr bs else compact bs
  if let some name := term then
    return ([node "DefinitionList" [.arr [.arr (p.il (trim name)),.arr elems]]],tail,state)
  if m.bullet != "" then return ([node "BulletList" elems],tail,state)
  let start := if m.style == "Example" then st.exampleNo
    else if p.ext "startnum" || p.cm then m.start else 1
  if m.style == "Example" then state := {state with exampleNo := start + elems.length}
  let spec := J.arr [.num start,tag m.style,tag m.delim]
  return ([node "OrderedList" [spec,.arr elems]],tail,state)

private def step (p : Parser) (sub : Recur) (nested : Bool) (s : String) (ls : Lines)
    (st : State) : Step := Id.run do
  let full := s :: ls
  if !short s then
    let body := full.takeWhile fun t => !short t || blank t
    let xs := (skip body.reverse).reverse
    let langs := words (p.o.get "indented-code-classes")
    return ([node "CodeBlock" [attr "" langs,.str (join (xs.map (drop 4)))]], full.drop xs.length,st)
  if codeOpen p s then
    let (b,tail) := code p s ls
    return ([b],tail,st)
  if let some a := divOpen p s then
    let (xs,tail) := divBody p ls
    let (bs,u) := sub false xs st
    return ([node "Div" [a,.arr bs]],tail,u)
  let n := atx p s
  if n != 0 then
    let (b,u) := heading p st n (drop n (ltrim s)) true
    return ([b],ls,u)
  if let some (label,body) := labelDef s then
    if p.ext "footnotes" && label.startsWith "^" then
      let (xs,tail) := itemBody p {col := 4, body} ls "note"
      let key := drop 1 label
      let mut ws := st.warnings
      if (st.notes.lookup key).isSome then
        ws := ("[WARNING] Duplicate note reference '" ++ key ++ "'\n") :: ws
      return ([],tail,{st with notes := (key,xs) :: st.notes, warnings := ws})
    if let some (u,tail) := refDef p s ls st then return ([],tail,u)
  if quoteLine s then
    let (xs,tail) := quoteBody p full
    let (bs,u) := sub false xs st
    return ([tag "BlockQuote" (.arr bs)],tail,u)
  if let some (b,tail) := tableBlock p full then return ([b],tail,st)
  if rule s then return ([tag "HorizontalRule"],ls,st)
  if let some m := marker p s then return listBlock p sub m full st none
  if let some (b,tail) := lineBlock p full then return ([b],tail,st)
  let k := htmlTag s
  if k != "" then
    if k == "div" && p.ext "native_divs" then
      if let some (xs,tail) := htmlDiv s ls then
        let (bs,u) := sub false xs st
        let bs := if s.contains "</div>" then bs.map (fun b => if b.t == "Para" then tag "Plain" b.c else b) else bs
        return ([node "Div" [htmlAttr s,.arr bs]],tail,u)
    if p.ext "raw_html" || p.cm then
      let (xs,tail) := rawHtml p k full
      if !p.ext "raw_html" || (k == "!--" && p.o.flag "strip-comments") then
        return ([],tail,st)
      return ([node "RawBlock" [.str "html",.str (join xs)]],tail,st)
  if let some (b,tail) := rawTex p full then return ([b],tail,st)
  if p.ext "definition_lists" || p.ext "compact_definition_lists" then
    if let some m := defMark p (first (skip ls)) then
      return listBlock p sub m ls st (some s)
  let (txt,level,tail) := paraLines p nested s ls
  if level > 0 then
    let (b,u) := heading p st level txt false
    return ([b],tail,u)
  return ([paragraph p txt],tail,st)

-- Iteration over siblings is bounded by the original line count. Only
-- entering a container consumes nesting depth, not parsing a sibling.
private def blocks (p : Parser) : Nat → Recur
  | 0 => fun _ ls st => ([paragraph p (join ls)],st)
  | d+1 => fun nested ls st => Id.run do
    let mut state := st
    let mut rest := ls
    let mut rev : List J := []
    for _ in ls do
      let s :: tail := skip rest | break
      let (bs,xs,u) := step p (blocks p d) nested s tail state
      rest := xs
      state := u
      for b in bs do
        if b.t == "DefinitionList" && (rev.headD .null).t == b.t then
          rev := node b.t ((rev.headD .null).c.list ++ b.c.list) :: rev.drop 1
        else rev := b :: rev
    return (rev.reverse,state)

-- Discover definitions using the same grammar as the rendering pass;
-- strings resembling definitions inside literal blocks remain literal.
def read (inl : InlineParser) (parseAttr : String → J) (o : Opt) (s : String) : Doc := Id.run do
  let p : Parser := {o,inlineFn := inl,parse := parseAttr}
  let ls := s.splitOn "\n"
  let mut refs : Refs := {}
  if s.contains '[' then
    let (_,st) := blocks {p with collecting := true} 128 false ls {}
    refs := {links := st.explicitLinks ++ st.headings.reverse}
    let p' := {p with refs}
    let ns := st.notes.map fun (key,xs) => (key,(blocks p' 128 false xs {}).1)
    refs := {refs with notes := ns}
    -- Resolve one level of nested notes without following cycles recursively.
    if st.notes.any (fun (_,xs) => xs.any (·.contains "[^")) then
      let q := {p with refs}
      let nested := st.notes.map fun (key,xs) => (key,(blocks q 128 false xs {}).1)
      refs := {refs with notes := nested}
  let (bs,st) := blocks {p with refs} 128 false ls {}
  return {blocks := bs,warnings := st.warnings.reverse}

end Quill.Markdown
