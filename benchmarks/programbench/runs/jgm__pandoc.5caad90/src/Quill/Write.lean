import Quill.Types
namespace Quill.Write
open Quill.Types

-- The layout pass only sees spaces introduced by Space or SoftBreak.
-- Spaces inside commands and literal code never turn into line breaks.
private structure C where
  o : Opt
  w : String
  depth : Nat := 0
  enumDepth : Nat := 0
  margin : Nat := 0
  inFigure : Bool := false
  font : String := "R"

private abbrev Render := C → J → String
private def tex (c : C) := c.w == "latex" || c.w == "beamer"
private def sp := "\u0001"
private def flat (s : String) := s.replace sp " "
private def lines := String.intercalate "\n"
private def paras := String.intercalate "\n\n"
private def indent (n : Nat) (s : String) :=
  lines ((s.splitOn "\n").map fun x => if x == "" then x else rep n ++ x)
private def hang (lead s : String) :=
  let xs := s.splitOn "\n"
  rtrim lead ++ (if xs.headD "" == "" then "" else rep (lead.length - (rtrim lead).length) ++ xs.headD "") ++
    (if xs.tail.isEmpty then "" else "\n" ++ indent lead.length (lines xs.tail))
private def layout (c : C) (s : String) : String := Id.run do
  if c.o.wrap != "auto" || c.w == "mediawiki" then return flat s
  let mut out := ""
  for l in s.splitOn "\n" do
    let ws := l.splitOn sp
    let mut line := ws.headD ""
    for w in ws.tail do
      if c.margin + line.length + w.length + 1 > c.o.columns && line != "" then
        out := out ++ line ++ "\n"
        line := w
      else line := line ++ " " ++ w
    out := out ++ line ++ "\n"
  return (out.dropEnd 1).toString

private def cmd (name s : String) := "\\" ++ name ++ "{" ++ s ++ "}"
private def env (name s : String) (opt : String := "") :=
  lines [cmd "begin" name ++ opt, s, cmd "end" name]
private def surround (b s : String) := b ++ s ++ b
private def label (id : String) := if id.isEmpty then "" else cmd "label" id
private def target (id : String) := if id.isEmpty then "" else cmd "phantomsection" "" ++ label id
private def chars (s : String) (f : Char → String) := String.join (s.toList.map f)

private def latexEsc (code : Bool) (s : String) : String := Id.run do
  let mut out := ""
  let mut prev := ' '
  for ch in s.toList do
    let x := String.singleton ch
    out := out ++ match ch with
      | '%' | '$' | '&' | '#' | '_' | '{' | '}' => "\\" ++ x
      | '\\' => "\\textbackslash{}"
      | '~' => "\\textasciitilde{}"
      | '^' => "\\textasciicircum{}"
      | '|' => "\\textbar{}"
      | '<' => "\\textless{}"
      | '>' => "\\textgreater{}"
      | '[' | ']' => "{" ++ x ++ "}"
      | '\u00a0' => "~"
      | '…' => "\\ldots{}"
      | '–' => "--"
      | '—' => "---"
      | '‘' => "`"
      | '’' => "'"
      | '“' => "``"
      | '”' => "''"
      | ' ' => if code then "\\ " else x
      | '-' => if prev == '-' then "{-}" else "-"
      | '\'' => if code then "\\textquotesingle{}" else "'"
      | '`' => if code then "\\textasciigrave{}" else x
      | _ => x
    prev := ch
  return out

private def esc (c : C) (s : String) : String :=
  if tex c then latexEsc false s else match c.w with
  | "rst" => chars s fun ch =>
    (if "\\`*_|".contains ch then "\\" else "") ++ String.singleton ch
  | "man" => chars s fun
    | '\\' => "\\[rs]" | '-' => "\\-" | '"' => "\\[dq]" | '\'' => "\\[aq]"
    | '‘' => "\\[oq]" | '’' => "\\[cq]" | '“' => "\\[lq]" | '”' => "\\[rq]"
    | '—' => "\\[em]" | '–' => "\\[en]" | '…' => "\\&..."
    | '\u00a0' => "\\ " | ch => String.singleton ch
  | "mediawiki" => ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
  | "typst" => chars s fun ch =>
    (if "\\*_#@$[]<>~`".contains ch then "\\" else "") ++ String.singleton ch
  | "org" => s.replace "\u00a0" "\\nbsp{}"
  | _ => s

private def raw (c : C) (fmt s : String) (block : Bool) :=
  if fmt == c.o.writer || fmt == c.w || (tex c && ["tex","latex"].contains fmt) ||
     (c.w == "mediawiki" && fmt == "html") then s
  else if c.w == "rst" && block then ".. raw:: " ++ fmt ++ "\n\n" ++ indent 3 s
  else if c.w == "org" && fmt == "html" then
    if block then lines ["#+begin_export html",s,"#+end_export"] else ""
  else ""

private def ix (t : String) :=
  (["Emph","Strong","Strikeout","Superscript","Subscript","SmallCaps","Underline","Code"].idxOf t)
private def style (c : C) (t s : String) : String := Id.run do
  let i := ix t
  if tex c then
    return cmd (["emph","textbf","st","textsuperscript","textsubscript","textsc","ul","texttt"][i]?.getD "emph") s
  if c.w == "man" then
    if t == "Strikeout" then return "[STRIKEOUT:" ++ s ++ "]"
    let f := (["I","B","","","","","","CR"][i]?.getD "")
    return if f == "" then s else "\\f[" ++ f ++ "]" ++ s ++ "\\f[" ++ c.font ++ "]"
  if c.w == "rst" then
    match t with
    | "Strikeout" => return "[STRIKEOUT:" ++ s ++ "]"
    | "Superscript" => return ":sup:`" ++ s ++ "`"
    | "Subscript" => return ":sub:`" ++ s ++ "`"
    | _ => pure ()
  if c.w == "org" && (i == 3 || i == 4) then return (if i == 3 then "^{" else "_{") ++ s ++ "}"
  if c.w == "typst" && i > 1 && i < 7 then
    return "#" ++ (["","","strike","super","sub","smallcaps","underline"][i]?.getD "") ++ "[" ++ s ++ "]"
  let b := match c.w with
    | "rst" => ["*","**","","","","","","``"]
    | "org" => ["/","*","+","","","","_","="]
    | "asciidoc" => ["_","*","[line-through]#","^","~","","[underline]#","`"]
    | "mediawiki" => ["''","'''","<s>","<sup>","<sub>","","<u>","<code>"]
    | "textile" => ["_","*","-","^","~","","","@"]
    | "jira" => ["_","*","-","^","~","","+","{{"]
    | "typst" => ["_","*","","","","","","`"]
    | _ => ["*","**","","","","","","`"]
  let l := b[i]?.getD ""
  let r := if l.startsWith "<" then "</" ++ drop 1 l else if l.endsWith "#" then "#"
    else if l == "{{" then "}}" else l
  return l ++ s ++ r

private def br (c : C) :=
  if tex c then "\\\\\n" else match c.w with
  | "org" => "\\\\\n" | "asciidoc" => " +\n" | "mediawiki" => "<br />\n"
  | "man" => "\n.br\n" | "typst" => " \\\n" | _ => "\n"

private def mathText (c : C) (display : Bool) (s : String) : String :=
  if tex c || c.w == "org" then
    if display then "\\[" ++ s ++ "\\]" else "\\(" ++ s ++ "\\)"
  else match c.w with
  | "rst" => if display then ".. math:: " ++ s else ":math:`" ++ s ++ "`"
  | "asciidoc" => if display then lines ["[latexmath]","++++",s,"++++"] else "latexmath:[" ++ s ++ "]"
  | "mediawiki" => "<math>" ++ s ++ "</math>"
  | "typst" => if display then "$ " ++ s ++ " $" else "$" ++ s ++ "$"
  | _ => s

private def link (c : C) (url txt plain : String) : String := Id.run do
  let mail := url.startsWith "mailto:"
  let auto := plain == url || (mail && drop 7 url == plain)
  let localRef := url.startsWith "#"
  if tex c then
    let u := (url.replace "%" "\\%").replace "#" "\\#"
    if localRef then return "\\hyperref[" ++ drop 1 url ++ "]{" ++ txt ++ "}"
    if mail && auto then return cmd "href" u ++ "{" ++ cmd "nolinkurl" plain ++ "}"
    if auto then return cmd "url" u
    return cmd "href" u ++ "{" ++ txt ++ "}"
  match c.w with
  | "org" => return "[[" ++ url ++ (if auto then "" else "][" ++ flat txt) ++ "]]"
  | "asciidoc" =>
    if localRef then return "<<" ++ drop 1 url ++ "," ++ txt ++ ">>"
    if auto then return plain
    return (if url.contains ":" then "" else "link:") ++ url ++ "[" ++ txt ++ "]"
  | "mediawiki" =>
    if auto then return url
    if !url.contains ":" then return "[[" ++ url ++ "|" ++ txt ++ "]]"
    return "[" ++ url ++ " " ++ txt ++ "]"
  | "rst" =>
    if auto then return plain
    return "`" ++ txt ++ " <" ++ url ++ ">`__"
  | "man" => return if auto then esc c plain else "\\c\n.UR " ++ esc c url ++ "\n" ++ txt ++ "\n.UE \\c\n"
  | "typst" => return "#link(" ++ (if localRef then "<" ++ drop 1 url ++ ">" else "\"" ++ url ++ "\"") ++ ")" ++
      (if auto then "" else "[" ++ txt ++ "]")
  | "jira" => return "[" ++ txt ++ "|" ++ url ++ "]"
  | "textile" => return "\"" ++ txt ++ "\":" ++ url
  | _ => return if auto then plain else txt ++ " (" ++ url ++ ")"

private def graphic (a : J) (url alt : String) : String := Id.run do
  let mut opts := []
  for (k,v) in a.kvs do
    if k == "width" || k == "height" then
      let dim := if v.endsWith "%" then
          let n := ((v.dropEnd 1).toString.toNat?).getD 100
          let p := if n % 100 == 0 then "" else "." ++ (if n % 100 < 10 then "0" else "") ++ toString (if n % 10 == 0 then n%100/10 else n%100)
          toString (n / 100) ++ p ++ (if k == "width" then "\\linewidth" else "\\textheight")
        else if v.endsWith "px" then (v.dropEnd 2).toString ++ "pt" else v
      opts := opts ++ [k ++ "=" ++ dim]
  let bounded := opts.isEmpty
  if !bounded && !(a.kvs.lookup "height").isSome then opts := opts ++ ["height=\\textheight"]
  opts := opts ++ ["keepaspectratio"] ++ (if alt.isEmpty then [] else ["alt={" ++ latexEsc false alt ++ "}"])
  let g := "\\includegraphics[" ++ String.intercalate "," opts ++ "]{" ++ url ++ "}"
  return if bounded then cmd "pandocbounded" g else g

private def image (c : C) (a : J) (url alt title : String) : String :=
  if tex c then graphic a url alt else match c.w with
  | "rst" => if c.inFigure then ".. figure:: " ++ url ++ (if alt == "" then "" else "\n   :alt: " ++ alt)
    else "|" ++ (if alt == "" then "image" else alt) ++ "|"
  | "org" => "[[" ++ (if url.contains ":" then "" else "file:") ++ url ++ "]]"
  | "asciidoc" => (if c.inFigure then "image::" else "image:") ++ url ++ "[" ++ alt ++ "]"
  | "mediawiki" => "[[File:" ++ url ++ (if c.inFigure then "|thumb" else "") ++
      (if alt.isEmpty then "" else "|" ++ alt) ++ "]]"
  | "typst" => "#image(\"" ++ url ++ "\")"
  | "man" => "[IMAGE: " ++ alt ++ "]"
  | _ => "!" ++ url ++ (if title.isEmpty then "" else "(" ++ title ++ ")") ++ "!"

private def inlines (go : Render) (c : C) (xs : List J) : String := Id.run do
  let mut s := ""
  let mut prev := ""
  for j in xs do
    let p := go c j
    if c.w == "rst" && !p.isEmpty && !s.isEmpty then
      let styled := fun t => ["Strong","Emph","Code","Link","Math","Subscript","Superscript"].contains t
      if (styled prev && (styled j.t || (p.toList.headD ' ').isAlphanum || p.startsWith "…")) ||
         (styled j.t && (s.toList.getLast?.getD ' ').isAlphanum) then s := s ++ "\\ "
    s := s ++ p
    prev := j.t
  return s

private def blocks (go : Render) (c : C) (xs : List J) : String := Id.run do
  let mut s := ""
  let mut prev := ""
  for j in xs do
    let p := go c j
    let p := if c.w == "man" && prev == "Header" && p.startsWith ".PP\n" then drop 4 p else p
    if p != "" then
      let sep := if s == "" then ""
        else if c.w == "rst" && prev.endsWith "List" && j.t == "BlockQuote" then "\n\n..\n\n"
        else if (prev == "Plain" && !tex c && c.w != "rst") || c.w == "man" || (c.w == "org" && prev == "Header") || (c.w == "mediawiki" && prev == "BlockQuote") then "\n" else "\n\n"
      s := s ++ sep ++ p
      prev := j.t
  return s

private def inlineNode (go : Render) (c : C) (j : J) : String := Id.run do
  let a := j.arg 0
  let b := j.arg 1
  let u := j.arg 2
  match j.t with
  | "Str" => return esc c j.c.s
  | "Space" => return sp
  | "SoftBreak" => return if c.o.wrap == "preserve" then "\n" else sp
  | "LineBreak" => return br c
  | "Code" => return style c "Code" (if tex c then latexEsc true b.s else
        if ["mediawiki","man"].contains c.w then esc c b.s else b.s)
  | "Math" => return mathText c (a.t == "DisplayMath") b.s
  | "RawInline" => return raw c a.s b.s false
  | "Link" => return link c (u.idx 0).s (go c b) (stringify b)
  | "Image" => return image c a (u.idx 0).s (stringify b) (u.idx 1).s
  | "Cite" => return go c b
  | "Span" =>
    let x := go c b
    if tex c then
      let y := if a.classes.contains "smallcaps" then cmd "textsc" x else x
      return (if a.ident.isEmpty then "" else "\\protect\\phantomsection" ++ label a.ident) ++ "{" ++ y ++ "}"
    return x
  | "Quoted" =>
    let q := if a.t == "DoubleQuote" then ("“","”") else ("‘","’")
    return esc c q.1 ++ go c b ++ esc c q.2
  | "Note" =>
    let x := blocks go {c with margin := c.margin + 2} j.c.list
    let n := (j.get "number").s
    if tex c then return cmd "footnote" x
    match c.w with
    | "rst" => return sp ++ "[" ++ n ++ "]_"
    | "org" => return "[fn:" ++ n ++ "]"
    | "mediawiki" => return "<ref>" ++ x ++ "</ref>"
    | "asciidoc" => return "footnote:[" ++ x ++ "]"
    | "typst" => return "#footnote[" ++ x ++ "]"
    | _ => return "[" ++ n ++ "]"
  | t =>
    if ix t >= 8 then return ""
    let f := if t == "Emph" then "I" else if t == "Strong" then "B" else c.font
    return style c t (go {c with font := f} j.c)

private def directive (s : String) (a : J) :=
  (if a.ident.isEmpty then "" else ".. _" ++ a.ident ++ ":\n\n") ++ s

private def header (c : C) (j : J) (s : String) : String := Id.run do
  let n := (j.arg 0).n
  let a := j.arg 1
  let id := a.ident
  let auto := id == slug {c.o with readerExt := []} (stringify (j.arg 2))
  let mark := fun (ch : Char) => surround (rep n ch) (" " ++ s ++ " ")
  if tex c then
    let top := c.o.get "top-level-division"
    let k := if top == "part" then n-1 else if top == "chapter" then n else n+1
    let un := a.classes.contains "unnumbered"
    let some name := ["part","chapter","section","subsection","subsubsection","paragraph","subparagraph"][k]?
      | return s
    let alt := latexEsc false (stringify (j.arg 2))
    let text := if alt != s && (j.arg 2).list.any (fun x =>
        ["Math","Code","Link","Image","Note","RawInline","Span","Superscript","Subscript"].contains x.t)
      then cmd "texorpdfstring" s ++ "{" ++ alt ++ "}" else s
    return cmd (name ++ if un then "*" else "") text ++ label id ++
      (if un && !a.classes.contains "unlisted" then "\n\\addcontentsline{toc}{" ++ name ++ "}{" ++ s ++ "}" else "")
  match c.w with
  | "rst" =>
    let title := s ++ "\n" ++ rep s.length (['=','-','~','^','\'','"'][n-1]?.getD ' ')
    return if auto then title else directive title a
  | "org" =>
    let props := (if id.isEmpty then [] else [("CUSTOM_ID",id)]) ++ (if a.classes.isEmpty then [] else [("CLASS",String.intercalate " " a.classes)]) ++ a.kvs
    return rep n '*' ++ " " ++ s ++ (if props.isEmpty then "" else
      "\n" ++ indent 0 (lines ( [":PROPERTIES:"] ++ props.map (fun (k,v) => ":" ++ k ++ ": " ++ v) ++ [":END:"] )))
  | "man" => return (if n == 1 then ".SH " else ".SS ") ++ s
  | "mediawiki" => return (if id == "" then "" else "<span id=\"" ++ id ++ "\"></span>\n") ++ mark '='
  | "asciidoc" => return (if id == "" || auto then "" else "[[" ++ id ++ "]]\n") ++ rep (n+1) '=' ++ " " ++ s
  | "typst" => return rep n '=' ++ " " ++ s ++ (if id.isEmpty then "" else " <" ++ id ++ ">")
  | "textile" | "jira" => return "h" ++ toString n ++ ". " ++ s
  | _ => return s

private def rule (c : C) : String :=
  if tex c then "\\begin{center}\\rule{0.5\\linewidth}{0.5pt}\\end{center}" else
  match c.w with
  | "org" => "--------------" | "asciidoc" => "'''''" | "mediawiki" => "-----" | "rst" => "--------------"
  | "man" => ".PP\n   *   *   *   *   *" | "typst" => "#line(length: 100%)" | _ => "----"

private def quotation (c : C) (s : String) : String :=
  if tex c then env "quote" s else match c.w with
  | "org" => lines ["#+begin_quote",s,"#+end_quote"]
  | "rst" => indent 3 s
  | "man" => lines [".RS",s,".RE"]
  | "asciidoc" => lines ["____",s,"____"]
  | "mediawiki" => "<blockquote>" ++ s ++ "\n</blockquote>"
  | "typst" => lines ["#quote(block: true)[",indent 2 s,"]"]
  | "textile" => "bq. " ++ s
  | "jira" => lines ["{quote}",s,"{quote}"]
  | _ => s

private def codeBlock (c : C) (a : J) (s : String) : String := Id.run do
  let lang := (a.classes.filter fun x => !["numberLines","number-lines","number","sourceCode"].contains x).headD ""
  let numbered := a.classes.any (["numberLines","number-lines","number"].contains ·)
  if tex c then
    if c.o.flag "listings" || c.o.get "syntax-highlighting" == "idiomatic" then
      let lg := match lang with
        | "python" => "Python" | "haskell" => "Haskell" | "cpp" => "C++"
        | "c" => "C" | "java" => "Java" | "ruby" => "Ruby" | _ => lang
      let opts := (if lg == "" then [] else ["language=" ++ lg]) ++ (if numbered then ["numbers=left"] else [])
      return env "lstlisting" s (if opts.isEmpty then "" else "[" ++ String.intercalate ", " opts ++ "]")
    return target a.ident ++ env "verbatim" s
  match c.w with
  | "rst" =>
    return (if lang == "" && !numbered then "::" else ".. code:: " ++ lang) ++
      (if numbered then "\n   :number-lines:" else "") ++ "\n\n" ++ indent 3 s
  | "org" =>
    let k := if lang == "" then "example" else "src"
    return lines ["#+begin_" ++ k ++ (if lang == "" then "" else " " ++ lang),s,"#+end_" ++ k]
  | "man" => return lines [".IP", ".EX",esc c s,".EE"]
  | "asciidoc" => return if lang == "" then lines ["....",s,"...."] else lines ["[source," ++ lang ++ "]","----",s,"----"]
  | "mediawiki" => return if lang == "" then "<pre>" ++ s ++ "</pre>" else "<syntaxhighlight lang=\"" ++ lang ++ "\">" ++ s ++ "</syntaxhighlight>"
  | "typst" => return lines ["```" ++ lang,s,"```"]
  | "jira" => return lines [(if lang == "" then "{noformat}" else "{code:" ++ lang ++ "}"),s,
      (if lang == "" then "{noformat}" else "{code}")]
  | "textile" => return "bc. " ++ s
  | _ => return s

private def tight (items : List J) :=
  items.all fun it => it.list.all fun b => b.t != "Para"

private def enumSetup (c : C) (a : J) : String := Id.run do
  let n := (a.idx 0).n
  let styleName := (a.idx 1).t
  let d := (a.idx 2).t
  let ctr := "enum" ++ (["i","ii","iii","iv"][c.enumDepth]?.getD "i")
  let fmt := match styleName with
    | "LowerAlpha" => "alph" | "UpperAlpha" => "Alph"
    | "LowerRoman" => "roman" | "UpperRoman" => "Roman" | _ => "arabic"
  let start := if n == 1 then "" else cmd "setcounter" ctr ++ "{" ++ toString (Int.ofNat n - 1) ++ "}\n"
  if styleName == "DefaultStyle" && d == "DefaultDelim" then return start
  let marker := (if d == "TwoParens" then "(" else "") ++ cmd fmt ctr ++
    (if d == "OneParen" || d == "TwoParens" then ")" else ".")
  return "\\def\\label" ++ ctr ++ "{" ++ marker ++ "}\n" ++ start

private def listBlock (go : Render) (c : C) (j : J) : String := Id.run do
  let ordered := j.t == "OrderedList"
  let defn := j.t == "DefinitionList"
  let items := if ordered then (j.arg 1).list else j.c.list
  let start := if ordered then ((j.arg 0).idx 0).n else 1
  let isTight := tight (if defn then items.flatMap (fun it => (it.idx 1).list) else items)
  let mut rows := []
  let mut num := start
  for item in items do
    let term := if defn then flat (go c (item.idx 0)) else ""
    let bullet := if ordered then toString num ++ "." else "-"
    let lead := match c.w with
      | "rst" => if defn then "   " else if ordered then bullet ++ " " else "- "
      | "mediawiki" | "jira" | "textile" => rep (c.depth+1) (if ordered then '#' else '*') ++ " "
      | "asciidoc" => rep (c.depth+1) (if ordered then '.' else '*') ++ " "
      | "typst" => if ordered then "+ " else "- "
      | _ => bullet ++ " "
    let n := if tex c then 2 else lead.length
    let ctx := { c with margin := c.margin + n, depth := c.depth+1, enumDepth := c.enumDepth + (if ordered then 1 else 0) }
    let body := if defn then paras ((item.idx 1).list.map fun it => blocks go ctx it.list)
      else blocks go ctx item.list
    let line := if tex c then
        "\\item" ++ (if defn then "[" ++ term ++ "]" else "") ++
          (if body.isEmpty then "" else "\n" ++ (if defn then body else indent 2 body))
      else match c.w with
        | "man" => (if defn then ".TP\n" ++ term else if ordered then ".IP \"" ++ bullet ++ "\" " ++ toString n
                     else ".IP \\(bu 2") ++ "\n" ++ body
        | "org" => hang lead (if defn then term ++ " :: " ++ body else body)
        | "asciidoc" => (if defn then term ++ "::\n  " else lead) ++ body
        | "mediawiki" => (if defn then "; " ++ term ++ "\n: " else lead) ++ body
        | "textile" | "jira" => lead ++ body
        | _ => if defn then term ++ "\n" ++ indent n body else hang lead body
    rows := line :: rows
    num := num+1
  if tex c then
    let name := if defn then "description" else if ordered then "enumerate" else "itemize"
    return env name ((if ordered then enumSetup c (j.arg 0) else "") ++
      (if isTight then "\\tightlist\n" else "") ++ lines rows.reverse)
  return (if c.w == "asciidoc" && ordered then "[arabic]\n" else "") ++ (if isTight || c.w == "man" then lines else paras) rows.reverse

private def table (go : Render) (c : C) (j : J) : String := Id.run do
  let specs := (j.arg 2).list
  let align := specs.map fun col => match (col.idx 0).t with
    | "AlignRight" => "r" | "AlignCenter" => "c" | _ => "l"
  let cap := blocks go c ((j.arg 1).idx 1).list
  let convert := fun row => ((J.idx row 1).list.map fun cell =>
    (blocks go c (cell.idx 4).list).replace "\n" " ")
  let heads := ((j.arg 3).idx 1).list.map convert
  let rows := (((j.arg 4).list.flatMap fun b => (b.idx 2).list ++ (b.idx 3).list) ++
    ((j.arg 5).idx 1).list).map convert
  if tex c then
    let tr := fun xs => String.intercalate " & " xs ++ " \\\\"
    let h := if heads.isEmpty then "" else lines (heads.map tr) ++ "\n\\midrule\\noalign{}\n"
    let tbl := env "longtable" ((if cap == "" then "" else cmd "caption" cap ++ "\\tabularnewline\n\\toprule\\noalign{}\n" ++ h ++ "\\endfirsthead\n") ++
      "\\toprule\\noalign{}\n" ++ h ++ "\\endhead\n\\bottomrule\\noalign{}\n\\endlastfoot\n" ++ lines (rows.map tr))
      ("[]{@{}" ++ String.join align ++ "@{}}")
    return if cap == "" then "{\\def\\LTcaptype{none} % do not increment counter\n" ++ tbl ++ "\n}" else tbl
  let all := heads ++ rows
  let widths := (List.range specs.length).map fun i =>
    all.foldl (fun n row => max n (row[i]?.getD "").length) 1
  if c.w == "org" || c.w == "rst" then
    let rst := c.w == "rst"
    let border := if rst then String.intercalate " " (widths.map (rep · '=')) else
      "|" ++ String.intercalate "+" (widths.map (fun n => rep (n+2) '-')) ++ "|"
    let tr := fun row => Id.run do
      let cells := List.zipWith (fun w (x : String) => x ++ rep (w-x.length)) widths row
      return if rst then rtrim (String.intercalate " " cells) else "| " ++ String.intercalate " | " cells ++ " |"
    return (if rst then border ++ "\n" else if cap == "" then "" else "#+caption: " ++ cap ++ "\n") ++
      lines (heads.map tr ++ (if heads.isEmpty then [] else [border]) ++ rows.map tr) ++
      (if rst then "\n" ++ border else "")
  if c.w == "mediawiki" then
    return lines (["{| class=\"wikitable\""] ++ heads.map (fun xs => "! " ++ String.intercalate " !! " xs) ++
      rows.map (fun xs => "|-\n| " ++ String.intercalate " || " xs) ++ ["|}"])
  if c.w == "man" then
    return lines ([".TS","tab(@);",String.intercalate " " align ++ "."] ++ all.map (String.intercalate "@") ++ [".TE"])
  return lines (["|==="] ++ all.map (fun xs => "|" ++ String.intercalate " |" xs) ++ ["|==="])

private def figure (go : Render) (c : C) (j : J) : String := Id.run do
  let cap := blocks go c ((j.arg 1).idx 1).list
  let body := blocks go {c with inFigure := true} (j.arg 2).list
  if tex c then
    return env "figure" ("\\centering\n" ++ body ++ (if cap == "" then "" else "\n" ++ cmd "caption" cap)
      ++ label (j.arg 0).ident)
  if cap == "" then return body
  match c.w with
  | "org" => return "#+caption: " ++ cap ++ "\n" ++ body
  | "rst" => return body ++ "\n\n" ++ indent 3 cap
  | "asciidoc" => return "." ++ cap ++ "\n" ++ body
  | "typst" => return "#figure(" ++ body ++ ", caption: [" ++ cap ++ "])"
  | _ => return body

private def divBlock (c : C) (a : J) (s : String) : String := Id.run do
  if c.w == "beamer" then
    for cls in ["columns","column","notes"] do
      if a.classes.contains cls then
        if cls == "notes" then return cmd "note" s
        if cls == "column" then
          let width := (a.kvs.lookup "width").getD "0.48"
          return env cls s ("{" ++ width ++ "\\textwidth}")
        return env cls s
  if tex c && a.classes.contains "csl-entry" then return "\\bibitem[\\citeproctext]{" ++ a.ident ++ "}\n" ++ s
  if tex c && a.classes.contains "csl-bib-body" then return "\\protect\\phantomsection" ++ label a.ident ++ "\n\\begin{CSLReferences}{1}{1}\n" ++ s ++ "\n\n\\end{CSLReferences}"
  if tex c then return (if a.ident == "" then "" else "\\protect\\phantomsection" ++ label a.ident ++ "\n") ++ s
  if c.w == "rst" then
    let cls := String.intercalate " " a.classes
    let inner := if cls == "" then s else ".. container:: " ++ cls ++ "\n\n" ++ indent 3 s
    return directive inner a
  return s

private def render : Nat → Render
  | 0, _, _ => ""
  | fuel+1, c, j => Id.run do
    let go := render fuel
    match j with
    | .arr xs => return inlines go c xs
    | _ => pure ()
    match j.t with
    | "Para" | "Plain" =>
      let s := go c j.c
      if c.w == "rst" && s.contains "\n" then return "| " ++ s.replace "\n" "\n| " |> flat
      let p := layout c s
      if p == "" then return ""
      if c.w == "man" then
        let q := if p.startsWith "." then "\\&" ++ p else p
        return (if j.t == "Para" then ".PP\n" else "") ++ q.replace "\n " "\n\\ "
      return p
    | "Header" => return header c j (flat (go c (j.arg 2)))
    | "BlockQuote" =>
      let margin := c.margin + (if c.w == "rst" then 3 else 0)
      return quotation c (blocks go {c with margin} j.c.list)
    | "LineBlock" =>
      let xs := j.c.list.map (fun x => flat (go c x))
      if c.w == "rst" then return lines (xs.map ("| " ++ ·))
      return String.intercalate (br c) xs
    | "RawBlock" => return raw c (j.arg 0).s (j.arg 1).s true
    | "CodeBlock" => return codeBlock c (j.arg 0) (j.arg 1).s
    | "HorizontalRule" => return rule c
    | "Div" => return divBlock c (j.arg 0) (blocks go c (j.arg 1).list)
    | "BulletList" | "DefinitionList" | "OrderedList" => return listBlock go c j
    | "Table" => return table go c j
    | "Figure" => return figure go c j
    | _ => return inlineNode go c j

private def beamer (go : Render) (c : C) (xs : List J) : String := Id.run do
  let mut level := 7
  let mut prev := 7
  for b in xs do
    if b.t != "Header" then level := min level prev
    prev := if b.t == "Header" then (b.arg 0).n else 7
  level := (c.o.get "slide-level").toNat?.getD (if level == 7 then 7 else level)
  let mut out := []
  let mut title := J.null
  let mut body := []
  for b in xs ++ [tag "EndSlides"] do
    if (b.t == "Header" && (b.arg 0).n <= level) || b.t == "HorizontalRule" || b.t == "EndSlides" then
      if title.t == "Header" || !body.isEmpty then
        let a := title.arg 1
        let t := flat (go c (title.arg 2))
        let opts := (if body.any (fun x => J.t x == "CodeBlock") && !a.classes.contains "fragile" then ["fragile"] else []) ++ a.classes
        let opt := (if opts.isEmpty then "" else "[" ++ String.intercalate "," opts ++ "]") ++
          (if t.isEmpty then "" else "{" ++ t ++ "}")
        let prefixLabel := if a.ident == "" then "" else "\\protect\\phantomsection" ++ label a.ident ++ "\n"
        out := env "frame" (prefixLabel ++ blocks go c body.reverse) opt :: out
      title := .null
      body := []
      if b.t == "Header" then
        if (b.arg 0).n < level then out := go c b :: out
        else title := b
    else body := b :: body
  return paras out.reverse

-- Endnote numbering follows source order, independent of wrapping and nesting.
private def collect : Nat → J → StateM (List J) J
  | 0, j => pure j
  | k+1, j => do
    match j with
    | .arr xs => return .arr (← xs.mapM (collect k))
    | .obj xs =>
      if j.t == "Note" then
        let notes ← get
        set (j.c :: notes)
        return .obj (("number",.num (notes.length+1)) :: xs)
      return .obj (← xs.mapM fun (key,v) => do return (key, ← collect k v))
    | _ => return j

private def substitutions : Nat → J → List String
  | 0, _ => []
  | k+1, j =>
    match j with
    | .arr xs => xs.flatMap (substitutions k)
    | .obj _ =>
      match j.t with
      | "Figure" => []
      | "Image" =>
        let alt := stringify (j.arg 1)
        [".. |" ++ (if alt.isEmpty then "image" else alt) ++ "| image:: " ++ ((j.arg 2).idx 0).s]
      | _ => substitutions k j.c
    | _ => []

def write (o : Opt) (d : Doc) : String := Id.run do
  let w := if o.writer == "asciidoctor" then "asciidoc" else o.writer
  let c : C := {o,w}
  let go := render 512
  let (doc,notes) := if ["rst","org","man"].contains w then
      (collect 512 (.arr d.blocks)).run [] else (J.arr d.blocks, [])
  let mut s := if w == "beamer" then beamer go c doc.list else blocks go c doc.list
  let mut n := 1
  for note in notes.reverse do
    let lead := match w with
      | "rst" => ".. [" ++ toString n ++ "] "
      | "org" => "[fn:" ++ toString n ++ "] "
      | _ => ".IP \"" ++ toString n ++ ".\" 4\n"
    let x := blocks go c note.list
    s := s ++ "\n\n" ++ (if w == "man" then lead ++ x else hang lead x)
    n := n+1
  if w == "rst" then
    let defs := (substitutions 512 doc).eraseDups
    if !defs.isEmpty then s := s ++ "\n\n" ++ lines defs
  return (flat s).dropEndWhile (· == '\n') |>.toString

end Quill.Write
