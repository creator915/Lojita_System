import Quill.Types
namespace Quill.Extra
open Quill.Types

private def family (w : String) : String :=
  if w.startsWith "docbook" then "db"
  else if w.startsWith "jats" then "jats"
  else if w.startsWith "bbcode" then "bbcode"
  else w

private def kv (k v : String) : String := " " ++ k ++ "=\"" ++ escapeHtml v ++ "\""
private def optKV (k v : String) : String := if v == "" then "" else kv k v
private def attrs (a : J) : String :=
  optKV "id" a.ident ++ optKV "class" (String.intercalate " " a.classes) ++
    String.join (a.kvs.map fun (k,v) => kv k v)

private def el (t s : String) (a : String := "") : String :=
  "<" ++ t ++ a ++ ">" ++ s ++ "</" ++ t ++ ">"

private def emptyTag (t : String) (a : String := "") : String := "<" ++ t ++ a ++ " />"
private def bb (t s : String) (a : String := "") : String :=
  "[" ++ t ++ a ++ "]" ++ s ++ "[/" ++ t ++ "]"
private def idLabel (id' : String) := if id' == "" then "" else "<" ++ id' ++ ">"
private def textileAttr (a : J) : String :=
  let s := String.intercalate " " a.classes ++ (if a.ident == "" then "" else "#" ++ a.ident)
  if s == "" then "" else "(" ++ s ++ ")"

private def rtfChar (c : Char) : String :=
  let u := fun (n : Nat) => "\\u" ++ (if n > 32767 then "-" ++ toString (65536-n) else toString n) ++ "?"
  let n := c.toNat
  if c == '\n' then "\\line\n" else if c == '\t' then "\\tab "
  else if "\\{}".contains c then "\\" ++ String.singleton c
  else if n < 128 then String.singleton c
  else if n < 65536 then u n
  else u (55296 + (n-65536)/1024) ++ u (56320 + (n-65536)%1024)

private def esc (f s : String) : String :=
  match f with
  | "rtf" => String.join (s.toList.map rtfChar)
  | "texinfo" => ((s.replace "@" "@@").replace "{" "@{").replace "}" "@}"
  | "typst" => s.foldl (fun acc c =>
      if "\\#[]*$@<>_~".contains c then (acc.push '\\').push c else acc.push c) ""
  | "bbcode" => s
  | _ => escapeHtml s

-- Explicit soft boundaries keep attributes, code and link destinations intact.
private def br := "\x1f"
private def layout (o : Opt) (n : Nat) (s : String) : String := Id.run do
  let pad := rep n
  let mut out := ""
  for ln in s.splitOn "\n" do
    let mut curr := ""
    for w in ln.splitOn br do
      if curr.isEmpty then curr := w
      else if o.wrap == "auto" && n + curr.length + w.length + 1 > o.columns then
        out := out ++ pad ++ curr ++ "\n"
        curr := w
      else curr := curr ++ " " ++ w
    out := out ++ (if curr.isEmpty then "" else pad ++ curr) ++ "\n"
  return (out.dropEnd 1).toString

private def style (f t s : String) : String :=
  let (db,ja,ty,rt,tx,ti,bc) := match t with
    | "Emph" => ("emphasis","italic","emph","i","_","emph","i")
    | "Strong" => ("emphasis","bold","strong","b","*","strong","b")
    | "Underline" => ("emphasis","underline","underline","ul","+","","u")
    | "Strikeout" => ("emphasis","strike","strike","strike","-","textstrikeout","s")
    | "Superscript" => ("superscript","sup","super","super","^","sup","sup")
    | "Subscript" => ("subscript","sub","sub","sub","~","sub","sub")
    | "SmallCaps" => ("phrase","sc","smallcaps","scaps","","sc","")
    | _ => ("literal","monospace","","f1","@","code","")
  match f with
  | "db" => el db s (match t with
      | "Strong" => kv "role" "strong"
      | "Strikeout" => kv "role" "strikethrough"
      | "Underline" => kv "role" "underline"
      | "SmallCaps" => kv "role" "smallcaps"
      | _ => "")
  | "jats" => el ja s
  | "typst" => if ty.isEmpty then s else "#" ++ ty ++ "[" ++ s ++ "]"
  | "rtf" => "{\\" ++ rt ++ " " ++ s ++ "}"
  | "textile" => tx ++ s ++ tx
  | "texinfo" => if ti.isEmpty then s else "@" ++ ti ++ "{" ++ s ++ "}"
  | "bbcode" => if bc.isEmpty then s else bb bc s
  | _ => el t s

private def link (o : Opt) (j : J) (s : String) : String :=
  let f := family o.writer
  let im := j.t == "Image"
  let dest := j.arg 2
  let url := (dest.idx 0).s
  let title := (dest.idx 1).s
  let internal := url.startsWith "#"
  let ref := drop 1 url
  let label := stringify (j.arg 1)
  let auto := label == url
  let mail := "mailto:" ++ label == url
  let xl := kv "xlink:href" url
  let ext := if url.contains '.' then (url.splitOn ".").getLast?.getD "" else ""
  match f with
  | "xml" => el j.t s (attrs (j.arg 0) ++ kv (if im then "src" else "href") url ++ optKV "title" title)
  | "db" =>
    if im then el "inlinemediaobject" ("\n  " ++ el "imageobject" ("\n    " ++ emptyTag "imagedata" (kv "fileref" url) ++ "\n  ") ++
      (if s == "" then "" else "\n  " ++ el "textobject" ("\n    " ++ el "phrase" s ++ "\n  ")) ++ "\n")
    else if internal then el "link" s (kv "linkend" ref)
    else if mail then el "email" s
    else if o.writer == "docbook4" then el "ulink" s (kv "url" url)
    else el "link" s xl
  | "jats" =>
    if im then el "inline-graphic" ("\n  " ++ el "alt-text" s ++ "\n") (kv "mimetype" "image" ++ kv "mime-subtype" ext ++ xl)
    else if internal then el "xref" s (kv "rid" ref)
    else if mail then el "email" s
    else el "ext-link" s (kv "ext-link-type" "uri" ++ xl)
  | "typst" =>
    let dst := if internal then idLabel ref else "\"" ++ url.replace "\"" "\\\"" ++ "\""
    if im then "#box(image(" ++ dst ++ (if s == "" then "" else ", alt: \"" ++ s ++ "\"") ++ "))" else "#link(" ++ dst ++ ")[" ++ s ++ "]"
  | "textile" =>
    let suffix := if title == "" then "" else "(" ++ title ++ ")"
    if im then "!" ++ url ++ (if label == "" then suffix else "(" ++ label ++ ")") ++ "!"
    else "\"" ++ s ++ suffix ++ "\":" ++ url
  | "texinfo" =>
    if im then "@image{" ++ take (url.length - (if ext == "" then 0 else ext.length+1)) url ++ ",,," ++ s ++ (if ext == "" then "" else "," ++ ext) ++ "}"
    else if internal then "@ref{" ++ ref ++ ",," ++ s ++ "}"
    else if mail then "@email{" ++ s ++ "}"
    else "@uref{" ++ esc f url ++ (if auto then "" else "," ++ s) ++ "}"
  | "rtf" =>
    if im then "{\\cf1 [image: " ++ url ++ "]\\cf0}" else "{\\field{\\*\\fldinst{HYPERLINK \"" ++ esc f url ++ "\"}}{\\fldrslt{\\ul\n" ++ s ++ "\n}}}\n"
  | _ => if im then bb "img" url (optKV "alt" s) else if auto then bb "url" s else bb "url" s ("=" ++ url)

private def rawOK (o : Opt) (fmt : String) :=
  fmt == o.writer || (family o.writer == "db" && fmt == "docbook") ||
    (family o.writer == "jats" && fmt == "jats") || (o.writer == "textile" && fmt == "html")

private def inlineText (o : Opt) (blocks : List J → String) : Nat → J → String
  | 0, _ => ""
  | k+1, j =>
    let f := family o.writer
    let go := fun (v : J) => String.join (v.list.map (inlineText o blocks k))
    let a := j.arg 0
    let b := j.arg 1
    let space := if ["db","jats","texinfo","typst"].contains f then br else " "
    match j.t with
    | "Str" => esc f j.c.s
    | "Space" => space
    | "SoftBreak" => if f == "xml" then emptyTag "SoftBreak" else if o.wrap == "preserve" then "\n" else space
    | "LineBreak" => match f with
      | "xml" => emptyTag "LineBreak"
      | "typst" => " \\\n"
      | "rtf" => "\\line\n"
      | "jats" => "<break/>"
      | "texinfo" => "@*\n"
      | _ => "\n"
    | "Code" =>
      if f == "xml" then el "Code" (esc f b.s) (attrs a)
      else if f == "typst" then
        let fence := if b.s.contains "`" then "``` " else "`"
        fence ++ b.s ++ (if fence.length == 1 then fence else " ```")
      else style f "Code" (esc f b.s)
    | "Math" =>
      let display := a.t == "DisplayMath"
      let s := b.s
      match f with
      | "xml" => el "Math" (esc f s) (kv "type" a.t)
      | "typst" => if display then "$ " ++ s ++ " $" else "$" ++ s ++ "$"
      | "jats" => el (if display then "disp-formula" else "inline-formula") (el "tex-math" ("<![CDATA[" ++ s.replace "]]>" "]]]]><![CDATA[>" ++ "]]>"))
      | "texinfo" => "@math{" ++ esc f s ++ "}"
      | _ => esc f s
    | "RawInline" =>
      if f == "xml" then el "RawInline" (esc f b.s) (kv "format" a.s)
      else if rawOK o a.s then b.s else ""
    | "Span" => if f == "xml" then el "Span" (go b) (attrs a)
      else if f == "typst" && a.ident != "" then "#[" ++ go b ++ "]" ++ idLabel a.ident
      else go b
    | "Cite" => go b
    | "Quoted" =>
      let dbl := a.t == "DoubleQuote"
      match f with
      | "xml" => el "Quoted" (go b) (kv "type" a.t)
      | "db" => el "quote" (go b)
      | "texinfo" => if dbl then "``" ++ go b ++ "''" else "`" ++ go b ++ "'"
      | _ => esc f (if dbl then "“" else "‘") ++ go b ++ esc f (if dbl then "”" else "’")
    | "Link" | "Image" => link o j (go b)
    | "Note" =>
      let s := blocks j.c.list
      match f with
      | "xml" => el "Note" ("\n" ++ s ++ "\n")
      | "db" => el "footnote" ("\n" ++ s ++ "\n")
      | "jats" => el "fn" ("\n" ++ s ++ "\n")
      | "typst" => "#footnote[" ++ s ++ "]"
      | "texinfo" => "@footnote{" ++ s ++ "}"
      | "rtf" => "{\\super\\chftn}{\\footnote " ++ s ++ "}"
      | _ => "[" ++ s ++ "]"
    | _ => style f j.t (go j.c)

private def surround (n : Nat) (t body : String) (a : String := "") : String :=
  rep n ++ el t ("\n" ++ body ++ "\n" ++ rep n) a

private def dbId (o : Opt) (id' : String) : String :=
  optKV (if o.writer == "docbook4" then "id" else "xml:id") id'

private def rtfPara (n : Nat) (s : String) (tight := false) (marker := "") : String :=
  "{\\pard \\ql \\f0 \\sa" ++ (if tight then "0" else "180") ++ " \\li" ++ toString n ++
    (if marker.isEmpty then " \\fi0 " else " \\fi-360 " ++ marker ++ " \\tx" ++ toString n ++ "\\tab ") ++
    s ++ "\\par}"

private def header (o : Opt) (j : J) (s : String) : String :=
  let a := j.arg 1
  let level := (j.arg 0).n
  let l := toString level
  match family o.writer with
  | "xml" => el "Header" s (attrs a ++ kv "level" l)
  | "typst" => rep level '=' ++ " " ++ s ++ (if a.ident == "" then "" else "\n" ++ idLabel a.ident)
  | "texinfo" =>
    let name := stringify j
    let cmd := ["chapter","section","subsection","subsubsection"][level-1]?.getD "subheading"
    "@node " ++ name ++ "\n@" ++ cmd ++ " " ++ s
  | "textile" => "h" ++ l ++ textileAttr a ++ ". " ++ s
  | "rtf" => rtfPara 0 ("\\outlinelevel" ++ toString (level-1) ++ " \\b \\fs" ++
      toString (40 - 4 * min 6 level) ++ " " ++ s)
  | "bbcode" => if level == 1 then bb "u" (bb "b" s) else if level == 2 then bb "b" s else bb "i" s
  | _ => s

private def codeBlock (o : Opt) (n : Nat) (j : J) : String :=
  let a := j.arg 0
  let lang := a.classes.headD ""
  let code := (j.arg 1).s
  let f := family o.writer
  let s := esc f code
  match f with
  | "xml" => el "CodeBlock" s (attrs a)
  | "db" => rep n ++ el "programlisting" ("\n" ++ s ++ "\n") (dbId o a.ident ++ optKV "language" lang)
  | "jats" => rep n ++ (if lang == "" then el "preformat" s (optKV "id" a.ident)
      else el "code" s (optKV "id" a.ident ++ kv "language" lang))
  | "typst" =>
    let longest := code.foldl (fun (p : Nat × Nat) c =>
      if c == '`' then (max p.1 (p.2+1), p.2+1) else (p.1,0)) (2,0)
    let fence := rep (longest.1+1) '`'
    fence ++ lang ++ "\n" ++ code ++ "\n" ++ fence
  | "rtf" => rtfPara n ("\\f1 " ++ s)
  | "textile" => "bc" ++ textileAttr a ++ ". " ++ code ++ "\n"
  | "texinfo" => "@verbatim\n" ++ code ++ "\n@end verbatim"
  | _ => bb "code" (code ++ "\n")

private def listBlock (o : Opt) (n : Nat) (j : J) (go : Nat → List J → String)
    (ins : J → String) : String := Id.run do
  let ordered := j.t == "OrderedList"
  let a := j.arg 0
  let start := if ordered then (a.idx 0).n else 1
  let items := (if ordered then j.arg 1 else j.c).list
  let tight := items.all fun item => item.list.all (·.t != "Para")
  let f := family o.writer
  let mut rows := []
  for it in items, i in [0:items.length] do
    let xs := it.list
    let num := toString (start + i)
    let row := match f with
      | "xml" => surround 0 "item" (go 0 xs)
      | "jats" | "db" =>
        surround (n+2) (if f == "jats" then "list-item" else "listitem") (go (n+4) xs)
      | "rtf" =>
        let marker := if ordered then num ++ "." else "\\bullet"
        let first := xs.headD .null
        let tailBlocks := if ["Plain","Para"].contains first.t then xs.drop 1 else xs
        let more := go (n+360) tailBlocks
        let last := if i + 1 == items.length && tight && more == "" then "\\sa180" else ""
        rtfPara (n+360) ((if ["Plain","Para"].contains first.t then ins first.c else "") ++ last) tight marker ++ (if more == "" then "" else "\n" ++ more)
      | "typst" =>
        let marker := if ordered then (if i == 0 && start != 1 then num ++ ". " else "+ ") else "- "
        marker ++ ((go 0 xs).replace "\n" "\n  ").replace "\n  \n" "\n\n"
      | "texinfo" => "@item\n" ++ go 0 xs
      | "textile" => rep (n+1) (if ordered then '#' else '*') ++ " " ++ go (n+1) xs
      | _ => "[*]" ++ go 0 xs
    rows := row :: rows
  let body := String.intercalate (if !tight && f == "typst" then "\n\n" else "\n") rows.reverse
  return match f with
    | "xml" =>
      let atts := if ordered then kv "start" (toString start) ++ kv "style" (a.idx 1).t ++ kv "delimiter" (a.idx 2).t else ""
      surround n j.t body atts
    | "db" =>
      let styleName := match (a.idx 1).t with
        | "LowerAlpha" => "loweralpha"
        | "UpperAlpha" => "upperalpha"
        | "LowerRoman" => "lowerroman"
        | "UpperRoman" => "upperroman"
        | "Decimal" => "arabic"
        | _ => ""
      surround n (if ordered then "orderedlist" else "itemizedlist") body
        ((if tight then kv "spacing" "compact" else "") ++ optKV "numeration" styleName ++
          (if start == 1 then "" else kv "startingnumber" (toString start)))
    | "jats" => surround n "list" body (kv "list-type" (if ordered then "order" else "bullet"))
    | "bbcode" => bb "list" ("\n" ++ body ++ "\n") (if ordered then "=1" else "")
    | "texinfo" =>
      let cmd := if ordered then "enumerate" else "itemize"
      "@" ++ cmd ++ "\n" ++ body ++ "\n@end " ++ cmd
    | _ => body

private def definitions (o : Opt) (n : Nat) (j : J) (go : Nat → List J → String)
    (ins : J → String) : String :=
  let f := family o.writer
  let join := String.intercalate "\n"
  let body := join (j.c.list.map fun pair =>
    let term := (ins (pair.idx 0)).replace br " "
    let defs := (pair.idx 1).list
    let bodyAt := fun m => join (defs.map fun v => go m v.list)
    match f with
    | "db" | "jats" =>
      let db := f == "db"
      let item := surround (n+4) (if db then "listitem" else "def") (bodyAt (n+6))
      surround (n+2) (if db then "varlistentry" else "def-item")
        (rep (n+4) ++ el "term" term ++ "\n" ++ item)
    | "xml" => surround 0 "item" (el "term" term ++ "\n" ++
        join (defs.map fun d => surround 0 "definition" (go 0 d.list)))
    | "textile" => "- " ++ term ++ " := " ++ bodyAt 0
    | "typst" => "/ " ++ term ++ ": " ++ (bodyAt 0).replace "\n" "\n  "
    | "texinfo" => "@item " ++ term ++ "\n" ++ bodyAt 0
    | "rtf" => rtfPara n (style f "Strong" term) ++ "\n" ++ bodyAt (n+360)
    | _ => style f "Strong" term ++ "\n" ++ bodyAt 0)
  match f with
  | "xml" => surround 0 j.t body
  | "db" => surround n "variablelist" body
  | "jats" => surround n "def-list" body
  | "texinfo" => "@table @asis\n" ++ body ++ "\n@end table"
  | _ => body

private def table (o : Opt) (n : Nat) (j : J) (go : Nat → List J → String)
    (ins : J → String) : String :=
  let f := family o.writer
  let head := ((j.arg 3).idx 1).list
  let rows := (j.arg 4).list.flatMap fun v => (v.idx 2).list ++ (v.idx 3).list
  let foot := ((j.arg 5).idx 1).list
  let caption := stringify ((j.arg 1).idx 1)
  let width := (j.arg 2).list.length
  let join := String.intercalate "\n"
  let xml := f == "xml"
  let pad := if xml then 0 else 2
  let tn := if f == "jats" then n+2 else n
  let rn := tn + 2*pad
  let cellText := fun (cell : J) =>
    let data := (cell.idx 4).list
    match data with
    | [p] => if p.t == "Plain" || p.t == "Para" then (ins p.c).replace br " " else go 0 data
    | _ => go 0 data
  let group := fun (h : Bool) (vs : List J) => join (vs.map fun row =>
    let cells := (row.idx 1).list
    let texts := if xml then [] else cells.map cellText
    match f with
    | "textile" => "|" ++ String.join (texts.map fun s => (if h then "_. " else "") ++ s ++ "|")
    | "typst" => "  " ++ String.intercalate " " (texts.map fun s => "[" ++ s ++ "],")
    | "texinfo" => (if h then "@headitem " else "@item ") ++ String.intercalate " @tab " texts
    | "rtf" =>
      let edges := String.join ((List.range width).map fun i => "\\cellx" ++ toString ((i+1)*8640 / width))
      "{\\trowd" ++ edges ++ "\n" ++
        join (texts.map fun s => "\\intbl " ++ (if h then style f "Strong" s else s) ++ "\\cell") ++ "\\row}"
    | "bbcode" => String.intercalate " | " (if h then texts.map (style f "Strong") else texts)
    | "xml" => surround 0 "Row" (join (cells.map fun c => surround 0 "Cell" (go 0 (c.idx 4).list)))
    | _ => surround rn "tr" (join (texts.map fun s => rep (rn+2) ++ el (if h then "th" else "td") s)))
  let xmlGroup := fun (name : String) (h : Bool) (vs : List J) =>
    if vs.isEmpty then "" else surround (tn+pad) name (group h vs)
  let cat := fun (xs : List String) => join (xs.filter (!·.isEmpty))
  let text := fun _ : Unit => cat [group true head, group false rows, group false foot]
  match f with
  | "db" | "jats" =>
    let tab := cat [xmlGroup "thead" true head, xmlGroup "tbody" false rows, xmlGroup "tfoot" false foot]
    let desc := if caption.isEmpty then "" else
      rep (n+2) ++ (if f == "db" then el "title" (escapeHtml caption) else el "caption" (el "p" (escapeHtml caption)))
    if f == "db" then surround n (if caption.isEmpty then "informaltable" else "table") (cat [desc,tab])
    else surround n "table-wrap" (cat [desc,surround tn "table" tab])
  | "xml" => surround 0 "Table" (cat [
      if caption.isEmpty then "" else el "Caption" (escapeHtml caption),
      xmlGroup "TableHead" true head, xmlGroup "TableBody" false rows, xmlGroup "TableFoot" false foot]) (attrs (j.arg 0))
  | "typst" => "#table(\n  columns: " ++ toString width ++ ",\n" ++ text () ++ "\n)"
  | "texinfo" => "@multitable @columnfractions " ++ String.intercalate " "
      (List.replicate width (if width == 1 then "1" else "0." ++ (if width > 10 then "0" else "") ++ toString (100/width))) ++ "\n" ++ text () ++ "\n@end multitable"
  | _ => text ()

private def block (o : Opt) (n : Nat) (j : J) (go : Nat → List J → String)
    (ins : J → String) : String :=
  let f := family o.writer
  let a := j.arg 0
  let b := j.arg 1
  match j.t with
  | "Plain" | "Para" =>
    let s := ins j.c
    match f with
    | "xml" => el j.t s
    | "db" => surround n "para" (layout o (n+2) s)
    | "jats" => layout o n (el "p" s)
    | "rtf" => rtfPara n s (j.t == "Plain")
    | "typst" | "texinfo" => layout o 0 s
    | _ => s
  | "Header" => header o j ((ins (j.arg 2)).replace br " ")
  | "BulletList" | "OrderedList" => listBlock o n j go ins
  | "CodeBlock" => codeBlock o n j
  | "BlockQuote" =>
    match f with
    | "xml" => surround 0 j.t (go 0 j.c.list)
    | "db" | "jats" => surround n (if f == "db" then "blockquote" else "disp-quote") (go (n+2) j.c.list)
    | "rtf" => go (n+720) j.c.list
    | "textile" => "bq. " ++ go 0 j.c.list ++ "\n\n"
    | "texinfo" => "@quotation\n" ++ go 0 j.c.list ++ "\n@end quotation"
    | "typst" => "#quote(block: true)[\n" ++ go 0 j.c.list ++ "\n]"
    | _ => bb "quote" ("\n" ++ go 0 j.c.list ++ "\n")
  | "HorizontalRule" => match f with
    | "xml" => emptyTag j.t
    | "db" => rep n ++ "<simpara>***</simpara>"
    | "jats" => rep n ++ "<hr/>"
    | "rtf" => rtfPara n "\\qc * * *"
    | "typst" => "#line(length: 100%)"
    | "textile" => "<hr />"
    | "texinfo" => "@center * * *"
    | _ => "[hr]"
  | "RawBlock" =>
    if f == "xml" then el j.t (esc f b.s) (kv "format" a.s)
    else if rawOK o a.s then b.s else ""
  | "Div" =>
    if f == "xml" then surround 0 j.t (go 0 b.list) (attrs a)
    else if f == "typst" && a.ident != "" then "#[\n" ++ go 0 b.list ++ "\n]" ++ idLabel a.ident
    else go n b.list
  | "Figure" =>
    let body := go n (j.arg 2).list
    let cap := go n (b.idx 1).list
    match f with
    | "xml" => surround n j.t (surround n "Caption" cap ++ "\n" ++ body) (attrs a)
    | "typst" => "#figure(\n  " ++ (if body.startsWith "#" then drop 1 body else body) ++
        (if cap == "" then "" else ",\n  caption: [" ++ cap ++ "]") ++ "\n)" ++ idLabel a.ident
    | "jats" => surround n "fig" (surround (n+2) "caption" cap ++ "\n" ++ body) (optKV "id" a.ident)
    | _ => body
  | "Table" => table o n j go ins
  | "DefinitionList" => definitions o n j go ins
  | "LineBlock" =>
    if f == "xml" then surround n j.t (String.intercalate "\n" (j.c.list.map fun ln => el "line" (ins ln)))
    else go n [node "Para" (List.intercalate [tag "LineBreak"] (j.c.list.map J.list))]
  | _ => ""

private def levelOf (j : J) := (j.arg 0).n

private def menu (level : Nat) (js : List J) : String :=
  let names := ((js.filter (·.t == "Header")).takeWhile (fun h => levelOf h >= level)).filterMap
    (fun h => if levelOf h == level then some ("* " ++ stringify h ++ "::") else none)
  "@menu\n" ++ String.intercalate "\n" names ++ "\n@end menu"

private def dbNS := " xmlns=\"http://docbook.org/ns/docbook\" xmlns:xlink=\"http://www.w3.org/1999/xlink\""

private def openSection (o : Opt) (n : Nat) (j : J) (title : String) : String :=
  let id' := (j.arg 1).ident
  let start := if family o.writer == "jats" then "<sec" ++ optKV "id" id'
    else if o.writer == "docbook4" then "<sect" ++ toString (levelOf j) ++ dbId o id'
    else "<section" ++ (if n == 0 && !o.standalone && o.writer != "docbook4" then dbNS else "") ++ dbId o id'
  rep n ++ start ++ ">\n" ++ layout o (n+2) (el "title" title)

-- One pass maintains the currently open heading levels. A subsection can
-- skip levels, so indentation uses the stack depth rather than the level.
private def blocks (o : Opt) : Nat → Nat → List J → String
  | 0, _, _ => ""
  | k+1, base, js => Id.run do
    let f := family o.writer
    let sectioned := f == "jats" || f == "db"
    let closeTag := fun (ls : List Nat) => if o.writer == "docbook4" then "</sect" ++ toString (ls.headD 1) ++ ">" else if f == "db" then "</section>" else "</sec>"
    let go := blocks o k
    let ins := fun (v : J) => String.join (v.list.map (inlineText o (go 0) (k+1)))
    let mut levels : List Nat := []
    let mut prev := ""
    let mut out := ""
    for j in js, i in [0:js.length] do
      let isHdr := j.t == "Header"
      if isHdr && (sectioned || f == "texinfo") then
        let level := levelOf j
        let firstChild := levels.isEmpty || level > levels.headD 0
        let closing := levels.takeWhile (· >= level)
        if f == "db" && prev == "Header" && !closing.isEmpty then
          let p := rep (base + 2 * levels.length)
          out := out ++ "\n" ++ p ++ "<para>\n" ++ p ++ "</para>"
        for _ in closing do
          let tagName := closeTag levels
          levels := levels.drop 1
          if sectioned then
            out := out ++ "\n" ++ rep (base + 2 * levels.length) ++ tagName
        if f == "texinfo" && firstChild then
          out := out ++ (if out.isEmpty then "" else "\n\n") ++ menu level (js.drop i)
          prev := "Menu"
      let n := base + (if sectioned then levels.length * 2 else 0)
      let s := if isHdr && sectioned then openSection o n j (ins (j.arg 2))
        else block o n j go ins
      if isHdr && (sectioned || f == "texinfo") then levels := levelOf j :: levels
      if s != "" then
        let sep := if out.isEmpty then ""
          else if sectioned || ["xml","rtf"].contains f ||
            (prev == "Header" && ["typst","texinfo"].contains f) ||
            (f == "textile" && base > 0 && prev == "Plain") then "\n" else "\n\n"
        out := out ++ sep ++ s
        prev := j.t
    if sectioned then
      if f == "db" && prev == "Header" then
        let p := rep (base + 2 * levels.length)
        out := out ++ "\n" ++ p ++ "<para>\n" ++ p ++ "</para>"
      for _ in levels do
        let tagName := closeTag levels
        levels := levels.drop 1
        out := out ++ "\n" ++ rep (base + 2 * levels.length) ++ tagName
    return out

private def xmlMeta (o : Opt) : Nat → J → String
  | 0, _ => ""
  | k+1, v =>
    let go := xmlMeta o k
    match v.t with
    | "MetaInlines" => el v.t (String.join (v.c.list.map (inlineText o (blocks o 256 0) 256)))
    | "MetaBlocks" => surround 0 v.t (blocks o 256 0 v.c.list)
    | "MetaMap" => surround 0 v.t (String.intercalate "\n" (v.c.fields.map fun (key,x) => el "entry" (go x) (kv "key" key)))
    | "MetaList" => surround 0 v.t (String.intercalate "\n" (v.c.list.map go))
    | _ => el v.t (escapeHtml v.c.s)

def write (o : Opt) (d : Doc) : String :=
  let body := blocks o 256 0 d.blocks
  let result := match family o.writer with
    | "xml" =>
      let metas := if d.metadata.isEmpty then emptyTag "meta" else
        surround 0 "meta" (String.intercalate "\n" (d.metadata.map fun (key,v) =>
          el "entry" (xmlMeta o 256 v) (kv "key" key)))
      "<?xml version='1.0' ?>\n" ++ surround 0 "Pandoc"
        (metas ++ "\n" ++ (if body.isEmpty then emptyTag "blocks" else surround 0 "blocks" body))
        (kv "api-version" "1,23,1,2")
    | "texinfo" =>
      let title := stringify (d.get "title")
      "@node Top\n@top " ++ (if title.isEmpty then "Top" else esc "texinfo" title) ++ "\n\n" ++ body
    | "db" =>
      if o.standalone then
        "<?xml version=\"1.0\" encoding=\"utf-8\" ?>\n" ++ surround 0 "article" body
          (if o.writer == "docbook4" then "" else dbNS ++ kv "version" "5.0")
      else body
    | _ => body
  rtrim (result.replace br " ")

end Quill.Extra
