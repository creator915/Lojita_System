import Quill.Types
import Quill.Wire
import Quill.Cli
import Quill.Catalog
import Quill.Metadata
import Quill.Html
import Quill.Text
import Quill.Write
namespace Quill.Template
open Quill.Types Quill.Catalog Quill.Metadata

abbrev Tokens := List (Bool × String)
def opens (s : String) := s.startsWith "if(" || s.startsWith "for("
def ends (s : String) := s == "endif" || s == "endfor"
def control (s : String) := opens s || ends s || s == "else" || s == "sep"

def normalizeBraces (s : String) : String := Id.run do
  let mut out := ""
  let mut active := false
  for c in s.toList do
    if !active && c == '{' && out.endsWith "$" then active := true
    else if active && c == '}' then
      active := false
      out := out.push '$'
    else out := out.push c
  return out

def tokenize (s : String) : Tokens := Id.run do
  let mut ts := []
  let lines := (if s.contains ("$" ++ "{") then normalizeBraces s else s).splitOn "\n"
  for x in lines, i in [:lines.length] do
    let line := (splitOnce "$--" x).1
    if trim line == "" && x.contains "$--" then continue
    let parts := line.splitOn "$"
    let mid := parts[1]?.getD ""
    let solo := parts.length == 3 && trim (parts.headD "") == "" && trim (parts[2]?.getD "") == ""
    let foldLine := solo && (control mid || mid.endsWith "()")
    let mut cmd := false
    for v in parts do
      if cmd || (!foldLine && v != "") then
        ts := (cmd,if cmd && solo && v.endsWith "()" then v ++ "\n" else v) :: ts
      cmd := !cmd
    if !foldLine && i+1 < lines.length then ts := (false,"\n")::ts
  return ts.reverse

def scope (xs : Tokens) : Tokens × Tokens × Tokens := Id.run do
  let mut a := []
  let mut b := []
  let mut second := false
  let mut level := 0
  let mut rest := xs
  for (c,s) in xs do
    rest := rest.drop 1
    if c then
      if ends s then
        if level == 0 then break
        level := level - 1
      else if opens s then level := level + 1
      else if level == 0 && (s == "else" || s == "sep") then
        second := true
        continue
    if second then b := (c,s)::b else a := (c,s)::a
  return (a.reverse,b.reverse,rest)

def items : J → List J | .null => [] | .arr xs => xs | x => [x]
def asText (v : J) : String := String.join ((items v).map J.s)
def truth : J → Bool
  | .null => false
  | .bool b => b
  | .arr xs => !xs.isEmpty
  | .obj xs => !xs.isEmpty
  | x => x.s != ""

def resolve (m : Meta) (key : String) : J :=
  match m.lookup key with
  | some v => v
  | none => (key.splitOn ".").foldl J.get (.obj m)

def aligned (out s : String) :=
  let indent := (out.splitOn "\n").getLast?.getD ""
  if indent != "" && trim indent == "" then s.replace "\n" ("\n" ++ indent) else s

def render : Nat → Meta → Tokens → String
  | 0,_,_ => ""
  | d+1,m,xs => Id.run do
    let mut out := ""
    let mut ts := xs
    for _ in xs do
      let (cmd,t)::tail := ts | break
      ts := tail
      if !cmd then out := out ++ t
      else if opens t then
        let k := trim (take ((splitOnce "(" t).2.length - 1) (splitOnce "(" t).2)
        let v := resolve m k
        let (a,b,r) := scope tail
        ts := r
        if t.startsWith "if(" then
          out := out ++ render d m (if truth v then a else b)
        else
          let parts := (items v).map fun x => render d ((k,x)::("it",x)::m) a
          out := out ++ String.intercalate (render d m b) parts
      else if (trim t).endsWith "()" then
        let name := take ((trim t).length-2) t
        let content := render d m (tokenize (resource ("templates/" ++ name)))
        if content != "" then
          let pad := if name == "styles.html" then "    " else ""
          out := out ++ pad ++ (rtrim content).replace "\n" ("\n" ++ pad) ++ (if t.endsWith "\n" then "\n" else "")
      else if t == "" then out := out.push '$'
      else
        let (key,pipe) := splitOnce "/" t
        let v := resolve m (trim key)
        let val := match pipe with
          | "uppercase" => (asText v).toUpper
          | "lowercase" => (asText v).toLower
          | "length" => toString (items v).length
          | "first" => asText ((items v).headD .null)
          | "last" => asText ((items v).getLast?.getD .null)
          | _ => asText v
        out := out ++ aligned out val
    return out

def html (o : Opt) := ["html","html4","html5","revealjs","s5","slidy","slideous","dzslides"].contains o.writer
def tex (o : Opt) := ["latex","beamer"].contains o.writer
def textWriter (o : Opt) := o.writer.startsWith "markdown" || o.writer.startsWith "commonmark" || ["gfm","plain"].contains o.writer

def showMeta (o : Opt) : Nat → J → J
  | 0,_ => .null
  | d+1,x =>
    match x.t with
    | "MetaList" => .arr (x.c.list.map (showMeta o d))
    | "MetaMap" => .obj (x.c.fields.map fun (k,v) => (k,showMeta o d v))
    | "MetaBool" => x.c
    | "MetaInlines" | "MetaBlocks" | "MetaString" =>
      let blocks := match x.t with
        | "MetaInlines" => [tag "Plain" x.c]
        | "MetaString" => [node "Plain" [str x.c.s]]
        | _ => x.c.list
      let opt := {o with wrap := "none", standalone := false}
      let doc : Doc := {blocks}
      .str (if html o then Html.write opt doc else if textWriter o then Text.write opt doc else Write.write opt doc)
    | _ => x

def fromFile (files : KV) (f : String) : String :=
  let s := (files.lookup f).getD ""
  if s.endsWith "\n" then take (s.length-1) s else s

def defaultTitle (o : Opt) : String :=
  let name := (((o.files.headD "-").splitOn "/").getLast?.getD "-")
  take (name.length - (Cli.suffixOf name).length) name

def iso (s : String) : String := Id.run do
  let months := words "january february march april may june july august september october november december"
  let ns := words (s.toLower.replace "," "")
  if let [a,b,y] := ns then
    let (m,d) := if a.toNat?.isSome then (b,a) else (a,b)
    let i := months.idxOf m + 1
    let pad := fun (n : Nat) => (if n < 10 then "0" else "") ++ toString n
    if i <= 12 && d.toNat?.isSome && y.length == 4 then return y ++ "-" ++ pad i ++ "-" ++ pad (d.toNat?.getD 1)
  return (
  if s.length == 4 && s.toNat?.isSome then s ++ "-01-01"
  else if s.length == 10 && s.contains '-' then s
  else if s.length == 7 && s.contains '-' then s ++ "-01"
  else "")

def titleblock (o : Opt) (m : Meta) : String :=
  if m.isEmpty then ""
  else if o.writer == "plain" then
    let s := asText (resolve m "title")
    let a := String.intercalate "; " ((items (resolve m "author")).map J.s)
    let date := asText (resolve m "date")
    (if s == "" then "" else s ++ "\n") ++ (if a == "" then "" else a ++ "\n") ++ date
  else if o.wext "yaml_metadata_block" then
    let lines := (m.mergeSort fun a b => a.1 <= b.1).map fun (k,v) => k ++ ":" ++
      match v with
      | .arr vs => String.join (vs.map (fun x => "\n- " ++ x.s))
      | _ => " " ++ v.s
    "---\n" ++ String.intercalate "\n" lines ++ "\n---"
  else ""

def cssCode : String := "html { -webkit-text-size-adjust: 100%; }\npre > code.sourceCode { white-space: pre; position: relative; }\npre > code.sourceCode > span { display: inline-block; line-height: 1.25; }\npre > code.sourceCode > span:empty { height: 1.2em; }\n.sourceCode { overflow: visible; }\ncode.sourceCode > span { color: inherit; text-decoration: inherit; }\ndiv.sourceCode { margin: 1em 0; }\npre.sourceCode { margin: 0; }\n@media screen {\ndiv.sourceCode { overflow: auto; }\n}\n@media print {\npre > code.sourceCode { white-space: pre-wrap; }\npre > code.sourceCode > span { text-indent: -5em; padding-left: 5em; }\n}\npre.numberSource code\n  { counter-reset: source-line 0; }\npre.numberSource code > span\n  { position: relative; left: -4em; counter-increment: source-line; }\npre.numberSource code > span > a:first-child::before\n  { content: counter(source-line);\n    position: relative; left: -1em; text-align: right; vertical-align: baseline;\n    border: none; display: inline-block;\n    -webkit-touch-callout: none; -webkit-user-select: none;\n    -khtml-user-select: none; -moz-user-select: none;\n    -ms-user-select: none; user-select: none;\n    padding: 0 4px; width: 4em;\n    color: #aaaaaa;\n  }\npre.numberSource { margin-left: 3em; border-left: 1px solid #aaaaaa;  padding-left: 4px; }\ndiv.sourceCode\n  {   }\n@media screen {\npre > code.sourceCode > span > a:first-child::before { text-decoration: underline; }\n}\ncode span.al { color: #ff0000; font-weight: bold; } /* Alert */\ncode span.an { color: #60a0b0; font-weight: bold; font-style: italic; } /* Annotation */\ncode span.at { color: #7d9029; } /* Attribute */\ncode span.bn { color: #40a070; } /* BaseN */\ncode span.bu { color: #008000; } /* BuiltIn */\ncode span.cf { color: #007020; font-weight: bold; } /* ControlFlow */\ncode span.ch { color: #4070a0; } /* Char */\ncode span.cn { color: #880000; } /* Constant */\ncode span.co { color: #60a0b0; font-style: italic; } /* Comment */\ncode span.cv { color: #60a0b0; font-weight: bold; font-style: italic; } /* CommentVar */\ncode span.do { color: #ba2121; font-style: italic; } /* Documentation */\ncode span.dt { color: #902000; } /* DataType */\ncode span.dv { color: #40a070; } /* DecVal */\ncode span.er { color: #ff0000; font-weight: bold; } /* Error */\ncode span.ex { } /* Extension */\ncode span.fl { color: #40a070; } /* Float */\ncode span.fu { color: #06287e; } /* Function */\ncode span.im { color: #008000; font-weight: bold; } /* Import */\ncode span.in { color: #60a0b0; font-weight: bold; font-style: italic; } /* Information */\ncode span.kw { color: #007020; font-weight: bold; } /* Keyword */\ncode span.op { color: #666666; } /* Operator */\ncode span.ot { color: #007020; } /* Other */\ncode span.pp { color: #bc7a00; } /* Preprocessor */\ncode span.sc { color: #4070a0; } /* SpecialChar */\ncode span.ss { color: #bb6688; } /* SpecialString */\ncode span.st { color: #4070a0; } /* String */\ncode span.va { color: #19177c; } /* Variable */\ncode span.vs { color: #4070a0; } /* VerbatimString */\ncode span.wa { color: #60a0b0; font-weight: bold; font-style: italic; } /* Warning */"

def highlightMacros := "\\usepackage{color}\n\\usepackage{fancyvrb}\n\\newcommand{\\VerbBar}{|}\n\\newcommand{\\VERB}{\\Verb[commandchars=\\\\\\{\\}]}\n\\DefineVerbatimEnvironment{Highlighting}{Verbatim}{commandchars=\\\\\\{\\}}\n% Add ',fontsize=\\small' for more characters per line\n\\newenvironment{Shaded}{}{}\n\\newcommand{\\AlertTok}[1]{\\textcolor[rgb]{1.00,0.00,0.00}{\\textbf{#1}}}\n\\newcommand{\\AnnotationTok}[1]{\\textcolor[rgb]{0.38,0.63,0.69}{\\textbf{\\textit{#1}}}}\n\\newcommand{\\AttributeTok}[1]{\\textcolor[rgb]{0.49,0.56,0.16}{#1}}\n\\newcommand{\\BaseNTok}[1]{\\textcolor[rgb]{0.25,0.63,0.44}{#1}}\n\\newcommand{\\BuiltInTok}[1]{\\textcolor[rgb]{0.00,0.50,0.00}{#1}}\n\\newcommand{\\CharTok}[1]{\\textcolor[rgb]{0.25,0.44,0.63}{#1}}\n\\newcommand{\\CommentTok}[1]{\\textcolor[rgb]{0.38,0.63,0.69}{\\textit{#1}}}\n\\newcommand{\\CommentVarTok}[1]{\\textcolor[rgb]{0.38,0.63,0.69}{\\textbf{\\textit{#1}}}}\n\\newcommand{\\ConstantTok}[1]{\\textcolor[rgb]{0.53,0.00,0.00}{#1}}\n\\newcommand{\\ControlFlowTok}[1]{\\textcolor[rgb]{0.00,0.44,0.13}{\\textbf{#1}}}\n\\newcommand{\\DataTypeTok}[1]{\\textcolor[rgb]{0.56,0.13,0.00}{#1}}\n\\newcommand{\\DecValTok}[1]{\\textcolor[rgb]{0.25,0.63,0.44}{#1}}\n\\newcommand{\\DocumentationTok}[1]{\\textcolor[rgb]{0.73,0.13,0.13}{\\textit{#1}}}\n\\newcommand{\\ErrorTok}[1]{\\textcolor[rgb]{1.00,0.00,0.00}{\\textbf{#1}}}\n\\newcommand{\\ExtensionTok}[1]{#1}\n\\newcommand{\\FloatTok}[1]{\\textcolor[rgb]{0.25,0.63,0.44}{#1}}\n\\newcommand{\\FunctionTok}[1]{\\textcolor[rgb]{0.02,0.16,0.49}{#1}}\n\\newcommand{\\ImportTok}[1]{\\textcolor[rgb]{0.00,0.50,0.00}{\\textbf{#1}}}\n\\newcommand{\\InformationTok}[1]{\\textcolor[rgb]{0.38,0.63,0.69}{\\textbf{\\textit{#1}}}}\n\\newcommand{\\KeywordTok}[1]{\\textcolor[rgb]{0.00,0.44,0.13}{\\textbf{#1}}}\n\\newcommand{\\NormalTok}[1]{#1}\n\\newcommand{\\OperatorTok}[1]{\\textcolor[rgb]{0.40,0.40,0.40}{#1}}\n\\newcommand{\\OtherTok}[1]{\\textcolor[rgb]{0.00,0.44,0.13}{#1}}\n\\newcommand{\\PreprocessorTok}[1]{\\textcolor[rgb]{0.74,0.48,0.00}{#1}}\n\\newcommand{\\RegionMarkerTok}[1]{#1}\n\\newcommand{\\SpecialCharTok}[1]{\\textcolor[rgb]{0.25,0.44,0.63}{#1}}\n\\newcommand{\\SpecialStringTok}[1]{\\textcolor[rgb]{0.73,0.40,0.53}{#1}}\n\\newcommand{\\StringTok}[1]{\\textcolor[rgb]{0.25,0.44,0.63}{#1}}\n\\newcommand{\\VariableTok}[1]{\\textcolor[rgb]{0.10,0.09,0.49}{#1}}\n\\newcommand{\\VerbatimStringTok}[1]{\\textcolor[rgb]{0.25,0.44,0.63}{#1}}\n\\newcommand{\\WarningTok}[1]{\\textcolor[rgb]{0.38,0.63,0.69}{\\textbf{\\textit{#1}}}}"

def context (o : Opt) (d : Doc) (files : KV) (body : String) : Meta := Id.run do
  let txt := fun (s : String) => if html o then escapeHtml s else s
  let title := txt (stringify (d.get "title"))
  let authors := d.get "author"
  let names := (if authors.t == "MetaList" then authors.c.list else if authors.t == "" then [] else [authors]).map fun x => txt (stringify x)
  let md := d.metadata.map fun (k,v) => (k, showMeta o 32 v)
  let mut m := md
  let css := o.vals "css"
  let mut vs : Meta := []
  for (k,x) in o.opts do
    if k == "variable" || k == "variable-json" then
      let (key,s) := keyVal x
      let v := if k == "variable-json" then (Wire.json s).toOption.getD .null else J.str s
      let old := (vs.lookup key).getD .null
      vs := set vs key (if (items old).isEmpty then v else .arr (items old ++ [v]))
  if html o then
    let page := if title != "" then title else txt (defaultTitle o)
    let toc := if o.flag "toc" then Html.toc o d else ""
    m := m ++ [("pagetitle",.str page),("toc",.str toc),("table-of-contents",.str toc),
      ("author-meta",.arr (names.map J.str)),("date-meta",.str (iso (stringify (d.get "date")))),
      ("description-meta",.str (txt (stringify (d.get "description")))),("idprefix",.str (o.get "id-prefix")),
      ("abstract-title",.str "Abstract"),("document-css",.bool (css.isEmpty && !(d.metadata.lookup "css").isSome)),
      ("displaymath-css",.bool (!["mathjax","katex","mathml","webtex","gladtex"].any o.has)),
      ("quotes",.bool (o.flag "html-q-tags" && body.contains "<q>")),
      ("table-caption-below",.bool (o.get "table-caption-position" == "below"))]
    if body.contains "class=\"sourceCode" then m := set m "highlighting-css" (.str cssCode)
    if o.has "mathjax" && body.contains "class=\"math " then
      let src := "src=\"" ++ o.get "mathjax" ++ "\""
      let mid := if o.wrap == "auto" && src.length+20 > o.columns then "\n" else " "
      m := set m "math" (.str ("<script defer=\"\"" ++ mid ++ src ++ mid ++ "type=\"text/javascript\"></script>"))
  if tex o then
    if body.contains "\\begin{Shaded}" then m := set m "highlighting-macros" (.str highlightMacros)
    let lang := (splitOnce "-" (stringify (d.get "lang"))).1
    let langs : KV := [("en","english"),("fr","french"),("es","spanish"),("de","ngerman"),("it","italian"),("pt","portuguese"),("ru","russian")]
    if let some l := langs.lookup lang then m := set m "babel-lang" (.str l)
    m := m ++ [("title-meta",.str title),("author-meta",.str (String.intercalate "; " names)),
      ("documentclass",.str (if o.writer == "beamer" then "beamer" else if ["part","chapter"].contains (o.get "top-level-division") then "book" else "article")),
      ("numbersections",.bool (o.flag "number-sections")),("toc",.bool (o.flag "toc")),
      ("toc-depth",.str (o.get "toc-depth" "3")),("graphics",.bool (body.contains "\\includegraphics")),
      ("tables",.bool (body.contains "longtable")),("lof",.bool (o.flag "lof")),("lot",.bool (o.flag "lot"))]
  if textWriter o then m := set m "titleblock" (.str (titleblock o md))
  for (k,opt) in [("header-includes","include-in-header"),("include-before","include-before-body"),("include-after","include-after-body")] do
    if o.has opt then m := set m k (.arr ((o.vals opt).map fun f => .str (fromFile files f)))
  if !css.isEmpty then m := set m "css" (.arr (css.map J.str))
  if o.has "title-prefix" then m := set m "title-prefix" (.str (o.get "title-prefix"))
  m := m ++ [("sourcefile",.arr ((if o.files.isEmpty then ["-"] else o.files).map J.str)),
    ("outputfile",.str (o.get "output" "-")),("curdir",.str "/work"),("pandoc-version",.str "3.9.0.2")]
  return ("body",.str body)::(vs ++ m)

def finish (o : Opt) (d : Doc) (files : KV) (body : String) : String :=
  if !o.standalone || o.writer == "native" then body ++ "\n"
  else
    let path := o.get "template"
    let tmpl := if path == "" then Cli.template o.writer else
      (files.lookup (if Cli.suffixOf path == "" then path ++ "." ++ o.writer else path)).getD ""
    if tmpl.isEmpty then body
    else render 96 (context o d files body) (tokenize tmpl)

end Quill.Template
