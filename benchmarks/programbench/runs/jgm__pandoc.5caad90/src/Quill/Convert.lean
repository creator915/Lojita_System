import Quill.Types
import Quill.Wire
import Quill.Inline
import Quill.Markdown
import Quill.Catalog
import Quill.Cli
import Quill.Messages
import Quill.Notebook
import Quill.Biblio
import Quill.Metadata
import Quill.Html
import Quill.Text
import Quill.Write
import Quill.Read
import Quill.Driver
import Quill.Highlight
import Quill.Native
import Quill.Template
import Quill.Extra
import Quill.Filters
namespace Quill.Convert
open Quill.Types Quill.Cli

def normalize (o : Opt) (s : String) : String := Id.run do
  let s := if s.startsWith "\uFEFF" then drop 1 s else s
  let s := s.replace "\r" ""
  if !s.contains '\t' || o.flag "preserve-tabs" || o.reader == "tsv" then return s
  let stop := min 65536 ((o.get "tab-stop").toNat?.getD 4)
  let mut out := ""
  let mut col := 0
  for c in s.toList do
    if c == '\t' then
      out := out ++ rep (stop - col % stop)
      col := 0
    else
      col := if c == '\n' then 0 else col + 1
      out := out.push c
  return out

def parseDoc (o : Opt) (s : String) : Check Doc := do
  let s := normalize o s
  let md := fun x => Metadata.markdown {o with reader := "markdown",readerExt := ((words (extensionList "markdown")).filter (·.startsWith "+")).map (drop 1)} x
  match o.reader with
  | "ipynb" => Notebook.read md o s
  | "docx" | "odt" | "epub" | "pptx" | "xlsx" =>
    let msg := match o.reader with
      | "docx" => "couldn't unpack docx container: "
      | "epub" => "Couldn't extract ePub file: "
      | "odt" => "Could not unzip ODT: "
      | _ => "Failed to unpack " ++ o.reader.toUpper ++ " archive: "
    let reason := if s == "" || s.startsWith "PK" then "archive reader not available" else "Did not find end of central directory signature"
    throw (fail (if o.reader == "docx" then 63 else 64) (msg ++ reason))
  | "bibtex" | "biblatex" | "csljson" => return Biblio.read s
  | "csv" | "tsv" =>
    (Wire.readCsv (if o.reader == "csv" then ',' else '\t') s).mapError (fail 64)
  | "native" =>
    let some d := Native.read s | throw (fail 64 "couldn't read native")
    return d
  | "json" => (Wire.readJson s).mapError fun e => fail 64 ("JSON parse error: " ++ e)
  | f =>
    if f.startsWith "markdown" || f == "gfm" || f.startsWith "commonmark" then
      Metadata.readMd o s
    else return Read.read md o s

def revise (o : Opt) (file : String) (j : J) : J := Id.run do
  let x := j.arg 0
  let y := j.arg 1
  let z := j.arg 2
  if j.t == "RawInline" && o.flag "strip-comments" && y.s.startsWith "<!--" then return node j.t [x,.str ""]
  if j.t == "Image" && o.has "default-image-extension" && suffixOf (z.idx 0).s == "" then
    return node j.t [x,y,.arr [.str ((z.idx 0).s ++ "." ++ o.get "default-image-extension"),z.idx 1]]
  if file != "" then
    let name := fun (f : String) (id' : String) => f.replace "/" "__" ++ "__" ++ id'
    if j.t == "Header" && y.ident != "" then return node j.t [x,y.withId (name file y.ident),z]
    if j.t == "Link" then
      let url := (z.idx 0).s
      let (path,id') := splitOnce "#" url
      if (path == "" || o.files.contains path) && url.contains '#' then
        return node j.t [x,y,.arr [.str ("#" ++ name (if path == "" then file else path) id'),z.idx 1]]
  return j

structure Visit where
  index : Nat := 1
  refs : List J := []
  citations : List String := []
  warnings : List String := []

def walk (o : Opt) (file : String) : Nat → J → StateM Visit J
  | 0,j => pure j
  | depth+1,j => do
    let go := walk o file depth
    match j with
    | .arr xs => return .arr (← xs.mapM go)
    | .obj fields =>
      if j.t == "Math" && (Template.html o || o.writer == "plain") &&
         !["mathjax","mathml","webtex","katex","gladtex"].any o.has && Html.mathFallback (j.arg 1).s then
        modify fun v => {v with warnings := v.warnings ++ ["[WARNING] Could not convert TeX math " ++ (j.arg 1).s ++ ", rendering as TeX\n"]}
      if j.t == "Cite" && o.flag "citeproc" then
        let ids := (j.arg 0).list.map (fun x => (x.get "citationId").s)
        let lookup := fun (refs : List J) (id' : String) => refs.find? (fun x => (x.get "id").s == id')
        let refs := (← get).refs
        let citations := (j.arg 0).list
        let resolved := citations.filterMap fun c =>
          (lookup refs (c.get "citationId").s).map (Biblio.inlineCite · c)
        modify fun v => {v with citations := v.citations ++ ids}
        if resolved.length == ids.length then
          let label := String.intercalate "; " resolved
          let author := (((j.arg 0).idx 0).get "citationMode").t == "AuthorInText"
          return node "Cite" [j.arg 0,.arr (Biblio.txt (if author then label else "(" ++ label ++ ")"))]
        for cite in ids do
          if (lookup refs cite).isSome then continue
          modify fun v => {v with warnings := v.warnings ++ ["[WARNING] Citeproc: citation " ++ cite ++ " not found\n"]}
        let xs := ((j.arg 0).list.map fun cite =>
          let pre := (cite.get "citationPrefix").list
          pre ++ (if pre.isEmpty then [] else [tag "Space"]) ++ [node "Strong" [str ((cite.get "citationId").s ++ "?")]]).intersperse [str ";",tag "Space"]
        return node "Cite" [j.arg 0,.arr ([str "("] ++ xs.flatten ++ [str ")"])]
      if j.t == "CodeBlock" && Template.html o && !o.flag "no-highlight" &&
         !["none","idiomatic"].contains (o.get "syntax-highlighting") then
        if let some s := Highlight.render o (← get).index (j.arg 0) (j.arg 1).s then
          if (j.arg 0).ident == "" then modify fun v => {v with index := v.index+1}
          return node "RawBlock" [.str "html",.str s]
      if j.t == "CodeBlock" && Template.tex o && !o.flag "no-highlight" && !o.flag "listings" &&
         !["none","idiomatic"].contains (o.get "syntax-highlighting") then
        if let some s := Highlight.latex (j.arg 0) (j.arg 1).s then return node "RawBlock" [.str "latex",.str s]
      let fs ← fields.mapM fun (k,v) => do return (k,← go v)
      return revise o file (.obj fs)
    | _ => return j

def readAll (o : Opt) (files : KV) (refs : List J) : Check Doc := do
  let names := Driver.inputNames o
  let multiple := names.length > 1 && (o.flag "file-scope" || o.reader == "json")
  let input := fun f => (files.lookup f).getD ""
  let sources := if multiple then names.map fun f => (f,input f)
    else [("",String.intercalate "\n\n" (names.map input))]
  let mut doc : Doc := {}
  let mut state : Visit := {refs}
  for (file,s) in sources do
    let next ← parseDoc o s
    let (j,st) := (walk o file 512 (.arr next.blocks)).run state
    state := st
    doc := {blocks := doc.blocks ++ j.list, metadata := Metadata.merge next.metadata doc.metadata,
            warnings := doc.warnings ++ Messages.positions o s next.warnings}
  let warnings := if o.flag "citeproc" then state.warnings.eraseDups.mergeSort (· <= ·) else state.warnings
  let nocite := stringify (doc.get "nocite")
  let ids := if nocite.contains "@*" || (o.vals "metadata").any (·.contains "@*") then ["*"] else state.citations
  let endRefs := if o.flag "citeproc" && stringify (doc.get "suppress-bibliography") != "true" then Biblio.bibliography refs ids else []
  return {doc with warnings := doc.warnings ++ warnings, blocks := doc.blocks ++ endRefs}

def asciiNames := words "nbsp iexcl cent pound curren yen brvbar sect uml copy ordf laquo not shy reg macr deg plusmn sup2 sup3 acute micro para middot cedil sup1 ordm raquo frac14 frac12 frac34 iquest Agrave Aacute Acirc Atilde Auml Aring AElig Ccedil Egrave Eacute Ecirc Euml Igrave Iacute Icirc Iuml ETH Ntilde Ograve Oacute Ocirc Otilde Ouml times Oslash Ugrave Uacute Ucirc Uuml Yacute THORN szlig agrave aacute acirc atilde auml aring aelig ccedil egrave eacute ecirc euml igrave iacute icirc iuml eth ntilde ograve oacute ocirc otilde ouml divide oslash ugrave uacute ucirc uuml yacute thorn yuml"
def asciiChar (o : Opt) (c : Char) : String := Id.run do
  let n := c.toNat
  if Template.html o then return "&#x" ++ Wire.hex n ++ ";"
  let k := if n >= 160 && n < 256 then asciiNames[n-160]?.getD "" else
    match c with
    | '–' => "ndash" | '—' => "mdash" | '…' => "mldr"
    | '“' => "ldquo" | '”' => "rdquo" | '‘' => "lsquo" | '’' => "rsquo"
    | '€' => "euro" | '™' => "trade" | 'π' => "pi" | 'α' => "alpha" | 'β' => "beta"
    | _ => ""
  if Template.tex o then
    for (ending,cmd) in [("acute","'"),("grave","\x60"),("uml","\""),("circ","^"),("tilde","~"),("cedil","c")] do
      if k.endsWith ending then return "\\" ++ cmd ++ "{" ++ take 1 k ++ "}"
    return String.singleton c
  return "&" ++ (if k == "" then "#" ++ toString n else k) ++ ";"

def outputText (o : Opt) (s : String) :=
  let s := if o.flag "ascii" && (Template.html o || Template.textWriter o || Template.tex o)
    then s.foldl (fun a c => if c.toNat < 128 then a.push c else a ++ asciiChar o c) ""
    else s
  if o.get "eol" == "crlf" then (s.replace "\r\n" "\n").replace "\n" "\r\n" else s

def pdfError (o : Opt) : Result := Id.run do
  let engine := match o.writer with
    | "latex" | "beamer" | "pdf" => "pdflatex"
    | "html" | "html5" | "html4" => "weasyprint"
    | "ms" => "pdfroff"
    | "context" | "typst" => o.writer
    | _ => ""
  if engine == "" then return fail 4 ("cannot produce pdf output from " ++ o.writer)
  let name := o.get "pdf-engine" engine
  if o.writer != "pdf" && (engine == "pdflatex") != (name.contains "tex" || name == "tectonic") then
    return fail 4 ("pdf-engine " ++ name ++ " is not compatible with output format " ++ o.writer)
  return fail 47 (name ++ " not found. Please select a different --pdf-engine or install " ++ name)

def configure (o : Opt) : Opt := Id.run do
  let mut opts := o.opts.filter (·.1 != "base-header-level")
  for (k,url) in [("webtex","https://latex.codecogs.com/png.latex?"),("mathjax","https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-chtml-full.js"),("katex","https://cdn.jsdelivr.net/npm/katex@0.16.22/dist/")] do
    if o.has k && o.get k == "" then opts := opts ++ [(k,url)]
  return {o with opts}

def convert : Driver.Converter := fun parsed files => do
  let o := configure parsed
  if o.writer == "pdf" || (o.get "output").toLower.endsWith ".pdf" then throw (pdfError o)
  if let some f := (o.vals "filter").head? then
    throw (fail 83 ("Error running filter " ++ f ++ ":\nCould not find executable " ++ f))
  if ["docx","epub","epub2","epub3","pptx","odt","chunkedhtml"].contains o.writer then
    throw (fail 22 ("Archive output is not implemented for " ++ o.writer))
  let sources := if ["biblatex","bibtex","csljson"].contains o.reader then Driver.inputNames o else o.vals "bibliography"
  let refs := sources.flatMap fun f => Biblio.loadRefs ((files.lookup f).getD "")
  let doc ← readAll o files refs
  let mut d ← Metadata.command o files (Metadata.shift o doc)
  for key in ["bibliography","csl","citation-abbreviations"] do
    let vals := (o.vals key).map fun f => tag "MetaString" (.str f)
    if let v::rest := vals then
      d := {d with metadata := Metadata.set d.metadata key (if rest.isEmpty then v else node "MetaList" vals)}
  for path in o.vals "lua-filter" do
    d ← (Filters.filterDoc o ((files.lookup path).getD "") d).mapError (fun e => fail 83 ("Error running filter " ++ path ++ ":\n" ++ e))
  let body := if Template.html o then Html.write o d
    else if Template.textWriter o then Text.write o d
    else if o.writer == "ipynb" then Notebook.write o d
    else if o.writer == "csljson" then Biblio.pretty 128 0 (.arr refs)
    else if o.writer == "native" then Native.write o d
    else if o.writer == "json" then Wire.encode (Wire.docValue d)
    else if ["xml","docbook","docbook4","docbook5","typst","rtf","textile","texinfo"].contains o.writer ||
         o.writer.startsWith "bbcode" || o.writer.startsWith "jats" then Extra.write o d
    else Write.write o d
  let result := Template.finish o d files body
  return {out := outputText o result,err := String.join d.warnings}

end Quill.Convert
