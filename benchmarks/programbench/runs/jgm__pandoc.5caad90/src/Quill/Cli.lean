import Quill.Types
import Quill.Wire
import Quill.Catalog
namespace Quill.Cli
open Quill.Types Quill.Catalog

structure Result where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  logData : String := "[]"
  deriving Inhabited

def fail (n : UInt32) (msg : String) : Result := { code := n, err := msg ++ "\n" }
abbrev Check := Except Result
def stop {α} (s : String) : Check α := .error { out := s }

-- Canonical name, argument syntax and all spellings, in usage order.
def syntaxTable : List (String × String × List String) := [
  ("from", "=FORMAT", ["--from","--read","-f","-r"]),
  ("to", "=FORMAT", ["--to","--write","-t","-w"]),
  ("output", "=FILE", ["--output","-o"]),
  ("data-dir", "=DIRECTORY", ["--data-dir"]),
  ("metadata", "=KEY[:VALUE]", ["--metadata","-M"]),
  ("metadata-file", "=FILE", ["--metadata-file"]),
  ("defaults", "=FILE", ["--defaults","-d"]),
  ("file-scope", "[=true|false]", ["--file-scope"]),
  ("sandbox", "[=true|false]", ["--sandbox"]),
  ("standalone", "[=true|false]", ["--standalone","-s"]),
  ("template", "=FILE", ["--template"]),
  ("variable", "=KEY[:VALUE]", ["--variable","-V"]),
  ("variable-json", "=KEY[:JSON]", ["--variable-json"]),
  ("wrap", "=auto|none|preserve", ["--wrap"]),
  ("ascii", "[=true|false]", ["--ascii"]),
  ("toc", "[=true|false]", ["--toc","--table-of-contents"]),
  ("toc-depth", "=NUMBER", ["--toc-depth"]),
  ("lof", "[=true|false]", ["--lof","--list-of-figures"]),
  ("lot", "[=true|false]", ["--lot","--list-of-tables"]),
  ("number-sections", "[=true|false]", ["--number-sections","-N"]),
  ("number-offset", "=NUMBERS", ["--number-offset"]),
  ("top-level-division", "=section|chapter|part", ["--top-level-division"]),
  ("extract-media", "=PATH", ["--extract-media"]),
  ("resource-path", "=SEARCHPATH", ["--resource-path"]),
  ("include-in-header", "=FILE", ["--include-in-header","-H"]),
  ("include-before-body", "=FILE", ["--include-before-body","-B"]),
  ("include-after-body", "=FILE", ["--include-after-body","-A"]),
  ("no-highlight", "", ["--no-highlight"]),
  ("highlight-style", "=STYLE|FILE", ["--highlight-style"]),
  ("syntax-definition", "=FILE", ["--syntax-definition"]),
  ("syntax-highlighting", "=none|default|idiomatic|<stylename>|<themepath>", ["--syntax-highlighting"]),
  ("dpi", "=NUMBER", ["--dpi"]),
  ("eol", "=crlf|lf|native", ["--eol"]),
  ("columns", "=NUMBER", ["--columns"]),
  ("preserve-tabs", "[=true|false]", ["--preserve-tabs","-p"]),
  ("tab-stop", "=NUMBER", ["--tab-stop"]),
  ("pdf-engine", "=PROGRAM", ["--pdf-engine"]),
  ("pdf-engine-opt", "=STRING", ["--pdf-engine-opt"]),
  ("reference-doc", "=FILE", ["--reference-doc"]),
  ("self-contained", "[=true|false]", ["--self-contained"]),
  ("embed-resources", "[=true|false]", ["--embed-resources"]),
  ("link-images", "[=true|false]", ["--link-images"]),
  ("request-header", "=NAME:VALUE", ["--request-header"]),
  ("no-check-certificate", "[=true|false]", ["--no-check-certificate"]),
  ("abbreviations", "=FILE", ["--abbreviations"]),
  ("indented-code-classes", "=STRING", ["--indented-code-classes"]),
  ("default-image-extension", "=extension", ["--default-image-extension"]),
  ("filter", "=PROGRAM", ["--filter","-F"]),
  ("lua-filter", "=SCRIPTPATH", ["--lua-filter","-L"]),
  ("shift-heading-level-by", "=NUMBER", ["--shift-heading-level-by"]),
  ("base-header-level", "=NUMBER", ["--base-header-level"]),
  ("track-changes", "=accept|reject|all", ["--track-changes"]),
  ("strip-comments", "[=true|false]", ["--strip-comments"]),
  ("reference-links", "[=true|false]", ["--reference-links"]),
  ("reference-location", "=block|section|document", ["--reference-location"]),
  ("figure-caption-position", "=above|below", ["--figure-caption-position"]),
  ("table-caption-position", "=above|below", ["--table-caption-position"]),
  ("markdown-headings", "=setext|atx", ["--markdown-headings"]),
  ("list-tables", "[=true|false]", ["--list-tables"]),
  ("listings", "[=true|false]", ["--listings"]),
  ("incremental", "[=true|false]", ["--incremental","-i"]),
  ("slide-level", "=NUMBER", ["--slide-level"]),
  ("section-divs", "[=true|false]", ["--section-divs"]),
  ("html-q-tags", "[=true|false]", ["--html-q-tags"]),
  ("email-obfuscation", "=none|javascript|references", ["--email-obfuscation"]),
  ("id-prefix", "=STRING", ["--id-prefix"]),
  ("title-prefix", "=STRING", ["--title-prefix","-T"]),
  ("css", "=URL", ["--css","-c"]),
  ("epub-subdirectory", "=DIRNAME", ["--epub-subdirectory"]),
  ("epub-cover-image", "=FILE", ["--epub-cover-image"]),
  ("epub-title-page", "[=true|false]", ["--epub-title-page"]),
  ("epub-metadata", "=FILE", ["--epub-metadata"]),
  ("epub-embed-font", "=FILE", ["--epub-embed-font"]),
  ("split-level", "=NUMBER", ["--split-level"]),
  ("chunk-template", "=PATHTEMPLATE", ["--chunk-template"]),
  ("epub-chapter-level", "=NUMBER", ["--epub-chapter-level"]),
  ("ipynb-output", "=all|none|best", ["--ipynb-output"]),
  ("citeproc", "", ["--citeproc","-C"]),
  ("bibliography", "=FILE", ["--bibliography"]),
  ("csl", "=FILE", ["--csl"]),
  ("citation-abbreviations", "=FILE", ["--citation-abbreviations"]),
  ("natbib", "", ["--natbib"]),
  ("biblatex", "", ["--biblatex"]),
  ("mathml", "", ["--mathml"]),
  ("webtex", "[=URL]", ["--webtex"]),
  ("mathjax", "[=URL]", ["--mathjax"]),
  ("katex", "[=URL]", ["--katex"]),
  ("gladtex", "", ["--gladtex"]),
  ("trace", "[=true|false]", ["--trace"]),
  ("dump-args", "[=true|false]", ["--dump-args"]),
  ("ignore-args", "[=true|false]", ["--ignore-args"]),
  ("verbose", "", ["--verbose"]),
  ("quiet", "", ["--quiet"]),
  ("fail-if-warnings", "[=true|false]", ["--fail-if-warnings"]),
  ("log", "=FILE", ["--log"]),
  ("bash-completion", "", ["--bash-completion"]),
  ("list-input-formats", "", ["--list-input-formats"]),
  ("list-output-formats", "", ["--list-output-formats"]),
  ("list-extensions", "[=FORMAT]", ["--list-extensions"]),
  ("list-highlight-languages", "", ["--list-highlight-languages"]),
  ("list-highlight-styles", "", ["--list-highlight-styles"]),
  ("print-default-template", "=FORMAT", ["--print-default-template","-D"]),
  ("print-default-data-file", "=FILE", ["--print-default-data-file"]),
  ("print-highlight-style", "=STYLE|FILE", ["--print-highlight-style"]),
  ("version", "", ["--version","-v"]),
  ("help", "", ["--help","-h"])]

def extensionList (fmt : String) : String :=
  (resources.lookup ("ext-" ++ fmt)).getD "-east_asian_line_breaks\n"

def template (fmt : String) :=
  let k := if fmt.startsWith "markdown" || fmt == "commonmark_x" then "markdown" else fmt
  resource ("template-" ++ k)

def dataFile (path : String) :=
  if path.startsWith "templates/default." then template (drop 18 path)
  else if path.startsWith "templates/" || ["abbreviations","default.csl"].contains path then
    resource path
  else ""

def unknown (a : String) : String :=
  match a with
  | "--latex-engine" => "--latex-engine has been removed.  Use --pdf-engine instead."
  | "--normalize" => "--normalize has been removed.  Normalization is now automatic."
  | "--chapters" => "--chapters has been removed. Use --top-level-division=chapter instead."
  | "--parse-raw" | "-R" => "--parse-raw/-R has been removed. Use +raw_html or +raw_tex extension.\n"
  | "--no-wrap" => "--no-wrap has been removed.  Use --wrap=none instead."
  | "--smart" | "-S" => "--smart/-S has been removed.  Use +smart or -smart extension instead.\nFor example: pandoc -f markdown+smart -t markdown-smart."
  | _ => "Unknown option " ++ a ++ "."

def cliTokens : Nat → List String → Opt → List String → Opt × List String
  | 0, _, o, es | _, [], o, es => (o,es)
  | n+1, a::args, o, es =>
    if a == "--" then ({o with files := o.files ++ args},es)
    else if !a.startsWith "-" || a == "-" then
      cliTokens n args {o with files := o.files ++ [a]} es
    else
      let long := a.startsWith "--"
      let (name,s) := if long then splitOnce "=" a else (take 2 a,drop 2 a)
      let provided := if long then a.contains '=' else s != ""
      let matches' := syntaxTable.filter fun (_,_,ns) => ns.any (·.startsWith name)
      let exact := matches'.find? fun (_,_,ns) => ns.contains name
      let spec := if matches'.length == 1 then matches'.head? else exact
      match spec with
      | none =>
        let desc := if name == "--ver" then "option `--ver' is ambiguous; could be one of:\n      --verbose  \n  -v  --version  " else unknown name
        cliTokens n args o (es ++ [desc])
      | some (k,hint,ns) =>
        let required := hint.startsWith "="
        let rest := if !long && provided && !required && s != "true" && s != "false" then ("-" ++ s) :: args else args
        if required && !provided && args.isEmpty then
          (o, es ++ ["option `" ++ name ++ "' requires an argument " ++ drop 1 hint])
        else if long && provided && hint.isEmpty then
          cliTokens n rest o (es ++ ["option `" ++ name ++ "' doesn't allow an argument"])
        else
          let v := if required then (if provided then s else args.headD "")
            else if provided && (long || s == "true" || s == "false") then s
            else if k == "list-extensions" then "markdown"
            else if hint == "[=URL]" then "" else "true"
          let more := if required && !provided then rest.drop 1 else rest
          let k' := if hint == "[=true|false]" && v != "true" && v != "false"
            then "invalid:" ++ String.intercalate "/" ns else k
          cliTokens n more {o with opts := o.opts ++ [(k',v)]} es

def parse (args : List String) :=
  cliTokens (1 + args.foldl (fun n a => n + a.length + 1) 0) args {} []

def deprecate (k : String) : String :=
  let msg := match k with
    | "base-header-level" => "--base-header-level. Use --shift-heading-level-by instead."
    | "no-highlight" => "--no-highlight. Use --syntax-highlighting=none instead."
    | "highlight-style" => "--highlight-style. Use --syntax-highlighting instead."
    | "self-contained" => "--self-contained. use --embed-resources --standalone"
    | "epub-chapter-level" => "--epub-chapter-level. use --split-level"
    | "listings" => "--listings. Use --syntax-highlighting=idiomatic instead."
    | "asciidoctor" => "asciidoctor. use asciidoc instead"
    | "markdown_github" => "markdown_github. Use gfm instead."
    | _ => ""
  if msg == "" then "" else "[WARNING] Deprecated: " ++ msg ++ "\n"

def engines := words "weasyprint wkhtmltopdf pagedjs-cli prince pdflatex lualatex xelatex latexmk tectonic pdflatex-dev lualatex-dev groff pdfroff typst context"
def validate (k v : String) : String := Id.run do
  let n := v.toNat?.getD 999999
  let msg := "Argument of --" ++ k ++ " must be "
  if k == "variable-json" then
    let key := v.toList.takeWhile fun c => c != ':' && c != '='
    if key.length < v.length then
      let arg := drop (key.length+1) v
      if let .error msg := Wire.json arg then return "Could not parse '" ++ arg ++ "' as JSON:\n" ++ msg
  if k.startsWith "invalid:" then return "Argument of " ++ drop 8 k ++ " must be either true or false"
  if ["tab-stop","dpi","columns"].contains k && (v.toNat?.getD 0 == 0) then return msg ++ "a number greater than 0"
  if k == "toc-depth" && (n < 1 || n > 6) then return msg ++ "a number 1-6"
  if k == "slide-level" && n > 6 then return msg ++ "a number between 0 and 6"
  if k == "split-level" && (n < 1 || n > 6) then return msg ++ "a number between 1 and 6"
  if k == "base-header-level" && (n < 1 || n > 5) then return msg ++ "1-5"
  if k == "shift-heading-level-by" && v.toInt?.isNone then return msg ++ "an integer"
  if k == "number-offset" && (v.splitOn ",").any (·.toInt?.isNone) then return "could not parse argument of --number-offset"
  if k == "pdf-engine" && !engines.contains ((v.splitOn "/").getLast?.getD "") then
    return msg ++ "one of\n\t" ++ String.intercalate "\n\t" engines ++ "\n"
  if ["highlight-style","syntax-highlighting","print-highlight-style"].contains k &&
      !(words (resource "list-highlight-styles")).contains v &&
      !["none","default","idiomatic"].contains v && !v.endsWith ".theme" then return "Unknown highlight-style " ++ v
  let choices := match k with
    | "wrap" => "auto, none, or preserve"
    | "eol" => "crlf, lf, or native"
    | "markdown-headings" => "setext or atx"
    | "email-obfuscation" => "references, javascript, or none"
    | "ipynb-output" => "all, none, or best"
    | "track-changes" => "accept, reject, or all"
    | "table-caption-position" | "figure-caption-position" => "above or below"
    | "reference-location" => "block, section, or document"
    | "top-level-division" => "section,  chapter, part, or default"
    | _ => ""
  if choices != "" && !(words (choices.replace "," "")).contains v then
    return (if k == "wrap" then "--wrap must be " else msg.replace "level-division" "level division") ++ choices
  return ""

def action (k v : String) : Check Unit := do
  if ["version","help","list-input-formats","list-output-formats","bash-completion","list-highlight-styles","list-highlight-languages"].contains k then
    stop (resource k)
  if k == "list-extensions" then
    if v == "pdf" || !(readers ++ writers).contains v then throw (fail 6 (v ++ " is not a recognized reader or writer format"))
    stop (extensionList v)
  if k == "print-default-data-file" || k == "print-default-template" then
    let path := if k == "print-default-template" then "templates/default." ++ v else v
    let val := dataFile path
    if val == "" then throw (fail 97 ("Could not find data file " ++ path))
    stop val
  if k == "print-highlight-style" then stop (resource ("theme-" ++ v))

def suffixOf (s : String) : String :=
  let base := (s.splitOn "/").getLast?.getD ""
  if base.contains '.' then "." ++ ((base.splitOn ".").getLast?.getD "") else ""

def infer (ext : String) (input : Bool) : String :=
  match ext.toLower with
  | ".txt" | ".text" | ".md" | ".markdown" | ".mdown" | ".mkd" | ".mdwn" | ".mdtxt" => "markdown"
  | ".htm" | ".xhtml" | ".html" => "html"
  | ".tex" | ".ltx" | ".latex" => "latex"
  | ".adoc" | ".asciidoc" => "asciidoc"
  | ".bib" => "biblatex"
  | ".typ" => "typst"
  | ".wiki" => "mediawiki"
  | ".1" | ".2" | ".3" | ".4" | ".5" | ".6" | ".7" | ".8" | ".9" => "man"
  | ".xml" => "docbook"
  | e =>
    let f := drop 1 e
    if (if input then readers else writers).contains f then f else ""

def guess (o : Opt) (input : Bool) : String × String := Id.run do
  let given := o.get (if input then "from" else "to")
  if given != "" then return (given,"")
  let fs := if input then o.files else [o.get "output" "-"]
  let exts := ((fs.filter (· != "-")).map suffixOf).eraseDups
  let fallback := if input then "markdown" else "html"
  if exts.isEmpty then return (fallback,"")
  for e in exts do
    let f := infer e input
    if f != "" then return (f,"")
  return (fallback, "[WARNING] Could not deduce format from file extension " ++ String.intercalate " or " exts ++ "\n  Defaulting to " ++ fallback ++ "\n")

def format (spec : String) (input : Bool) : Check (String × List String) := do
  let parts := (spec.toLower.replace "-" "+-").splitOn "+"
  let f := parts.headD ""
  if !(if input then readers else writers).contains f then
    let more := match input,f with
      | true,"pdf" => "\nPandoc can convert to PDF, but not from PDF."
      | true,"doc" => "\nPandoc can convert from DOCX, but not from DOC.\nTry using Word to save your DOC file as DOCX, and convert that with pandoc."
      | false,"doc" => "\nPandoc can convert to DOCX, but not to DOC."
      | _,_ => ""
    throw (fail (if input then 21 else 22) ("Unknown " ++ (if input then "input" else "output") ++ " format " ++ f ++ more))
  let supported := words (extensionList f)
  let mut enabled := (supported.filter (·.startsWith "+")).map (drop 1)
  for x in parts.drop 1 do
    let del := x.startsWith "-"
    let k := if del then drop 1 x else x
    if !(supported.map (drop 1)).contains k then
      throw (fail 23 ("The extension " ++ k ++ " is not supported for " ++ f ++ ".\nUse --list-extensions=" ++ f ++ " to list supported extensions."))
    enabled := if del then enabled.filter (· != k) else k :: enabled
  return (f,enabled)

def prepare (raw : Opt) (errors : List String) : Check (Opt × String) := do
  if raw.has "version" then stop (resource "version")
  if errors != [] then throw (fail 6 (String.intercalate "\n" errors ++ "\nTry executable --help for more information."))
  let mut w := ""
  let mut o := raw
  for (k,v) in raw.opts do
    w := w ++ deprecate k
    let msg := validate k v
    if msg != "" then throw (fail 6 (w ++ msg))
    action k v
    if k == "base-header-level" then o := {o with opts := o.opts ++ [("shift-heading-level-by",toString (v.toNat?.getD 1 - 1))]}
    if k == "number-offset" then o := {o with opts := o.opts ++ [("number-sections","true")]}
  if o.flag "dump-args" then stop (o.get "output" "-" ++ "\n" ++ String.intercalate "\n" (if o.files.isEmpty then ["-"] else o.files) ++ "\n")
  if o.flag "ignore-args" then o := {o with files := []}
  let (r,rw) := guess o true
  let (t,tw) := guess o false
  let (reader,readerExt) ← format r true
  let (writer,writerExt) ← format t false
  let standalone := o.flag "standalone" || o.flag "self-contained" ||
    ["template","include-before-body","include-after-body","include-in-header","title-prefix"].any o.has
  if !o.flag "quiet" then w := w ++ rw ++ tw ++ deprecate reader ++ deprecate writer
  return ({o with reader, writer, readerExt, writerExt, standalone, wrap := o.get "wrap" "auto", columns := (o.get "columns").toNat?.getD 72},w)

end Quill.Cli
