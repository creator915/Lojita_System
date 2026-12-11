import Ty.Types
import Ty.Serialize
import Ty.Document
import Ty.Meta
import Ty.Render
import Ty.Formats
import Ty.Eval
import Ty.Builtins
import Ty.Markup
namespace Ty.Commands
open Ty.Types
open Ty.Serialize
open Ty.Document
open Ty.Meta
open Ty.Render

def isBuild (c : Config) := c.cmd == "compile" || c.cmd == "watch"

def formatName (c : Config) :=
  let path := c.pos[1]?.getD "-"
  if !isBuild c then c.get "target" "paged" else
  c.get "format" (if path == "-" then "pdf"
    else if path.contains '.' then ((path.splitOn ".").getLast?.getD "").toLower else "")

def outputPath (c : Config) :=
  let path := inputName c
  let stem := if ((path.splitOn "/").getLast?.getD "").contains '.' then
    String.intercalate "." (path.splitOn ".").dropLast else path
  c.pos[1]?.getD (stem ++ "." ++ formatName c)

def checkOptions (c : Config) : Option Output := Id.run do
  if !isBuild c then return none
  let out := outputPath c
  if !["pdf","html","svg","png"].contains (formatName c) then
    return some (err ("could not infer output format for path " ++ out ++ ".\nconsider providing the format manually with \x60--format/-f\x60"))
  if out == "-" && c.cmd == "watch" then return some (err "cannot write document to stdout in watch mode")
  if out == "-" && c.get "deps" == "-" then return some (err "cannot write both output and dependencies to stdout")
  let stds := (c.all "pdf-standard").eraseDups
  let versions := stds.filter (·.contains '.')
  let misc := stds.filter (!·.contains '.')
  if let v :: v' :: _ := versions then
    return some (err ("PDF cannot conform to PDF " ++ v ++ " and PDF " ++ v' ++ " at the same time"))
  if misc.length > 1 then return some (err "Typst currently only supports one PDF substandard at a time")
  if let [kind] := misc then
    let req := if kind.startsWith "a-4" then "2.0" else if kind.startsWith "a-1" then "1.4" else "1.7"
    if let some v := versions.head? then
      if v != req && !(kind == "ua-1" && v.startsWith "1.") then return some (err ("PDF " ++ v ++ " is not compatible with PDF/" ++ kind.capitalize.replace "Ua" "UA"))
    if kind == "ua-1" && (c.has "no-pdf-tags" || c.has "pages") then
      return some (err ("cannot disable PDF tags when exporting a PDF/UA-1 document" ++
        (if c.has "pages" then "\nhint: using --pages implies --no-pdf-tags" else "")))
  return none

def outputFile (o : Output) (path data : String) : Output :=
  if path == "-" then {o with out := data} else {o with files := o.files ++ [(path,data)]}

def pageIn (ranges : List String) (n : Nat) : Bool :=
  ranges.isEmpty || ranges.any fun r =>
    match r.splitOn "-" with
    | [s,e] => s.toNat?.getD 1 ≤ n && n ≤ e.toNat?.getD n
    | _ => r.toNat? == some n

def numberPath (s : String) (page count : Nat) :=
  let num := toString page
  let total := toString count
  let padded := repeatStr (total.length - num.length) "0" ++ num
  ((s.replace "{p}" num).replace "{0p}" padded).replace "{t}" total

def depsOutput (c : Config) (inputs : List String) (o : Output) : Output := Id.run do
  if !c.has "deps" then return o
  let outputs := o.files.map Prod.fst
  let esc := fun (s : String) => (s.replace "$" "$$").replace " " "\\ "
  let deps := match c.get "deps-format" with
    | "zero" => String.join (inputs.map (· ++ "\x00"))
    | "make" =>
      if outputs.isEmpty then "" else String.intercalate " " (outputs.map esc) ++ ": " ++ String.intercalate " " (inputs.map esc) ++ "\n"
    | _ => json false (.dict [("inputs",.arr (inputs.map Val.str)),
        ("outputs",if o.code != 0 then .nil else .arr (outputs.map Val.str))])
  return outputFile o (c.get "deps") deps

def warningHTML := "html export is under active development and incomplete\n = hint: its behaviour may change at any time\n = hint: do not rely on this feature for production use cases\n = hint: see https://github.com/typst/typst/issues/5512 for more information"
def errorHTML := "html export is only available when \x60--features html\x60 is passed\n = hint: html export is under active development and incomplete\n = hint: see https://github.com/typst/typst/issues/5512 for more information"
def warningPages := "using --pages implies --no-pdf-tags\n = hint: the resulting PDF will be inaccessible\n = hint: add --no-pdf-tags to silence this warning"

def warningQuery (c : Config) :=
  let field := c.get "field"
  let suffix := if c.has "one" then ".first()" ++ (if field.isEmpty then "" else "." ++ field)
                else if field.isEmpty then "" else ".map(it => it." ++ field ++ ")"
  let file := if inputName c == "-" then "" else " --in " ++ inputName c
  "the \x60typst query\x60 subcommand is deprecated\n = hint: use \x60typst eval 'query(" ++
    c.pos[1]?.getD "" ++ ")" ++ suffix ++ "'" ++ file ++ "\x60 instead"

def doQuery (ctx : Context) (warnings : String) : Output := Id.run do
  let c := ctx.cfg
  match Ty.Eval.run ctx [] (c.pos[1]?.getD "") with
  | .error e => return err ("failed to evaluate selector: " ++ (e.splitOn "\n").headD "")
  | .ok sel =>
    if !["label","function","location","selector"].contains sel.kind then
      return err ("expected label, function, location, or selector, found " ++ kindName sel)
    match Ty.Builtins.query ctx sel with
    | .error e => return err e
    | .ok v =>
      let xs := v.list
      if c.has "one" && xs.length != 1 then return err ("expected exactly one element, found " ++ toString xs.length)
      let vs := if c.has "field" then xs.filterMap (fun x => x.fields.lookup (c.get "field")) else xs
      if c.has "one" && vs.isEmpty then return err "no such field found for element"
      return {out := serialize c (if c.has "one" then vs.headD .nil else .arr vs), err := warnings}

def build (c : Config) (source : String) (ev : Reader) (pieces : List String) : Output := Id.run do
  let fmt := formatName c
  let path := outputPath c
  if fmt == "html" then return outputFile {} path (Ty.Markup.html source ev)
  let selected := pieces.zipIdx.filter fun (_,i) => pageIn (c.all "pages") (i+1)
  if fmt == "pdf" then
    if (c.all "pdf-standard").contains "ua-1" && !source.contains "title:" then
      return {code := 1, err := basic c "PDF/UA-1 error: missing document title\n = hint: set the title with \x60set document(title: [...])\x60"}
    let pages := selected.map (fun x => layout ev source x.1)
    return outputFile {} path (paper pages (c.get "pdf-standard" "1.7"))
  if selected.length > 1 then
    if path == "-" then return {code := 1, err := basic c "cannot export multiple images to stdout"}
    if !path.contains "{p}" && !path.contains "{0p}" then
      return {code := 1, err := basic c "cannot export multiple images without a page number template ({p}, {0p}) in the output path"}
  let mut o : Output := {}
  for (body,i) in selected do
    let p := layout ev source body
    let data := if fmt == "svg" then svg p else raster p (c.get "ppi" "144")
    o := outputFile o (numberPath path (i+1) pieces.length) data
  return o

def deprecations (c : Config) (code : String) : String := Id.run do
  let mut warnings := ""
  for name in ["json","toml","yaml","xml","csv","cbor"] do
    if code.contains (name ++ ".decode(") then
      let msg := "`" ++ name ++ ".decode` is deprecated, directly pass bytes to `" ++ name ++ "` instead\n = hint: it will be removed in Typst 0.15.0"
      warnings := warnings ++ basic c msg true
  return warnings

def htmlWarnings (c : Config) (source : String) : String := Id.run do
  let mut w := ""
  for row in source.splitOn "\n", i in [:source.length+1] do
    if row.contains "#set page(" then
      let start := offset row "set page("
      let code := readCode (row.drop start).toString
      w := w ++ locateErr c (inputName c) row (i+1) start code.length "page set rule was ignored during HTML export" true
    if row.contains "#pagebreak()" then
      w := w ++ locateErr c (inputName c) row (i+1) (offset row "pagebreak()") 11 "pagebreak was ignored during HTML export" true
  return w

def process (c : Config) (files : Pairs) (rootOK isDir : Bool) : Output := Id.run do
  if !isBuild c && c.cmd != "eval" && c.cmd != "query" then return dispatch c
  if let some o := checkOptions c then return o
  let path := inputName c
  if path != "" && (files.lookup path).isNone && !isDir then
    return err ("input file not found (searched at " ++ path ++ ")")
  if !rootOK then return err ("root directory not found (searched at " ++ c.get "root" ++ ")")
  if isDir then return {code := 1, err := basic c "failed to load file (is a directory)"}
  let root := norm (c.get "root")
  if !root.isEmpty && path != "-" && path != "" && !((norm path).startsWith (root ++ "/")) && norm path != root then
    return err "source file must be contained in project root"
  let fmt := formatName c
  let html := fmt == "html"
  if html && !(c.all "features").contains "html" then
    return depsOutput c [] {code := 1, err := basic c errorHTML}
  let source := Ty.Formats.unbom ((files.lookup path).getD "")
  if source.startsWith "\x00InvalidUtf8\x00" then return {code := 1, err := basic c "file is not valid UTF-8"}
  let ctx : Context := {cfg := {c with cmd := "document",opts := ("in",path)::c.opts},files}
  let doc := prepare ctx path source
  let mut warnings := if c.cmd == "query" then basic c (warningQuery c) true else ""
  if html then warnings := warnings ++ basic c warningHTML true ++ htmlWarnings c source
  if fmt == "pdf" && c.has "pages" && !c.has "no-pdf-tags" then warnings := warnings ++ basic c warningPages true
  warnings := warnings ++ doc.warnings
  let deps := ((dependencies c path source).reverse ++ (files.map (fun x => displayPath x.1))).eraseDups
  if !doc.error.isEmpty then return depsOutput c deps {code := 1, err := doc.error ++ warnings}
  let ev := Ty.Eval.run ctx doc.env
  let pieces := doc.source.splitOn "#pagebreak()"
  if c.cmd == "query" || c.cmd == "eval" then
    let elems := Ty.Markup.document doc.source ev
    let runtime := {ctx with cfg := c, doc := elems, pageCount := pieces.length}
    if c.cmd == "query" then return doQuery runtime warnings
    warnings := warnings ++ deprecations c (c.pos.headD "")
    match Ty.Eval.run runtime [] (c.pos.headD "") with
    | .error e => return {err := basic c e ++ warnings}
    | .ok v => return {out := serialize c v, err := warnings}
  let o := build c doc.source ev pieces
  return depsOutput c deps {o with err := o.err ++ warnings}


end Ty.Commands
