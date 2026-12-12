import Ck.Base
import Ck.Catalog
namespace Ck.Format
open Ck.Base

def esc (s : String) : String :=
  ((((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "'" "&apos;").replace "\"" "&quot;"

def detailed (d : Diag) := if d.verbose.isEmpty then d.msg else d.verbose

def relative (o : Opts) (path : String) : String := Id.run do
  if !o.has "relative-paths" then return path
  let rp := o.val "relative-paths"
  for p in (if rp == "" then o.paths else rp.splitOn ";") do
    let pre := normalize p ++ "/"
    if path.startsWith pre then return skip path pre.length
  return path

def xmlError (o : Opts) (d : Diag) : String :=
  let attr := fun k v => Catalog.xmlAttr k (esc v)
  let attrs := attr "id" d.id ++ attr "severity" d.severity ++ attr "msg" d.msg ++
    attr "verbose" (detailed d) ++ (if d.cwe == 0 then "" else attr "cwe" (toString d.cwe)) ++
    attr "file0" (relative o d.file0)
  let loc := if d.file == "" then "" else
    "            <location" ++ attr "file" (relative o d.file) ++ attr "line" (toString d.line) ++
    attr "column" (toString d.col) ++ "/>\n"
  let loc := loc ++ String.join (d.related.reverse.map fun (t,info) =>
    "            <location" ++ attr "file" (relative o t.file) ++ attr "line" (toString t.line) ++
    attr "column" (toString t.col) ++ attr "info" info ++ "/>\n")
  let sym := if d.symbol == "" then "" else "            <symbol>" ++ esc d.symbol ++ "</symbol>\n"
  "        <error" ++ attrs ++
    (if (loc ++ sym).isEmpty then "/>\n" else ">\n" ++ loc ++ sym ++ "        </error>\n")

def version (o : Opts) : String :=
  if o.has "xml" || o.has "xml-version" then o.val "xml-version" "2"
  else match o.val "output-format" with
    | "xmlv3" => "3"
    | "xml" | "xmlv2" => "2"
    | _ => ""

def xml (o : Opts) (ds : List Diag) (checks : List String) (crit : String) : String :=
  let v := version o
  let more := if v != "3" then "" else
    "\n    <critical-errors" ++ (if crit == "" then "/>\n" else ">" ++ esc crit ++ "</critical-errors>\n") ++
    "    <checkers-report>\n" ++
    String.join (checks.map fun s => "        <checker id=\"" ++ esc s ++ "\"/>\n") ++
    "    </checkers-report>\n"
  Catalog.xmlHead v ++ "\n" ++ String.join (ds.map (xmlError o)) ++ "    </errors>\n" ++ more ++ "</results>\n"

def spaces (n : Nat) := String.ofList (List.replicate n ' ')

def sourceLine (fs : Files) (d : Diag) : String :=
  if d.file == "" then "" else
  let src := (lookup fs d.file).getD ""
  let line := if d.line == 0 then "" else ((src.splitOn "\n")[d.line-1]?.getD "").replace "\r" ""
  let margin := (line.toList.take (d.col - 1)).map fun c => if c == '\t' then '\t' else ' '
  line ++ "\n" ++ String.ofList margin ++ spaces (d.col - 1 - margin.length) ++ "^"

def stripInc (s : String) : String :=
  let parts := s.splitOn "{inconclusive:"
  parts.headD "" ++ String.join (parts.tail.map fun t => after t "}")

def textError (o : Opts) (fs : Files) (d : Diag) : String :=
  let file := if d.file == "" then "nofile" else relative o d.file
  let n := if d.id == "unmatchedSuppression" && d.line == 0 && d.file != "" then "-1" else toString d.line
  let col := toString d.col
  let msg := if o.has "verbose" then detailed d else d.msg
  let stack := if d.file == "" then "" else "[" ++ file ++ ":" ++ n ++ "]"
  let stack := String.join (d.related.map fun (t,_) =>
    "[" ++ relative o t.file ++ ":" ++ toString t.line ++ "] -> ") ++ stack
  let template := match o.val "template" with
    | "cppcheck1" => "{callstack}: ({severity}) {message}"
    | "edit" => "{file} +{line}: {severity}: {message}"
    | "vs" => "{file}({line}): {severity}: {message}"
    | "gcc" => "{file}:{line}:{column}: warning: {message} [{id}]\n{code}"
    | "" => "{file}:{line}:{column}: {severity}: {message} [{id}]\n{code}"
    | s => stripInc (((s.replace "\\t" "\t").replace "\\n" "\n").replace "\\r" "\r")
  let vars := [("id",d.id),("severity",d.severity),("file",file),("line",n),("column",col),
    ("cwe",toString d.cwe),("callstack",stack),("message",msg),("code",sourceLine fs d)]
  let first := vars.foldl (fun s (k,v) => s.replace ("{" ++ k ++ "}") v) template ++ "\n"
  let defLoc := if ["","gcc"].contains (o.val "template") then "{file}:{line}:{column}: note: {info}\n{code}" else ""
  let loc := o.val "template-location" defLoc
  if loc == "" || d.related.isEmpty then first else
    let loc := ((loc.replace "\\t" "\t").replace "\\n" "\n").replace "\\r" "\r"
    let entries := d.related ++ [({s := "", file := d.file, line := d.line, col := d.col},d.msg)]
    first ++ String.join (entries.map fun (t,info) =>
      let diag := {d with file := t.file, line := t.line, col := t.col}
      let fields := [("file",relative o t.file),("line",toString t.line),("column",toString t.col),
        ("info",info),("code",sourceLine fs diag)]
      fields.foldl (fun s (k,v) => s.replace ("{" ++ k ++ "}") v) loc ++ "\n")

-- JSON writer with explicit indentation and ordered fields for SARIF.
def quoteJson (s : String) : String :=
  let body := (((((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "/" "\\/").replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"
  "\"" ++ body ++ "\""

def block (n : Nat) (l r : String) (ss : List String) : String :=
  let sep := "\n" ++ spaces (n+2)
  if ss.isEmpty then l ++ r else l ++ sep ++ String.intercalate ("," ++ sep) ss ++ "\n" ++ spaces n ++ r

def arr (n : Nat) := block n "[" "]"
def obj (n : Nat) (kvs : List (String × String)) :=
  block n "{" "}" (kvs.map fun (k,v) => quoteJson k ++ ": " ++ v)

def level (d : Diag) : String :=
  if d.severity == "error" then "error" else if d.severity == "information" then "note" else "warning"

def sarifResult (o : Opts) (d : Diag) : String :=
  let region := obj 16 [("endColumn",toString d.col),("endLine",toString d.line),
    ("startColumn",toString d.col),("startLine",toString d.line)]
  let artifact := obj 16 [("uri",quoteJson (relative o d.file))]
  let phys := obj 14 [("artifactLocation",artifact),("region",region)]
  obj 8 [("level",quoteJson (level d)),("locations",arr 10 [obj 12 [("physicalLocation",phys)]]),
    ("message",obj 10 [("text",quoteJson d.msg)]),("ruleId",quoteJson d.id)]

def sarifRule (d : Diag) : String :=
  let empty := obj 14 [("text","\"\"")]
  let props := [("precision","\"high\""),("problem.severity",quoteJson (level d))] ++
    if d.cwe == 0 then [] else [("security-severity","\"5.5\""),("tags",arr 16
      [quoteJson ("external/cwe/cwe-" ++ toString d.cwe),quoteJson "security"])]
  obj 12 [("defaultConfiguration",obj 14 [("level",quoteJson (level d))]),("fullDescription",empty),
    ("help",empty),("id",quoteJson d.id),("name","\"\""),("properties",obj 14 props),("shortDescription",empty)]

def sarif (o : Opts) (ds : List Diag) : String :=
  let shown := ds.filter (·.file != "")
  let rules := (shown.map (·.id)).eraseDups.mergeSort.filterMap fun key =>
    (shown.find? (·.id == key)).map sarifRule
  let driver := obj 8 [("informationUri",quoteJson "https://cppcheck.sourceforge.io"),("name","\"Cppcheck\""),
    ("rules",arr 10 rules),("semanticVersion","\"2.19\"")]
  let run := obj 4 [("results",arr 6 (shown.map (sarifResult o))),("tool",obj 6 [("driver",driver)])]
  obj 0 [("version","\"2.1.0\""),("$schema",quoteJson
    "https://docs.oasis-open.org/sarif/sarif/v2.1.0/errata01/os/schemas/sarif-schema-2.1.0.json"),
    ("runs",arr 2 [run])] ++ "\n\n"

def output (o : Opts) (fs : Files) (ds : List Diag) (checks : List String) (crit : String) : String :=
  if version o != "" then xml o ds checks crit
  else if o.val "output-format" == "sarif" then sarif o ds
  else
    let msgs := ds.map (textError o fs)
    String.join (if o.has "emit-duplicates" then msgs else msgs.eraseDups)

end Ck.Format
