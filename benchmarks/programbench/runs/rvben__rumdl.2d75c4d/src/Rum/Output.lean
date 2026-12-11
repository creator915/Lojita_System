import Rum.Types
namespace Rum.Output
open Rum.Types

private def paint (color : Bool) (code s : String) : String :=
  if color then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

private def position (i : Issue) (color : Bool := false) : String :=
  paint color "36" (toString i.line) ++ ":" ++ paint color "36" (toString i.col)

private def textLine (concise fixed color : Bool) (d : Doc) (i : Issue) : String :=
  let marker :=
    if concise then "" else if i.fix.isNone then paint color "32" ""
    else paint color "32" (if fixed then " [fixed]" else " [*]")
  paint color "4;34" d.path ++ ":" ++ position i color ++ ": " ++
    paint color "33" ("[" ++ md i.rule ++ "]") ++ " " ++ i.msg ++ marker ++ "\n"

private def pylint (d : Doc) (i : Issue) : String :=
  d.path ++ ":" ++ position i ++ ": [C" ++ md i.rule ++ "] " ++ i.msg ++ "\n"

private def grouped (d : Doc) (issues : List Issue) : String :=
  if issues.isEmpty then "" else Id.run do
    let mut out := d.path ++ ":\n"
    let mut prev := none
    for i in issues.mergeSort (fun a b => a.rule <= b.rule) do
      if prev != some i.rule then
        out := out ++ "  " ++ md i.rule ++ ":\n"
        prev := some i.rule
      out := out ++ "    " ++ position i ++ " " ++ i.msg ++
        (if i.fix.isSome then " (fixable)" else "") ++ "\n"
    return out

-- Diagnostic spans are distinct from edits: a heading can have a point
-- diagnostic with a whole-line edit, or a line span with an insertion.
private def githubEnd (d : Doc) (i : Issue) : String := Id.run do
  let l := d.line i.line
  let mut last := i.col
  if i.rule == 33 then
    last := i.col + (((cut l.text (i.col-1)).splitOn ">").headD "").length + 1
  else if [42,51,59].contains i.rule then
    let t := cut l.text (i.col-1)
    let width := ((t.splitOn ")").headD "").length
    last := if i.rule == 59 then i.col + width else i.col + width + 1
  else if [9, 13, 22, 24, 25, 26, 31, 32, 41].contains i.rule then
    last := (if i.rule == 9 then l.text else rstrip l.text).length + 1
  else if i.rule != 12 && i.rule != 18 then
    if let some f := i.fix then
      if f.start == l.offset + (firstN l.text (i.col - 1)).utf8ByteSize && f.stop <= l.stop then
        -- The edit range is in bytes; the printed column is in characters.
        last := 1 + ((String.fromUTF8? (l.text.toUTF8.extract 0 (f.stop - l.offset))).getD "").length
  if last <= i.col then return ""
  return ",endLine=" ++ toString i.line ++ ",endColumn=" ++ toString last

private def commandData (s : String) (pct : String) : String :=
  ((s.replace "%" pct).replace "\r" "%0D").replace "\n" "%0A"

private def github (d : Doc) (i : Issue) : String :=
  let file := ((commandData d.path "%25").replace ":" "%3A").replace "," "%2C"
  "::" ++ i.severity ++ " file=" ++ file ++ ",line=" ++ toString i.line ++
    ",col=" ++ toString i.col ++ githubEnd d i ++ ",title=" ++ md i.rule ++
    "::" ++ commandData i.msg "%25" ++ "\n"

private def azure (d : Doc) (i : Issue) : String :=
  let file := ((commandData d.path "%AZP25").replace ";" "%3B").replace "]" "%5D"
  "##vso[task.logissue type=" ++ i.severity ++ ";sourcepath=" ++ file ++
    ";linenumber=" ++ toString i.line ++ ";columnnumber=" ++ toString i.col ++
    ";code=" ++ md i.rule ++ "]" ++ commandData i.msg "%AZP25" ++ "\n"

private def xml (s : String) : String :=
  s.foldl (fun out c =>
    match c with
    | '&' => out ++ "&amp;"
    | '<' => out ++ "&lt;"
    | '>' => out ++ "&gt;"
    | '"' => out ++ "&quot;"
    | '\'' => out ++ "&apos;"
    | _ =>
      -- XML 1.0 cannot encode most C0 controls, even as character references.
      if (c.toNat < 32 && c != '\t' && c != '\r' && c != '\n') ||
          c.toNat == 65534 || c.toNat == 65535 then out.push '�'
      else out.push c) ""

private def junitSuite (d : Doc) (issues : List Issue) : String :=
  let path := xml d.path
  let failures := issues.map fun i =>
    let msg := xml i.msg
    "      <failure type=\"" ++ md i.rule ++ "\" message=\"" ++ msg ++ "\">" ++
      msg ++ " at line " ++ toString i.line ++ ", column " ++ toString i.col ++ "</failure>\n"
  "  <testsuite name=\"" ++ path ++ "\" tests=\"1\" failures=\"" ++ toString issues.length ++
    "\" errors=\"0\" time=\"0.000\">\n" ++
    "    <testcase name=\"Lint " ++ path ++ "\" classname=\"rumdl\" time=\"0.000\">\n" ++
    String.join failures ++ "    </testcase>\n  </testsuite>\n"

private def junit (groups : List (Doc × List Issue)) (ms : Nat) : String :=
  let frac := toString (ms % 1000)
  let time := toString (ms / 1000) ++ "." ++ repeatStr "0" (3 - frac.length) ++ frac
  let failures := groups.foldl (fun n g => n + g.2.length) 0
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++
    "<testsuites name=\"rumdl\" tests=\"" ++ toString groups.length ++
    "\" failures=\"" ++ toString failures ++ "\" errors=\"0\" time=\"" ++ time ++ "\">\n" ++
    String.join (groups.map fun g => junitSuite g.1 g.2) ++ "</testsuites>\n\n"

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def quoted (s : String) : String :=
  let body := s.foldl (fun out c =>
    match c with
    | '"'    => out ++ "\\\""
    | '\\'   => out ++ "\\\\"
    | '\n'   => out ++ "\\n"
    | '\r'   => out ++ "\\r"
    | '\t'   => out ++ "\\t"
    | '\x08' => out ++ "\\b"
    | '\x0c' => out ++ "\\f"
    | _ =>
      if c.toNat < 32 then
        ((out ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
      else out.push c) "\""
  body.push '"'

-- Values are already encoded. Keep the field order, including in compact output.
private def block (indent : Nat) (left right : String) (items : List String) : String :=
  if items.isEmpty then left ++ right else
  let nl := "\n" ++ repeatStr " " indent
  let child := nl ++ "  "
  left ++ child ++ String.intercalate ("," ++ child) items ++ nl ++ right

private def obj (indent : Nat) (fields : List (String × String)) : String :=
  block indent "{" "}" (fields.map fun (k,v) => quoted k ++ ": " ++ v)

private def arr (indent : Nat) (items : List String) : String :=
  block indent "[" "]" items

private def jsonFields (d : Doc) (i : Issue) : List (String × String) :=
  [("file", quoted d.path), ("line", toString i.line), ("column", toString i.col),
   ("rule", quoted (md i.rule)), ("message", quoted i.msg), ("severity", quoted i.severity),
   ("fixable", toString i.fix.isSome)]

private def jsonLine (d : Doc) (i : Issue) : String :=
  let entries := (jsonFields d i).map fun (k,v) => quoted k ++ ":" ++ v
  "{" ++ String.intercalate "," entries ++ "}\n"

private def jsonIssue (d : Doc) (i : Issue) : String :=
  let extra := match i.fix with
    | none => [("fix","null")]
    | some f =>
      let span := obj 6 [("start", toString f.start), ("end", toString f.stop)]
      [("fix", obj 4 [("range", span), ("replacement", quoted f.replacement)])]
  obj 2 (jsonFields d i ++ extra)

private def gitlab (d : Doc) (i : Issue) : String :=
  let rule := md i.rule
  let fingerprint := String.intercalate "-" [d.path, toString i.line, toString i.col, rule]
  let lines := obj 6 [("begin", toString i.line)]
  let location := obj 4 [("path", quoted d.path), ("lines", lines)]
  obj 2 [("description", quoted i.msg), ("check_name", quoted rule),
    ("fingerprint", quoted fingerprint), ("severity", quoted "minor"), ("location", location)]

private def sarifRule (n : Nat) : String :=
  let rule := md n
  let desc := fun label => obj 14 [("text", quoted (label ++ rule))]
  obj 12 [("id", quoted rule), ("name", quoted rule),
    ("shortDescription", desc "Markdown rule "),
    ("fullDescription", desc "Markdown linting rule ")]

private def sarifResult (d : Doc) (i : Issue) : String :=
  let region := obj 16 [("startLine", toString i.line), ("startColumn", toString i.col)]
  let artifact := obj 16 [("uri", quoted d.path)]
  let physical := obj 14 [("artifactLocation", artifact), ("region", region)]
  let loc := obj 12 [("physicalLocation", physical)]
  obj 8 [("ruleId", quoted (md i.rule)), ("level", quoted i.severity),
    ("message", obj 10 [("text", quoted i.msg)]), ("locations", arr 10 [loc])]

private def perIssue {α : Type} (groups : List (Doc × List Issue)) (f : Doc → Issue → α) : List α :=
  groups.flatMap fun (d, issues) => issues.map (f d)

private def sarif (groups : List (Doc × List Issue)) : String :=
  let schema := "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json"
  -- Give the rule registry deterministic first-use order across files.
  let rules := (perIssue groups (fun _ i => i.rule)).eraseDups
  let driver := obj 8 [("name", quoted "rumdl"), ("version", quoted "0.1.13"),
    ("informationUri", quoted "https://github.com/rvben/rumdl"), ("rules", arr 10 (rules.map sarifRule))]
  let run := obj 4 [("tool", obj 6 [("driver", driver)]),
    ("results", arr 6 (perIssue groups sarifResult))]
  obj 0 [("$schema", quoted schema), ("version", quoted "2.1.0"), ("runs", arr 2 [run])] ++ "\n"

def render (fmt : String) (groups : List (Doc × List Issue)) (fixed color : Bool)
    (ms : Nat) : String :=
  let groups := if ["sarif","gitlab","junit"].contains fmt then groups else groups.filter fun g => !g.2.isEmpty
  if fmt == "json" then arr 0 (perIssue groups jsonIssue) ++ "\n"
  else if groups.isEmpty then ""
  else
    match fmt with
    | "json-lines" => String.join (perIssue groups jsonLine)
    | "github" => String.join (perIssue groups github)
    | "azure" => String.join (perIssue groups azure)
    | "pylint" => String.join (perIssue groups pylint)
    | "grouped" => String.join (groups.map fun g => grouped g.1 g.2)
    | "junit" => junit groups ms
    | "gitlab" => arr 0 (perIssue groups gitlab) ++ "\n"
    | "sarif" => sarif groups
    | _ => String.join (perIssue groups (textLine (fmt == "concise") fixed color))

end Rum.Output
