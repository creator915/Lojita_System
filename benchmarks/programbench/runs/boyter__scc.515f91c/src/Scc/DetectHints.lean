import Scc.Types
namespace Scc.DetectHints

open Scc.Types

private def octets (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

private def interpreter : String → Option String
  | "amber" => some "Amber"
  | "awk" | "nawk" | "mawk" | "gawk" => some "AWK"
  | "bash" => some "BASH"
  | "csh" | "tcsh" => some "C Shell"
  | "dotnet" => some "C#"
  | "rdmd" => some "D"
  | "escript" => some "Erlang"
  | "fish" => some "Fish"
  | "gop" => some "Go+"
  | "node" => some "JavaScript"
  | "jsonnet" => some "Jsonnet"
  | "ksh" => some "Korn Shell"
  | "sbcl" => some "Lisp"
  | "lua" => some "Lua"
  | "luau" => some "Luau"
  | "nu" => some "Nushell"
  | "perl" | "perl5" => some "Perl"
  | "php" | "php5" => some "PHP"
  | "python" | "python2" | "python3" => some "Python"
  | "Rscript" => some "R"
  | "racket" => some "Racket"
  | "raku" => some "Raku"
  | "ruby" => some "Ruby"
  | "sed" => some "sed"
  | "sh" => some "Shell"
  | "spl" => some "SPL"
  | "tcl" => some "TCL"
  | "zsh" => some "Zsh"
  | _ => none

/-- Inspect only the first line within a 200-byte prefix. In env form the
interpreter is the next argument, not an arbitrary word later in the line. -/
def shebang (data : List UInt8) : Option String := do
  let head := octets (data.take 200)
  guard (head.startsWith "#!")
  let line := (head.splitOn "\n").headD ""
  let tail := line.toList.dropWhile (· != '/')
  let words := ((((String.ofList tail).replace "\t" " ").replace "\r" " ").splitOn " ").filter (!·.isEmpty)
  let path ← words.head?
  let prog := fname path
  if prog == "env" then interpreter (words[1]?.getD "") else interpreter prog

private def score (s : String) (words : List String) : Nat :=
  words.countP (fun w => s.contains w)

private def matlab : List String := [
  "%", "function", "classdef", "plot", "disp(", "display(", "cos(", "mod(", "sin(",
  "sqrt(", "tan(", "zeros(", "ones(", "eye(", "transpose(", "meshgrid(", "strcat(", "strcmp(",
  "deblank(", "findstr(", "fprintf(", "strfind(", "strrep("
]

private def objective : List String := [
  "#include", "#pragma", ".h", "NSArray", "@end", "@implementation", "@import", "@interface",
  "@property", "atomic", "const", "printf", "static", "//"
]

private def coq : List String := [
  "Class", "Context", "Definition", "End", "Fixpoint", "Hypothesis", "Inductive", "Instance",
  "Lemma", "Module", "Notation", "Proof", "Remark", "Require", "Section", "Theorem"
]

private def vlang : List String := [
  "break", "const ", "continue", "defer", "else ", "enum", "fn ", "goto", "import ", "in ",
  "interface", "match", "mut", "println", "pub", "return", "struct ", "type "
]

private def verilog : List String := [
  "always", "assign", "begin", "case", "else", "end", "endcase", "endmodule", "generate",
  "genvar", "initial", "input", "localparam", "module", "negedge", "output", "posedge",
  "reg", "signed", "switch", "timescale", "wire"
]

private def cloudCommon : List String := [
  "AWS::", "Fn::And", "Fn::Base64", "Fn::Cidr", "Fn::Equals", "Fn::FindInMap", "Fn::GetAtt",
  "Fn::GetAZs", "Fn::If", "Fn::ImportValue", "Fn::Join", "Fn::Not", "Fn::Or", "Fn::Select",
  "Fn::Split", "Fn::Sub", "Fn::Transform", "!Equals", "!GetAtt", "!If", "!Select", "!Sub"
]

private def jsonKeys : List String := ["\"AWSTemplateFormatVersion\"", "\"DependsOn\""]

private def yamlKeys : List String := [
  "AWSTemplateFormatVersion:", "DependsOn:", "Description:", "Name:", "Properties:", "Ref:",
  "Resources:", "Statement:", "Type:"
]

private def contentType (langs : List String) (data : List UInt8) : String :=
  let bytes := data.take 20000
  let sample := (String.fromUTF8? bytes.toByteArray).getD (octets bytes)
  if langs.contains "Objective C" then
    if score sample objective > score sample matlab then "Objective C" else "MATLAB"
  else if langs.contains "Coq" then
    let c := score sample coq
    let v := score sample vlang
    let h := score sample verilog
    if c >= v && c >= h then "Coq" else if v >= h then "V" else "Verilog"
  else if langs.contains "JSON" then
    if score sample cloudCommon + score sample jsonKeys >= 3 then "CloudFormation (JSON)" else "JSON"
  else if langs.contains "YAML" then
    if score sample cloudCommon + score sample yamlKeys >= 3 then "CloudFormation (YAML)" else "YAML"
  else langs.getLast?.getD ""

/-- Match raw byte substrings and let the last matching rule take precedence.
Using a one-character-per-byte projection preserves matches in invalid UTF-8. -/
private def remap (rules : String) (data : List UInt8) : Option String :=
  if rules == "" then none else
  let head := octets (data.take 1000)
  (rules.splitOn ",").foldl (fun prev rule =>
    match rule.splitOn ":" with
    | [key, lang] => if head.contains (octets key.toUTF8.data.toList) then some lang else prev
    | _ => prev) none

def resolve (cfg : Config) (langs : List String) (data : List UInt8) : Option String := do
  let guess ← match langs with
    | [] => none
    | [l] => some l
    | _ => some (contentType langs data)
  let lang := (remap (cfg.get "remap-all") data).getD guess
  if lang != "#!" then return lang
  match remap (cfg.get "remap-unknown") data with
  | some mapped => return mapped
  | none => shebang data

end Scc.DetectHints

