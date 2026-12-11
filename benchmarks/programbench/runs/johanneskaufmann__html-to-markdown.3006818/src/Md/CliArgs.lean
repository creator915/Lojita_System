import Md.Types
import LojitaCtx.CharClass
namespace Md.CliArgs
open Md.Types

def helpText : String := "\n# html2markdown - convert html to markdown [version dev]\n\nConvert HTML to Markdown. Even works with entire websites!\n\n## Basics\n\nBy default the \"Commonmark\" Plugin will be enabled. You can customize the options,\nfor example changing the appearance of bold with --opt-strong-delimiter=\"__\"\n\nOther Plugins can also be enabled. For example \"GitHub Flavored Markdown\" (GFM)\nextends Commonmark with more features.\n\n## Relative / Absolute Links\n\nUse --domain=\"https://example.com\" to convert *relative* links to *absolute* links.\nThe same also works for images.\n\n## Escaping\n\nSome characters have a special meaning in markdown. The library escapes these — if necessary.\nSee the documentation for more info.\n\n## Security\n\nOnce you convert this markdown *back* to HTML you need to be careful of malicious content. \nUse a HTML sanitizer before displaying the HTML in the browser!\n\n\n## Examples\n\n    echo \"<strong>important</strong>\" | html2markdown\n\n    curl --no-progress-meter http://example.com | html2markdown\n\n\n    html2markdown --input file.html --output file.md\n\n    html2markdown --input \"src/*.html\" --output \"dist/\"\n\n\n## Flags\n\n    -v, --version\n        show the version of html2markdown and exit\n\n    --help\n\n    --input PATH\n        Input file, directory, or glob pattern (instead of stdin)\n\n    --output PATH\n        Output file or directory (instead of stdout)\n\n    --output-overwrite\n        Replace existing files\n\n    If --input is a directory or glob pattern, --output must be a directory.\n\n\n\n    --domain\n        The url of the web page, used to convert relative links to absolute links.\n\n    --exclude-selector\n        css query selector to exclude parts of the input\n\n    --include-selector\n        css query selector to only include parts of the input\n\n    --opt-strong-delimiter\n        Make bold text. Should <strong> be indicated by two asterisks or two underscores?\n        \"**\" or \"__\" (default: \"**\")\n\n    --opt-table-cell-padding-behavior\n        [for --plugin-table] whether cells in the tables should include extra padding for visual continuity: \"aligned\", \"minimal\", or \"none\"\n\n    --opt-table-header-promotion\n        [for --plugin-table] first row should be treated as a header\n\n    --opt-table-newline-behavior\n        [for --plugin-table] how tables containing newlines should be handled: \"skip\" or \"preserve\"\n\n    --opt-table-presentation-tables\n        [for --plugin-table] whether tables with role=\"presentation\" should be converted\n\n    --opt-table-skip-empty-rows\n        [for --plugin-table] omit empty rows from the output\n\n    --opt-table-span-cell-behavior\n        [for --plugin-table] how colspan/rowspan should be rendered: \"empty\" or \"mirror\"\n\n    --plugin-strikethrough\n        enable the plugin ~~strikethrough~~\n\n    --plugin-table\n        enable the plugin table\n\n\n\nFor more information visit the documentation:\nhttps://github.com/Johanneskaufmann/html-to-markdown\n\n"

def versionText : String :=
  "html2markdown\n\nGitVersion:  dev\nGitCommit:   none\nBuildDate:   unknown\n"

structure Issue where
  msg : String
  hint : String := ""
  deriving Inhabited

def showIssue (e : Issue) (color : Bool) : String :=
  let headline := if color then "\x1b[41;97merror:\x1b[0m \x1b[31m" ++ e.msg ++ "\x1b[0m"
    else "error: " ++ e.msg
  "\n" ++ headline ++ (if e.hint.isEmpty then "" else "\n\n" ++ e.hint) ++ "\n\n"

def basicHint : String :=
  "Here is how you can use the CLI:\n\n    echo \"<strong>important</strong>\" | html2markdown"

def globHint : String :=
  "Here is how you can use a glob to match multiple files:\n\n    html2markdown --input \"src/*.html\" --output \"dist/\""

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hexString (width n : Nat) : String :=
  String.ofList (((List.range width).reverse).map fun i => hexDigit ((n / (16 ^ i)) % 16))

private def nonAsciiSpace (n : Nat) : Bool :=
  n == 160 || n == 5760 || (8192 ≤ n && n ≤ 8202) || [8232,8233,8239,8287,12288].contains n

private def escapeChar (c : Char) : String :=
  match c.toNat with
  | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 11 => "\\v" | 12 => "\\f" | 13 => "\\r"
  | 34 => "\\\"" | 92 => "\\\\"
  | n => if n < 32 || n == 127 then "\\x" ++ String.ofList [hexDigit (n/16), hexDigit (n%16)]
    else if !(LojitaCtx.CharClass.printable c) || nonAsciiSpace n then
      if n < 65536 then "\\u" ++ hexString 4 n else "\\U" ++ hexString 8 n
    else String.singleton c

def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

def emptyOptions : Options :=
  { strong := "", padding := "", spanMode := "", newlines := "", promote := false }

structure Flags where
  opt : Options := emptyOptions
  input : String := ""
  output : String := ""
  overwrite : Bool := false
  version : Bool := false
  deriving Inhabited

def stringFlags : List String :=
  ["input", "output", "domain", "include-selector", "exclude-selector", "opt-strong-delimiter",
   "opt-table-span-cell-behavior", "opt-table-cell-padding-behavior", "opt-table-newline-behavior"]

def boolFlags : List String :=
  ["v", "version", "output-overwrite", "plugin-strikethrough", "plugin-table", "opt-table-header-promotion",
   "opt-table-skip-empty-rows", "opt-table-presentation-tables"]

private def lexFlags : List String :=
  ["domain", "exclude-selector", "include-selector", "input", "opt-strong-delimiter", "opt-table-cell-padding-behavior",
   "opt-table-header-promotion", "opt-table-newline-behavior", "opt-table-presentation-tables", "opt-table-skip-empty-rows",
   "opt-table-span-cell-behavior", "output", "output-overwrite", "plugin-strikethrough", "plugin-table", "v", "version"]

private def editRow (x : Char) (ys : List Char) (row : List Nat) (nw west : Nat) : List Nat :=
  match ys, row with
  | y::ys', n::row' =>
    let k := min (min (n+1) (west+1)) (if x == y then nw else nw+1)
    k :: editRow x ys' row' n k
  | _, _ => []

private def editDist (a b : String) : Nat :=
  let ys := b.toList
  let r := a.toList.foldl (fun (prev : List Nat) c =>
    let fst := prev.headD 0
    (fst+1) :: editRow c ys (prev.drop 1) fst (fst+1)) (List.range (ys.length+1))
  r.getLastD 0

def flagSpelling (s : String) : String := (if s.utf8ByteSize == 1 then "-" else "--") ++ s

private def unknownFlag (k : String) : Issue :=
  let best := lexFlags.foldl (fun (best : Nat × String) name =>
    let d := editDist k name
    if d < best.1 then (d, name) else best) (min 5 k.length,"")
  let hint := if best.2.isEmpty then "" else "Did you mean " ++ flagSpelling best.2 ++ " instead?"
  ⟨"unknown flag: " ++ flagSpelling k,hint⟩

private def readBool : String → Option Bool
  | "1" | "t" | "T" | "true" | "TRUE" | "True" => some true
  | "0" | "f" | "F" | "false" | "FALSE" | "False" => some false
  | _ => none

private def setBool (c : Flags) (k : String) (v : Bool) : Flags :=
  match k with
  | "v" | "version" => { c with version := v }
  | "output-overwrite" => { c with overwrite := v }
  | "plugin-strikethrough" => { c with opt.strike := v }
  | "plugin-table" => { c with opt.table := v }
  | "opt-table-header-promotion" => { c with opt.promote := v }
  | "opt-table-skip-empty-rows" => { c with opt.skipEmpty := v }
  | "opt-table-presentation-tables" => { c with opt.presentation := v }
  | _ => c

private def addSel (s newSel : String) := if s.isEmpty then newSel else s ++ "," ++ newSel

private def selector (convert : Convert) (c : Flags) (k v : String) : Except Issue Flags := do
  let pre := "invalid value " ++ quoted v ++ " for flag -" ++ k ++ ": invalid css selector: "
  if v.trimAscii.isEmpty then throw ⟨pre ++ "empty string", ""⟩
  let opts : Options := { promote := false, newlines := "skip" }
  let probe := if k == "include-selector" then {opts with includeSel := v} else {opts with excludeSel := v}
  match convert probe "" with
  | .error msg =>
    let msg := if msg.startsWith "invalid value " then msg
      else pre ++ (msg.dropPrefix "invalid css selector: ").toString
    throw ⟨msg, ""⟩
  | .ok _ => return if k == "include-selector" then {c with opt.includeSel := addSel c.opt.includeSel v}
    else {c with opt.excludeSel := addSel c.opt.excludeSel v}

private def pathSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || [8232,8233,8239,8287,12288].contains n

private def pathValue (c : Flags) (k v : String) : Except Issue Flags :=
  let s := String.ofList (((v.toList.dropWhile pathSpace).reverse.dropWhile pathSpace).reverse)
  let pre := "invalid value " ++ quoted v ++ " for flag -" ++ k ++ ": "
  if s.isEmpty then .error ⟨pre ++ "empty string",""⟩
  else if !(if k == "input" then c.input else c.output).isEmpty then .error ⟨pre ++ "another value has already been set",""⟩
  else if k == "input" then .ok {c with input := s} else .ok {c with output := s}

private def setString (convert : Convert) (c : Flags) (k v : String) : Except Issue Flags :=
  match k with
  | "input" | "output" => pathValue c k v
  | "domain" => .ok { c with opt.domain := v }
  | "opt-strong-delimiter" => .ok { c with opt.strong := v }
  | "opt-table-span-cell-behavior" => .ok { c with opt.spanMode := v }
  | "opt-table-cell-padding-behavior" => .ok { c with opt.padding := v }
  | "opt-table-newline-behavior" => .ok { c with opt.newlines := v }
  | _ => selector convert c k v

def tableDependency (o : Options) : String :=
  if o.table then ""
  else if o.skipEmpty then "skip-empty-rows"
  else if o.promote then "header-promotion"
  else if !o.spanMode.isEmpty then "span-cell-behavior"
  else if o.presentation then "presentation-tables"
  else if !o.newlines.isEmpty then "newline-behavior"
  else if !o.padding.isEmpty then "cell-padding-behavior"
  else ""

inductive Parsed where
  | banner (s : String)
  | convert (f : Flags)
  | failed (e : Issue)

private def finishArgs (c : Flags) (pos : List String) : Parsed :=
  let key := tableDependency c.opt
  if !key.isEmpty then .failed ⟨"--opt-table-" ++ key ++ " requires --plugin-table to be enabled", ""⟩
  else if !pos.isEmpty then .failed ⟨"unknown arguments: " ++ String.intercalate " " pos, basicHint⟩
  else if c.version then .banner versionText
  else .convert c

private def parseFlags (convert : Convert) (c : Flags) : List String → Parsed
  | [] => finishArgs c []
  | a :: rest =>
    if !a.startsWith "-" || a == "-" then finishArgs c (a::rest)
    else if a == "--" then finishArgs c rest
    else
      let arg := if a.startsWith "--" then (a.drop 2).toString else (a.drop 1).toString
      if arg.isEmpty || arg.startsWith "=" || arg.startsWith "-" then .failed ⟨"bad flag syntax: " ++ a, ""⟩
      else
        let k := (arg.takeWhile (· != '=')).toString
        let val := if k == arg then none else some ((arg.drop (k.length+1)).toString)
        if k == "help" || k == "h" then .banner helpText
        else if boolFlags.contains k then
          let v := val.getD "true"
          match readBool v with
          | none => .failed ⟨"invalid boolean value " ++ quoted v ++ " for -" ++ k ++ ": parse error", ""⟩
          | some b => parseFlags convert (setBool c k b) rest
        else if stringFlags.contains k then
          match val with
          | some v => match setString convert c k v with
            | .error e => .failed e
            | .ok c' => parseFlags convert c' rest
          | none => match rest with
            | [] => .failed ⟨"flag needs an argument: -" ++ k, ""⟩
            | v :: more => match setString convert c k v with
              | .error e => .failed e
              | .ok c' => parseFlags convert c' more
        else .failed (unknownFlag k)
  termination_by structural args => args

def parse (convert : Convert) (args : List String) : Parsed := parseFlags convert {} args

private def tableErr (v k : String) : Issue :=
  ⟨"error while initializing \"table\" plugin: unknown value " ++ quoted v ++ " for " ++ k ++ " behavior", ""⟩

def buildOptions (o : Options) : Except Issue Options :=
  let d (s fallback : String) := if s.isEmpty then fallback else s
  let o := { o with strong := d o.strong "**", padding := d o.padding "aligned", spanMode := d o.spanMode "empty", newlines := d o.newlines "skip" }
  if o.table && !(["empty", "mirror"].contains o.spanMode) then .error (tableErr o.spanMode "span cell")
  else if o.table && !(["preserve", "skip"].contains o.newlines) then .error (tableErr o.newlines "newline")
  else if o.table && !(["aligned", "minimal", "none"].contains o.padding) then .error (tableErr o.padding "cell padding")
  else if o.strong.toList.count '*' != 2 && o.strong.toList.count '_' != 2 then
    .error ⟨"invalid value for --opt-strong-delimiter=" ++ quoted o.strong ++ " must be exactly 2 characters of \"**\" or \"__\"", ""⟩
  else .ok o

end Md.CliArgs
