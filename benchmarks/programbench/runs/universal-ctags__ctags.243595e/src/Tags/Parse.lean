import Tags.Types
import Tags.Registry
import Tags.Config
import Tags.Render
import Tags.Cpp
import Tags.Web
import Tags.Py
import Tags.Lang
import Tags.Data
import Tags.Regex
import Tags.Build
import Tags.Script
import Tags.More
namespace Tags.Parse
open Tags.Types Tags.Registry Tags.Config Tags.Render

def base (p : String) := (p.splitOn "/").getLast?.getD p
def pathParts (cwd path : String) : List String :=
  let p := if path.startsWith "/" then path else cwd ++ "/" ++ path
  ((p.splitOn "/").foldl (fun (parts : List String) a =>
    if a == ".." then parts.drop 1 else if a == "" || a == "." then parts else a :: parts) []).reverse

def outName (c : Cfg) (cwd path : String) : String := Id.run do
  let mode := c.opt "tag-relative" (yn (c.fmt == "etags"))
  if noVal mode || (yes mode && path.startsWith "/") then return path
  let input := pathParts cwd path
  if mode == "never" then return "/" ++ String.intercalate "/" input
  let output := (pathParts cwd c.output).dropLast
  let mut n := 0
  for (a,b) in input.zip output do
    if a != b then break
    n := n+1
  return String.intercalate "/" (List.replicate (output.length-n) ".." ++ input.drop n)

def glob (pat str : String) : Bool := Id.run do
  if !pat.contains '?' && !pat.contains '[' then
    if !pat.contains '*' then return pat == str
    if pat.startsWith "*" && !(drop pat 1).contains '*' then return str.endsWith (drop pat 1)
    if pat.endsWith "*" && !(take pat (pat.length-1)).contains '*' then return str.startsWith (take pat (pat.length-1))
  let mut re := "^"
  let mut cls := false
  for x in pat.toList do
    if cls then
      cls := x != ']'
      re := re.push (if x == '!' then '^' else x)
    else if x == '[' then
      cls := true
      re := re.push x
    else if x == '?' then re := re.push '.'
    else if x == '*' then re := re ++ ".*"
    else
      if ".^$+(){}|\\".contains x then re := re.push '\\'
      re := re.push x
  return Tags.Regex.matches (re ++ "$") str

def excluded (c : Cfg) (path : String) : Bool :=
  let name := base path
  let test := fun p => glob p name || (name != path && glob p path)
  c.excludes.any test && !c.exceptions.any test

def byName (c : Cfg) (name : String) : String := Id.run do
  let alias := c.aliases.find? (fun a => c.enabled (col a 0) && glob (col a 1).toLower name.toLower)
  if let some a := alias then return col a 0
  let l := c.lang name
  return if c.enabled l then l else ""

def modeline (c : Cfg) (txt : String) (exec : Bool) : String := Id.run do
  let ls := txt.splitOn "\n"
  let first := ls.headD ""
  if (exec || c.on "guess-language-eagerly") && first.startsWith "#!" then
    for w in words (drop first 2) do
      let l := byName c (base w)
      if l != "" then return l
  if c.on "guess-language-eagerly" then
    for l in ls.take 2 ++ ls.reverse.take 10 do
      let s := l.toLower
      if s.contains "-*-" then
        let m := trim (left (right s "-*-") "-*-")
        let m := if m.contains "mode:" then right m "mode:" else m
        let lang := byName c (trim (left m ";"))
        if lang != "" then return lang
      for key in ["ft=","filetype=","syntax=","mode:"] do
        if s.contains key then
          let lang := byName c (ident (right s key))
          if lang != "" then return lang
  return ""

def detect (c : Cfg) (path txt : String) (exec : Bool) : String := Id.run do
  if c.force != "" then return c.force
  let name := base path
  let mut choices := []
  for n in [name,if name.endsWith ".in" then take name (name.length-3) else ""] do
    if n == "" then continue
    for r in c.pats do
      if c.enabled (col r 0) && glob (col r 1) n then return col r 0
    for r in c.rexps do
      if c.enabled (col r 0) && Tags.Regex.matches (col r 1) path then return col r 0
    let ext := if n.contains "." then (n.splitOn ".").getLast?.getD "" else ""
    choices := (c.exts.filter (fun a => col a 1 == ext && c.enabled (col a 0))).map (col · 0)
    if !choices.isEmpty then break
  if choices.length == 1 then return choices.headD ""
  if choices.contains "C" && choices.contains "C++" then return "C"
  if choices.contains "C++" && choices.contains "ObjectiveC" then
    return if txt.contains "@interface" || txt.contains "@protocol" then "ObjectiveC" else "C++"
  if exec || c.on "guess-language-eagerly" then
    let l := modeline c txt exec
    if l != "" then return l
  if choices.contains "XML" && (trim txt).startsWith "<" then
    if txt.contains "<project" && txt.contains "<modelVersion" then return "Maven2"
    if txt.contains "<project" then return "Ant"
    return "XML"
  if choices.contains "MatLab" && (["@implementation","@interface","@protocol","#import"].any (fun a => txt.contains a)) then return "ObjectiveC"
  if choices.contains "Prolog" && txt.contains ":-" then return "Prolog"
  if choices.contains "Fortran" then return "Fortran"
  if choices.contains "SystemdUnit" then return "SystemdUnit"
  if choices.contains "Verilog" && txt.contains "endmodule" then return "Verilog"
  if choices.isEmpty && c.enabled "Unknown" then return "Unknown"
  return choices.headD ""

def source (c : Cfg) (path lang content : String) : Src :=
  let ls := content.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  let lines := ls.toArray.map (fun l => if l.endsWith "\r" then (l.dropEnd 1).toString else l)
  let enabled := fun rs i => String.join ((rs.filter (col · i == "yes")).map (col · (i-2)))
  {path, lang, content, lines, opts := c.opts, kinds := enabled (c.kindRows lang) 3, extras := enabled c.extras 2}

def guests (c : Cfg) (s : Src) : List Tag := Id.run do
  let mut out := #[]
  let mut lang := ""
  let mut data := ""
  let mut start := 1
  for l in s.lines, n in [1:s.lines.size+1] do
    let md := s.lang == "Markdown"
    let mut line := l
    if lang == "" then
      if md && (trim l).startsWith "```" then
        lang := byName c (trim (drop (trim l) 3))
        start := n+1
        continue
      else if !md && l.contains "<script" then
        lang := "JavaScript"
        line := right (right l "<script") ">"
        start := n
      else continue
    let close := if md then "```" else "</script>"
    data := data ++ left line close ++ "\n"
    if line.contains close then
      let src := source c s.path lang data
      let tags := if lang == "Python" then Tags.Py.parse src else if isC lang then Tags.Cpp.parse src else Tags.Web.parse src
      for t in tags do
        out := out.push { t with line := t.line + start - 1, lang, extra := "guest", endLine := if t.endLine == 0 then 0 else t.endLine + start - 1 }
      lang := ""
      data := ""
  return out.toList

def parse (c : Cfg) (s : Src) : List Tag :=
  let ts := match s.lang with
  | "Python" => Tags.Py.parse s
  | "C" | "C++" | "CUDA" | "CPreProcessor" => Tags.Cpp.parse s
  | "JavaScript" | "TypeScript" | "Java" => Tags.Web.parse s
  | "Sh" | "Rust" | "Ruby" | "Go" | "Lua" | "Kotlin" | "PHP" | "SQL" | "C#" => Tags.Lang.parse s
  | "Zsh" => Tags.Lang.parse {s with lang := "Sh"}
  | "CMake" | "Terraform" | "Protobuf" | "JavaProperties" | "Diff" | "Tex" | "Org" | "Asciidoc" => Tags.Build.parse s
  | "Perl" | "R" | "Vim" | "Haskell" | "Lisp" | "EmacsLisp" | "Scheme" | "Awk" | "Fortran" | "Pascal" => Tags.Script.parse s
  | "ObjectiveC" | "MatLab" | "Erlang" | "Elixir" | "Julia" | "Clojure" | "OCaml" | "Prolog"
  | "PowerShell" | "GoMod" | "Tcl" | "VHDL" | "Verilog" | "SystemVerilog" | "Forth" | "Asm" => Tags.More.parse s
  | "Ctags" => Tags.Data.optlib s
  | "ReStructuredText" => Tags.Data.parse {s with lang := "Rst"}
  | "HTML" | "Markdown" => Tags.Data.parse s ++ (if c.feature "g" then guests c s else [])
  | _ => Tags.Data.parse s
  if s.opts.any (fun p => p.1.contains "regex-") then
    List.merge ts (Tags.Regex.parse s) (fun a b => a.line ≤ b.line)
  else ts

end Tags.Parse
