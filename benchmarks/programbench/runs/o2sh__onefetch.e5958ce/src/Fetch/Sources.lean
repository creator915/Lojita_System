import Fetch.Types
namespace Fetch.Sources

open Fetch.Types

-- Match a sequence, keeping one Boolean per prefix of the input.
-- none represents a star; at the path level it represents **.
private def matchSeq {α : Type} (ts : List (Option (α → Bool))) (xs : List α)
    (allowPrefix := false) : Bool := Id.run do
  let mut row := true :: List.replicate xs.length false
  for t in ts do
    match t with
    | none =>
      let mut hit := false
      let mut out := []
      for b in row do
        hit := hit || b
        out := hit :: out
      row := out.reverse
    | some p =>
      row := false :: (List.zipWith (fun b x => b && p x) row xs)
  return if allowPrefix then row.contains true else row.getLast?.getD false

private def inSet (c : Char) : List Char → Bool
  | a :: '-' :: b :: rest => (a ≤ c && c ≤ b) || inSet c rest
  | a :: rest => c == a || inSet c rest
  | [] => false

private def tokenize (cs : List Char) : List (Option (Char → Bool)) := Id.run do
  let mut ts : List (Option (Char → Bool)) := []
  let mut rem := cs
  for _ in cs do
    match rem with
    | [] => break
    | '*' :: r => ts := none :: ts; rem := r
    | '?' :: r => ts := some (fun _ => true) :: ts; rem := r
    | '\\' :: c :: r => ts := some (· == c) :: ts; rem := r
    | '[' :: r =>
      let chars := r.takeWhile (· != ']')
      let neg := chars.head? == some '!' || chars.head? == some '^'
      let set := if neg then chars.drop 1 else chars
      ts := some (fun c => inSet c set != neg) :: ts
      rem := r.drop (chars.length + 1)
    | c :: r => ts := some (· == c) :: ts; rem := r
  return ts.reverse

private def partMatches (pat : String) : String → Bool :=
  if pat.toList.any ("*?[\\".toList.contains ·) then
    let ts := tokenize pat.toList
    fun s => matchSeq ts s.toList
  else (· == pat)

private def glob (path : List String) (p : String) : Bool :=
  let parts := (p.splitOn "/").filter (· != "")
  if parts.isEmpty then false
  else if parts.length == 1 && !p.startsWith "/" then
    let pred := partMatches (parts.headD "")
    path.any pred
  else matchSeq (parts.map fun s => if s == "**" then none else some (partMatches s)) path true

def excluded (patterns : List String) (path : String) : Bool :=
  let parts := path.splitOn "/"
  patterns.any fun pat =>
    match pat.splitOn "{" with
    | [a,b] =>
      match b.splitOn "}" with
      | [c,d] => (c.splitOn ",").any (fun m => glob parts (a ++ m ++ d))
      | _ => glob parts pat
    | _ => glob parts pat

-- Churn is a glob match against the entire repository-relative path.
-- In contrast, tree scanning may also exclude a containing directory.
def churnExcluded (patterns : List String) (path : String) : Bool :=
  let full := fun (pat : String) => partMatches pat path ||
    (pat.contains "**/" && partMatches (pat.replace "**/" "") path)
  patterns.any fun pat =>
    match pat.splitOn "{" with
    | [a,b] =>
      match b.splitOn "}" with
      | [c,d] => (c.splitOn ",").any (fun m => full (a ++ m ++ d))
      | _ => full pat
    | _ => full pat

def globProblem (pat : String) : Option String := Id.run do
  let mut depth := 0
  let mut inClass := false
  let mut escaped := false
  let cs := pat.toList.toArray
  for (c,j) in cs.toList.zipIdx do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if inClass then
      if c == ']' then inClass := false
      if c == '-' then
        let a := cs[j-1]?.getD '['
        let b := cs[j+1]?.getD ']'
        if a != '[' && b != ']' && a > b then
          return some ("invalid range; '" ++ String.singleton a ++ "' > '" ++ String.singleton b ++ "'")
    else if c == '[' then inClass := true
    else if c == '{' then depth := depth+1
    else if c == '}' then
      if depth == 0 then return some "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
      depth := depth-1
  if escaped then return some "dangling '\\'"
  if inClass then return some "unclosed character class; missing ']'"
  if depth > 0 then return some "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
  return none

-- Use the same language keys as the art selector. Header-only and plain
-- text files don't contribute a supported code language in the probes.
private def extensions : List (String × String) := [
  ("abnf","abnf"), ("abap","abap"), ("ada","ada adb ads"), ("agda","agda lagda"),
  ("arduino","ino"), ("assembly","asm nasm"), ("ats","dats sats hats"),
  ("autohotkey","ahk ahkl"), ("bash","bash"), ("c","c"), ("cmake","cmake"),
  ("c#","cs csx"), ("ceylon","ceylon"), ("clojure","clj cljs cljc edn"),
  ("coffeescript","coffee cjsx"), ("coldfusion","cfm cfml cfc"), ("coq","v"),
  ("c++","cpp cc cxx c++ cp"), ("crystal","cr"), ("css","css"), ("cuda","cu cuh"),
  ("d","d di"), ("dart","dart"), ("dockerfile","dockerfile"), ("emacs-lisp","el"),
  ("elixir","ex exs"), ("elm","elm"), ("emojicode","🍇 emojic"),
  ("erlang","erl hrl"), ("f#","fs fsi fsx fsscript"), ("fish","fish"),
  ("forth","forth frt fth 4th"), ("fortran","f for f77 ftn"),
  ("fortranmodern","f90 f95 f03 f08"), ("gdscript","gd"), ("glsl","glsl vert frag geom tesc tese comp"),
  ("go","go"), ("graphql","graphql gql graphqls"), ("groovy","groovy gvy gradle"),
  ("haskell","hs lhs"), ("haxe","hx"), ("hcl","hcl tf tfvars"), ("hlsl","hlsl hlsli"),
  ("holyc","hc"), ("html","html htm xhtml"), ("idris","idr lidr"),
  ("java","java"), ("javascript","js cjs mjs jsm"), ("json","json"),
  ("jsonnet","jsonnet libsonnet"), ("jsx","jsx"), ("julia","jl"),
  ("jupyter-notebooks","ipynb"), ("kotlin","kt kts"), ("llvm","ll"), ("lean","lean"),
  ("lisp","lisp lsp cl asd"), ("lua","lua"), ("makefile","mk mak makefile"),
  ("markdown","md markdown mdown mkdn mkd mdwn"), ("modelica","mo"),
  ("nim","nim nimble nims"), ("nix","nix"), ("ocaml","ml mli mll mly"),
  ("objective-c","m"), ("odin","odin"), ("openscad","scad"), ("org","org"),
  ("oz","oz"), ("pascal","pas pp inc lpr"), ("perl","pl pm t perl"),
  ("php","php php3 php4 php5 php7 phtml phps"), ("powershell","ps1 psm1 psd1"),
  ("processing","pde"), ("prolog","pro prolog p"), ("protocol-buffers","proto"),
  ("purescript","purs"), ("python","py pyw pyi py3"), ("qml","qml"), ("r","r"),
  ("racket","rkt rktl"), ("raku","raku rakumod rakutest p6 pm6"), ("razor","cshtml razor"),
  ("renpy","rpy"), ("ruby","rb rbw rake gemspec ru"), ("rust","rs"),
  ("sass","sass scss"), ("scala","scala sc"), ("scheme","scm ss sld"), ("shell","sh"),
  ("solidity","sol"), ("sql","sql ddl dml"), ("svelte","svelte"), ("svg","svg"),
  ("swift","swift"), ("systemverilog","sv svh"), ("tcl","tcl tk"),
  ("tex","tex latex sty cls bib"), ("toml","toml"), ("tsx","tsx"), ("typescript","ts mts cts"),
  ("typst","typ"), ("vala","vala vapi"), ("verilog","vh ve"), ("vhdl","vhd vhdl"),
  ("vimscript","vim"), ("visualbasic","vb vba vbs bas"), ("vue","vue"),
  ("webassembly","wat wast"), ("wolfram","wl wls"), ("xsl","xsl xslt"),
  ("xaml","xaml"), ("xml","xml xsd"), ("yaml","yml yaml"), ("zig","zig"), ("zsh","zsh")]

private def byExt : List (String × String) :=
  extensions.flatMap fun (key, exts) => (exts.splitOn " ").map (·, key)

private def langType (key : String) : String :=
  if ["abnf","graphql","json","sql","svg","toml","xaml","xml","yaml"].contains key then "data"
  else if ["markdown","org","text"].contains key then "prose"
  else if ["css","html","sass","tex","typst","vue","svelte","razor"].contains key then "markup"
  else "programming"

private def script (src : String) : String := Id.run do
  if !src.startsWith "#!" then return ""
  let first := String.ofList ((src.toList.take 256).takeWhile (· != '\n'))
  for w in (first.splitOn " ") do
    let name := (w.splitOn "/").getLast?.getD ""
    if name.startsWith "python" then return "python"
    if name.startsWith "ruby" then return "ruby"
    if ["node","nodejs","deno"].contains name then return "javascript"
    if ["sh","dash","ksh"].contains name then return "shell"
    if ["php","perl","raku","bash","zsh","lua","fish","julia","tcl"].contains name then return name
    if name == "Rscript" then return "r"
  return ""

private def identify (path src : String) : String :=
  let name := ((path.splitOn "/").getLast?.getD "").toLower
  match name with
  | "makefile" | "gnumakefile" | "bsdmakefile" => "makefile"
  | "dockerfile" | "containerfile" => "dockerfile"
  | "cmakelists.txt" => "cmake"
  | "gemfile" | "rakefile" | "vagrantfile" | "guardfile" | "podfile" => "ruby"
  | ".bashrc" | ".bash_profile" | ".bash_logout" => "bash"
  | ".zshrc" | ".zprofile" | ".zshenv" => "zsh"
  | ".profile" => "shell"
  | ".vimrc" => "vimscript"
  | _ =>
    let parts := name.splitOn "."
    if parts.length < 2 || (parts.length == 2 && name.startsWith ".") then script src
    else (byExt.lookup (parts.getLast?.getD "")).getD ""

def licenseName (path : String) : Bool :=
  !path.contains '/' && (path.startsWith "LICENSE" || path.startsWith "LICENCE" ||
    path.startsWith "COPYING" || path.startsWith "UNLICENSE")

-- Avoid loading objects with irrelevant extensions (archives, media,
-- binaries). Keep extensionless files because of shebang detection.
def relevant (o : Options) (path : String) : Bool :=
  let name := (path.splitOn "/").getLast?.getD ""
  if path == "Cargo.toml" || path == "package.json" || licenseName path ||
      [".ignore",".tokeignore",".gitignore"].contains name then true
  else if !o.hidden && (path.splitOn "/").any (·.startsWith ".") then false
  else if !name.contains '.' || name.startsWith "." then true
  else
    let key := identify path ""
    !key.isEmpty && o.types.contains (langType key)

private def displayName (key : String) : String :=
  ((langKeys.zip langNames).lookup key).getD key

private structure SyntaxRules where
  line : List (List Char)
  blocks : List (List Char × List Char)
  nested : Bool
  quotes : List (List Char)

private def syntaxFor (k : String) : SyntaxRules :=
  let (line, blocks) : List String × List (String × String) :=
    if ["bash","shell","zsh","yaml","toml","makefile","fish","gdscript","r","raku",
        "perl","graphql","crystal","dockerfile","tcl","org","renpy","elixir","python"].contains k
    then (["#"], [])
    else match k with
    | "abap" => (["*","\""], [])
    | "assembly" | "autohotkey" | "llvm" | "clojure" | "emacs-lisp" => ([";"], [])
    | "lisp" | "racket" | "scheme" => ([";"], [("#|","|#")])
    | "lean" => (["--"], [("/-","-/")])
    | "agda" | "haskell" | "purescript" | "elm" | "idris" => (["--"], [("{-","-}")])
    | "ada" | "vhdl" => (["--"], [])
    | "sql" => (["--"], [("/*","*/")])
    | "lua" => (["--"], [("--[[","]]"),("--[=[","]=]")])
    | "coq" | "ocaml" | "wolfram" => ([], [("(*","*)")])
    | "ats" | "f#" => (["//"], [("(*","*)")])
    | "pascal" => (["//"], [("(*","*)"),("{","}")])
    | "julia" => (["#"], [("#=","=#")])
    | "powershell" => (["#"], [("<#","#>")])
    | "cmake" => (["#"], [("#[[","]]")])
    | "nim" => (["#"], [("#[","]#")])
    | "ruby" => (["#"], [("=begin","=end")])
    | "coffeescript" => (["#"], [("###","###")])
    | "tex" | "erlang" => (["%"], [])
    | "prolog" => (["%"], [("/*","*/")])
    | "json" | "jupyter-notebooks" | "markdown" => ([], [])
    | "vimscript" => (["\""], [])
    | "html" | "vue" | "svelte" | "xml" | "svg" | "xsl" | "xaml" =>
      ([], [("<!--","-->")])
    | "coldfusion" => ([], [("<!---","--->")])
    | "razor" => ([], [("@*","*@"),("<!--","-->")])
    | "css" => ([], [("/*","*/")])
    | "webassembly" => ([";;"], [("(;",";)")])
    | "nix" => (["#"], [("/*","*/")])
    | "php" | "hcl" | "jsonnet" => (["//","#"], [("/*","*/")])
    | "d" => (["//"], [("/+","+/"),("/*","*/")])
    | "visualbasic" => (["'","REM "], [])
    | "fortran" => (["c ","C ","*","!"], [])
    | "fortranmodern" => (["!"], [])
    | "forth" => (["\\"], [("(",")")])
    | "zig" => (["//"], [])
    | "abnf" => ([";"], [])
    | _ => (["//"], [("/*","*/")])
  let multi := ["python","julia","toml","elixir","java","scala","kotlin","dart","swift"].contains k
  let quotes := if multi then ["\"\"\"","'''","\"","'"]
    else if blocks.isEmpty || blocks.contains ("<!--","-->") then []
    else if ["javascript","go","jsx","typescript","tsx"].contains k then ["`","\"","'"]
    else ["\"","'"]
  { line := line.map String.toList
    blocks := blocks.map fun (a,b) => (a.toList,b.toList)
    nested := ["lean","rust","haskell","ocaml","swift","julia","nim","coq","d","kotlin"].contains k
    quotes := quotes.map String.toList }

private inductive Mode where
  | normal
  | block (op cl : List Char) (depth : Nat)
  | quoted (q : List Char)

-- Scan the rest of the line even after seeing code: a trailing block
-- comment can affect the count of subsequent lines.
private def scanLine (r : SyntaxRules) (mode : Mode) (s : String) : Mode × Nat := Id.run do
  let cs := s.toList
  let mut rest := cs
  let mut st := mode
  let mut code := match mode with | .quoted _ => true | _ => false
  for _ in cs do
    let c :: tail := rest | break
    match st with
    | .block a b depth =>
      if b.isPrefixOf rest then
        rest := rest.drop b.length
        st := if depth == 1 then .normal else .block a b (depth - 1)
      else if r.nested && a.isPrefixOf rest then
        rest := rest.drop a.length
        st := .block a b (depth + 1)
      else rest := tail
    | .quoted q =>
      code := code || !c.isWhitespace
      if c == '\\' then rest := tail.drop 1
      else if q.isPrefixOf rest then
        rest := rest.drop q.length
        st := .normal
      else rest := tail
    | .normal =>
      if c.isWhitespace then rest := tail
      else if let some (a,b) := r.blocks.find? (fun p => p.1.isPrefixOf rest) then
        rest := rest.drop a.length
        st := .block a b 1
      else if r.line.any (fun p => p.isPrefixOf rest) then break
      else
        code := true
        if r.blocks.isEmpty && r.quotes.isEmpty then break
        if let some q := r.quotes.find? (fun p => p.isPrefixOf rest) then
          rest := rest.drop q.length
          st := .quoted q
        else rest := tail
  if let .quoted q := st then
    if q.length == 1 && q != ['`'] then st := .normal
  return (st, if code then 1 else 0)

private def countCode (k src : String) : Nat := Id.run do
  let r := syntaxFor k
  let mut st := Mode.normal
  let mut n := 0
  for line in src.splitOn "\n" do
    if k == "rust" then
      if let .normal := st then
        let start := line.trimAsciiStart.toString
        if start.startsWith "///" || start.startsWith "//!" then
          n := n + 1
          continue
    let (next,m) := scanLine r st line
    st := next
    n := n + m
  return n

private def trim (s : String) := s.trimAscii.toString

private def inside (s : String) := ((s.drop 1).dropEnd 1).toString

private def hexNumber (xs : List Char) : Option Nat := do
  let mut acc := 0
  for c in xs do
    let n ← "0123456789abcdef".toList.idxOf? c.toLower
    acc := 16*acc + n
  return acc

-- String escapes in package manifests; combine UTF-16 surrogate pairs
-- before converting the resulting scalar into the internal string.
private def decodeEscapes (s : String) : String := Id.run do
  if !s.contains '\\' then return s
  let cs := s.toList
  let mut rest := cs
  let mut out := ""
  for _ in cs do
    let c::tail := rest | break
    rest := tail
    if c != '\\' then
      out := out.push c
      continue
    let d::r := tail | break
    rest := r
    if d == 'u' || d == 'U' then
      let size := if d == 'u' then 4 else 8
      let piece := r.take size
      if piece.length == size then
        if let some n := hexNumber piece then
          rest := r.drop size
          if 0xd800 <= n && n <= 0xdbff then
            if let '\\'::'u'::t := rest then
              if let some m := hexNumber (t.take 4) then
                if 0xdc00 <= m && m <= 0xdfff then
                  out := out.push (Char.ofNat (65536 + (n - 0xd800)*1024 + m - 0xdc00))
                  rest := t.drop 4
                  continue
          out := out.push (Char.ofNat n)
          continue
    out := out.push (match d with
      | 'n' => '\n'
      | 't' => '\t'
      | 'r' => '\r'
      | 'b' => '\x08'
      | 'f' => '\x0c'
      | _ => d)
  return out

private def unquote (s : String) : String :=
  let t := trim s
  if t.startsWith "\"" && t.endsWith "\"" then decodeEscapes (inside t)
  else if t.startsWith "'" && t.endsWith "'" then inside t else t

-- Split fields without mistaking commas inside strings, objects, or arrays
-- for separators. Also used for TOML inline tables and trailing comments.
private def fieldsAt (sep : Char) (s : String) : List String := Id.run do
  let mut quote := none
  let mut esc := false
  let mut depth := 0
  let mut part := []
  let mut out := []
  for c in s.toList do
    if let some q := quote then
      if esc then esc := false
      else if c == '\\' && q == '"' then esc := true
      else if c == q then quote := none
    else if c == sep && depth == 0 then
      out := trim (String.ofList part.reverse) :: out
      part := []
      continue
    else if c == '"' || c == '\'' then quote := some c
    else if c == '{' || c == '[' then depth := depth + 1
    else if c == '}' || c == ']' then depth := depth - 1
    part := c :: part
  return (trim (String.ofList part.reverse) :: out).reverse

private def members (s : String) : List (String × String) :=
  let obj := trim s
  if !obj.startsWith "{" || !obj.endsWith "}" then [] else
  (fieldsAt ',' (inside obj)).filterMap fun field =>
    match fieldsAt ':' field with
    | [key,v] => if key.startsWith "\"" && key.endsWith "\"" then some (unquote key,v) else none
    | _ => none

structure Manifest where
  manager : String := ""
  count : Nat := 0
  license : String := ""
  version : String := ""
  description : Option String := none

private def stringField (obj : List (String × String)) (k : String) : Option String := do
  let v ← obj.lookup k
  guard ((v.startsWith "\"" && v.endsWith "\"") || (v.startsWith "'" && v.endsWith "'"))
  return unquote v

private def npm (s : String) : Option Manifest := do
  let obj := members s
  let _ ← stringField obj "name"
  let version ← stringField obj "version"
  for k in ["description","license"] do
    if let some field := obj.lookup k then
      guard (field == "null" || (stringField obj k).isSome)
  if let some repo := obj.lookup "repository" then
    if repo != "null" && (stringField obj "repository").isNone then
      let nested := members repo
      let _ ← stringField nested "type"
      let _ ← stringField nested "url"
  let raw := (obj.lookup "dependencies").getD "null"
  guard (raw == "null" || (raw.startsWith "{" && raw.endsWith "}"))
  let deps := members raw
  guard (deps.all fun (_,v) => v.startsWith "\"" && v.endsWith "\"")
  return { manager := "Npm", version, count := deps.length,
           description := stringField obj "description", license := (stringField obj "license").getD "" }

private def joinMulti (sep : String) (s : String) : String := Id.run do
  if !s.contains sep then return s
  let mut out := ""
  for (part,i) in (s.splitOn sep).zipIdx do
    if i%2 == 0 then out := out ++ part
    else
      let p := if part.startsWith "\n" then (part.drop 1).toString else part
      out := out ++ "\"" ++ ((p.replace "\"" "\\\"").replace "\n" "\\n") ++ "\""
  return out

private def cargo (s : String) : Option Manifest := do
  let mut sec := ""
  let mut deps := 0
  let mut pkg := []
  let s := joinMulti "'''" (joinMulti "\"\"\"" s)
  for raw in s.splitOn "\n" do
    let l := (fieldsAt '#' raw).headD ""
    if l.isEmpty then continue
    if l.startsWith "[" && l.endsWith "]" then
      sec := trim (inside l)
      if sec.startsWith "dependencies." then deps := deps + 1
    else if let [k,v] := fieldsAt '=' l then
      if sec == "dependencies" then deps := deps + 1
      else if sec == "package" then pkg := (k,v)::pkg
      else if sec == "" && k == "dependencies" && v.startsWith "{" then
        deps := ((fieldsAt ',' (inside v)).filter (·.contains '=')).length
  let _ ← stringField pkg "name"
  return {manager := "Cargo", count := deps, version := (stringField pkg "version").getD "0.0.0",
          description := stringField pkg "description", license := (stringField pkg "license").getD ""}

def metadata (files : List (String × String)) : Manifest :=
  ((files.lookup "package.json").bind npm <|> (files.lookup "Cargo.toml").bind cargo).getD {}

private def licenseId (content : String) : String :=
  let s := trim content.toLower
  let v := if s.contains "version 3" then "3.0" else if s.contains "version 2.1" then "2.1" else "2.0"
  if s.length < 500 then ""
  else if s.length >= 820 && s.contains "permission is hereby granted, free of charge" &&
    s.contains "the software is provided" then "MIT"
  else if s.contains "apache license" || s.contains "apache-2.0" then "Apache-2.0"
  else if s.contains "gnu affero general public license" then "AGPL-" ++ v ++ "-only"
  else if s.contains "gnu lesser general public license" then "LGPL-" ++ v ++ "-only"
  else if s.contains "gnu general public license" then "GPL-" ++ v ++ "-only"
  else if s.contains "mozilla public license" then "MPL-2.0"
  else if s.contains "bsd 3-clause" || s.contains "neither the name of" then "BSD-3-Clause"
  else if s.contains "bsd 2-clause" || s.contains "redistribution and use in source" then "BSD-2-Clause"
  else if s.contains "isc license" || s.contains "permission to use, copy, modify, and/or distribute" then "ISC"
  else if s.contains "this is free and unencumbered software" then "Unlicense"
  else if s.contains "cc0 1.0 universal" then "CC0-1.0"
  else if s.contains "do what the fuck you want to public license" then "WTFPL"
  else ""

private def licenseFile (files : List (String × String)) : String := Id.run do
  for (path, s) in files do
    if licenseName path then
      let id := licenseId s
      if !id.isEmpty then return id
  return ""

private def addCount (key : String) (n : Nat) : List (String × Nat) → List (String × Nat)
  | [] => [(key,n)]
  | (k,m) :: xs => if key == k then (k,m+n) :: xs else (k,m) :: addCount key n xs

structure IgnoreFile where
  root : String
  patterns : List (Bool × String)

private def ignores (files : List (String × String)) : List IgnoreFile :=
  let rules : List IgnoreFile := files.filterMap fun (path,src) => do
    let name := (path.splitOn "/").getLast?.getD ""
    guard ([".tokeignore",".ignore",".gitignore"].contains name)
    let patterns := (src.splitOn "\n").filterMap fun raw => do
      let line := raw.trimAsciiEnd.toString
      guard (!line.isEmpty && !line.startsWith "#")
      if line.startsWith "!" then return (false,(line.drop 1).toString)
      return (true,line)
    return {root := (path.dropEnd name.length).toString, patterns}
  rules.mergeSort (fun a b => a.root.length <= b.root.length)

private def isIgnored (rules : List IgnoreFile) (path : String) : Bool := Id.run do
  let mut skip := false
  for rule in rules do
    if !path.startsWith rule.root then continue
    let parts := ((path.drop rule.root.length).toString.splitOn "/")
    for (positive,p) in rule.patterns do
      let candidates := if p.endsWith "/" then parts.dropLast else parts
      if positive != skip && glob candidates p then skip := positive
  return skip

def analyze (o : Options) (files : List (String × String)) : SourceStats := Id.run do
  let mut totals := []
  let rules := ignores files
  for (path, src) in files do
    if isIgnored rules path then continue
    if !o.hidden && (path.splitOn "/").any (·.startsWith ".") then continue
    if !o.exclude.isEmpty && excluded o.exclude path then continue
    let k := identify path src
    if k.isEmpty || !o.types.contains (langType k) then continue
    if k == "jupyter-notebooks" && !src.contains "\"cells\"" then continue
    let n := countCode k src
    if n > 0 then totals := addCount k n totals
  let m := metadata files
  let deps := if m.count == 0 then "" else toString m.count ++ " (" ++ m.manager ++ ")"
  return {
    languages := (totals.mergeSort (fun a b => a.2 >= b.2)).map fun (k,n) => (displayName k,n)
    dependencies := deps
    license := if m.license.isEmpty then licenseFile files else m.license }

end Fetch.Sources

