import Fetch.Types
namespace Fetch.Document
open Fetch.Types

def languageIds : List String := ["ABNF","Abap","Ada","Agda","Arduino","Assembly","Ats","AutoHotKey","Bash","C","CMake","CSharp","Ceylon","Clojure","CoffeeScript","ColdFusion","Coq","Cpp","Crystal","Css","Cuda","D","Dart","Dockerfile","Elisp","Elixir","Elm","Emojicode","Erlang","FSharp","Fish","Forth","FortranLegacy","FortranModern","GdScript","Glsl","Go","Graphql","Groovy","Haskell","Haxe","Hcl","Hlsl","HolyC","Html","Idris","Java","JavaScript","Json","Jsonnet","Jsx","Julia","Jupyter","Kotlin","LLVM","Lean","Lisp","Lua","Makefile","Markdown","Modelica","Nim","Nix","OCaml","ObjectiveC","Odin","OpenScad","Org","Oz","Pascal","Perl","Php","PowerShell","Processing","Prolog","Protobuf","PureScript","Python","Qml","R","Racket","Raku","Razor","Renpy","Ruby","Rust","Sass","Scala","Scheme","Sh","Solidity","Sql","Svelte","Svg","Swift","SystemVerilog","Tcl","Tex","Text","Toml","Tsx","TypeScript","Typst","Vala","Verilog","Vhdl","VimScript","VisualBasic","Vue","WebAssembly","Wolfram","XSL","Xaml","Xml","Yaml","Zig","Zsh"]

def langId (name : String) : String := ((langNames.zip languageIds).lookup name).getD name

def spaces (n : Nat) := String.ofList (List.replicate n ' ')

-- Reproduce the two roundings of (count / total) * 100 at binary64
-- precision using integer arithmetic. Search for the shortest decimal
-- that will round back to that same binary value.
def nearest (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b * 2
  if r > b || (r == b && q % 2 == 1) then q+1 else q

def binary (a b : Nat) : Nat × Nat :=
  let scale := 2 ^ (52 + b.log2 - a.log2)
  let scale := if a * scale < b * 2^52 then scale * 2 else scale
  (nearest (a*scale) b, scale)

def percent (amount total : Nat) : String := Id.run do
  if amount == 0 then return "0.0"
  let (p,q) := binary amount total
  let (a,b) := binary (100*p) q
  let mut scale := 1
  for i in [:34] do
    let k := nearest (a*scale) b
    let (u,v) := binary k scale
    if u*b == v*a then
      if i == 0 then return toString k ++ ".0"
      let frac := toString (k % scale)
      return toString (k / scale) ++ "." ++ String.ofList (List.replicate (i-frac.length) '0') ++ frac
    scale := scale*10
  return "0.0"

def escaped (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | _ =>
    if c.toNat >= 32 then String.singleton c else
      let hex := "0123456789abcdef".toList
      "\\u00" ++ String.ofList [hex[c.toNat / 16]!,hex[c.toNat % 16]!]

def quote (s : String) := "\"" ++ String.join (s.toList.map escaped) ++ "\""

def unSign (s : String) :=
  if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s

def numericString (s : String) : Bool :=
  let digits := fun (s : String) => !s.isEmpty && s.toList.all Char.isDigit
  let u := unSign s
  if u.startsWith "0x" then
    u.length > 2 && (u.drop 2).toString.toLower.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f'))
  else if u.startsWith "0o" then
    u.length > 2 && (u.drop 2).toString.toList.all (fun c => '0' <= c && c <= '7')
  else
    let decimal := fun (d : String) => match d.splitOn "." with
      | [a,b] => digits (a ++ b)
      | _ => digits d
    match u.toLower.splitOn "e" with
    | [a,b] => decimal a && digits (unSign b)
    | [a] => decimal a
    | _ => false

def yamlString (indent : Nat) (s : String) : String :=
  let c := s.toList.headD ' '
  if s.toList.any (fun d => d.toNat < 32 && d != '\n') || s.contains " \n" then quote s
  else if s.contains '\n' then
    let marker := if s.startsWith " " || s.startsWith "\n" then "|2" else "|"
    let chomp := if s.endsWith "\n\n" || s == "\n" then "+" else if s.endsWith "\n" then "" else "-"
    let parts := (if s.endsWith "\n" then (s.dropEnd 1).toString else s).splitOn "\n"
    marker ++ chomp ++ String.join (parts.map fun line =>
      if line.isEmpty then "\n" else "\n" ++ spaces indent ++ line)
  else if s.isEmpty || numericString s || ["true","false","null","~",".nan",".inf","+.inf","-.inf","-","?"].contains s.toLower ||
     s.trimAscii.toString != s || ",[]{}#&*!|>'\"%@\x60".toList.contains c ||
     s.startsWith "- " || s.startsWith "? " || s.contains ": " || s.endsWith ":" || s.contains " #"
  then "'" ++ s.replace "'" "''" ++ "'"
  else s

-- Layout combinators, with indentation supplied at rendering time.
-- YAML block lists use the indentation of the key that introduces them.
structure Doc where
  json : Nat → String
  yaml : Nat → String
  block : Bool := false
  seq : Bool := false

def atom (s : String) : Doc := ⟨fun _ => s, fun _ => s, false, false⟩
def string (s : String) : Doc := ⟨fun _ => quote s, fun n => yamlString n s, false, false⟩
def num (n : Nat) := atom (toString n)
def nil := atom "null"

def surround (indent : Nat) (l r : String) (items : List String) :=
  let pad := "\n" ++ spaces (indent+2)
  l ++ pad ++ String.intercalate ("," ++ pad) items ++ "\n" ++ spaces indent ++ r

def obj (xs : List (String × Doc)) : Doc :=
  if xs.isEmpty then atom "{}" else
  { block := true
    json := fun n => surround n "{" "}" (xs.map fun (k,x) => quote k ++ ": " ++ x.json (n+2))
    yaml := fun n =>
      String.intercalate ("\n" ++ spaces n) (xs.map fun (k,x) =>
        let m := if x.seq then n else n+2
        k ++ ":" ++ (if x.block then "\n" ++ spaces m else " ") ++ x.yaml m) }

def array (xs : List Doc) : Doc :=
  if xs.isEmpty then atom "[]" else
  { block := true
    seq := true
    json := fun n => surround n "[" "]" (xs.map fun x => x.json (n+2))
    yaml := fun n =>
      String.intercalate ("\n" ++ spaces n) (xs.map fun x => "- " ++ x.yaml (n+2)) }

def build (o : Options) (info : Info) : Doc := Id.run do
  let title := if o.noTitle then nil else obj [
    ("gitUsername", string info.username), ("gitVersion", string info.gitVersion)]
  let mut rows := []
  let st := info.stats
  for key in fields do
    if !o.showField key then continue
    if st.languages.isEmpty && (key == "languages" || key == "lines-of-code") then continue
    let (name, data) : String × List (String × Doc) := match key with
      | "project" => ("Project", [("repoName",string info.repoName), ("numberOfBranches",num info.branches),
          ("numberOfTags",num info.tags)])
      | "description" => ("Description", [("description",(info.description.map string).getD nil)])
      | "head" => ("Head", [("headRefs", obj [("shortCommitId",string info.shortId),
          ("refs",array (info.refs.map string))])])
      | "pending" => ("Pending", [("added",num info.added),("deleted",num info.deleted),("modified",num info.modified)])
      | "version" => ("Version", [("version",string info.version)])
      | "created" => ("Created", [("creationDate",string info.created)])
      | "languages" => ("Languages", [("languagesWithPercentage",array (st.languages.map fun (l,n) =>
          obj [("language",string (langId l)), ("percentage",atom (percent n st.loc))]))])
      | "dependencies" => ("Dependencies", [("dependencies",string st.dependencies)])
      | "authors" => ("Authors", [("authors",array (info.authors.map fun a =>
          obj [("name",string a.name),("email",if o.email then string a.email else nil),
            ("nbrOfCommits",num a.count),("contribution",num a.percent)]))])
      | "last-change" => ("LastChange", [("lastChange",string info.lastChange)])
      | "contributors" => ("Contributors", [("totalNumberOfAuthors",num info.contributors)])
      | "url" => ("Url", [("repoUrl",string info.url)])
      | "commits" => ("Commits", [("numberOfCommits",num info.commits),("isShallow",atom (toString info.shallow))])
      | "churn" => ("Churn", [("file_churns",array (info.churns.map fun (f,n) =>
          obj [("filePath",string f), ("nbrOfCommits",num n)])), ("churn_pool_size",num info.poolSize)])
      | "lines-of-code" => ("Loc", [("linesOfCode",num st.loc)])
      | "size" => ("Size", [("repoSize",string info.size), ("fileCount",num info.files)])
      | _ => ("License", [("license",string st.license)])
    rows := obj [(name ++ "Info",obj data)] :: rows
  return obj [("title",title),("infoFields",array rows.reverse)]

def render (o : Options) (info : Info) : String :=
  let doc := build o info
  if o.format == "yaml" then doc.yaml 0 ++ "\n" else doc.json 0

end Fetch.Document
