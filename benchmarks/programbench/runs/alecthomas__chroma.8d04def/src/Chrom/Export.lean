import Chrom.Registry
import Chrom.Profiles
import Std.Data.HashMap
namespace Chrom.Export
open Chrom.Registry Chrom.Profiles

def xmlEsc (s : String) :=
  ((((s.replace "&" "&amp;").replace "\"" "&#34;").replace "<" "&lt;").replace ">" "&gt;")

def regEsc (s : String) := String.join (s.toList.map (fun c =>
  (if "\\|$^?.+-()[]{}*".toList.contains c then "\\" else "") ++ String.singleton c))

def tokenRule (p k : String) := "      <rule pattern=\"" ++ xmlEsc p ++ "\">\n        <token type=\"" ++ k ++ "\"/>\n      </rule>\n"

def tag (k v : String) := "    <" ++ k ++ ">" ++ xmlEsc v ++ "</" ++ k ++ ">\n"

def fileName (name : String) :=
  let slug := String.ofList (name.toLower.toList.map (fun c => if c.isAlphanum || c == '-' then c else '_'))
  (match name with | "C++" => "cpp" | "C#" => "csharp" | _ => slug.replace "__" "_") ++ ".xml"

def warnings := "warning: \"Go\": unsupported emitter chroma.EmitterFunc: not serialisable\nwarning: \"Haxe\": unsupported mutator: not serialisable\nwarning: \"Raku\": unsupported mutator: not serialisable\nwarning: \"reStructuredText\": unsupported emitter chroma.EmitterFunc: not serialisable\n"
def skip (name : String) := ["Go","Haxe","Raku","reStructuredText"].contains name

def serialize (i : Info) : String := Id.run do
  let p := get i.name
  let defaultWord := p.getD "%name" "Text"
  let mut header := "<lexer>\n  <config>\n" ++ tag "name" i.name
  for alias in i.aliases do header := header ++ tag "alias" alias
  for pat in i.patterns do header := header ++ tag "filename" pat
  for mime in i.mimes do header := header ++ tag "mime_type" mime
  let mut rs := ""
  let pairs := p.toList
  let keywords := (pairs.filter (fun (w,k) => k.startsWith "Keyword" && w.toList.all Char.isAlphanum))
  for kind in (keywords.map Prod.snd).eraseDups do
    let words := (keywords.filter (fun x => x.2 == kind)).map Prod.fst
    rs := rs ++ tokenRule ("(?:" ++ String.intercalate "|" words ++ ")\\b") kind
  for (s,idx) in [("#","0"),("//","1"),("--","2"),(";","3"),("%","4")] do
    let kind := p.getD ("cm"++idx) "Text"
    if kind.startsWith "Comment" then rs := rs ++ tokenRule (regEsc s ++ "[^\\n]*") kind
  for (q,idx) in [("\"","1"),("'","0")] do
    let kind := p.getD ("body"++idx) ""
    if kind.startsWith "LiteralString" then rs := rs ++ tokenRule (q ++ "(?:\\\\.|[^" ++ q ++ "\\\\])*" ++ q) kind
  rs := rs ++ tokenRule "\\s+" (p.getD "%space" "Text") ++ tokenRule "\\d+" (p.getD "%dec" "Text")
  rs := rs ++ tokenRule "[a-zA-Z_][a-zA-Z_0-9]*" defaultWord
  for c in "()[]{}:.,;+-*<>/!&|%=~^".toList do
    let v := String.singleton c
    if let some k := p.get? ("op"++v) then rs := rs ++ tokenRule (regEsc v) k
  return header ++ "  </config>\n  <rules>\n    <state name=\"root\">\n" ++ rs ++ tokenRule "." "Text" ++ "    </state>\n  </rules>\n</lexer>\n"

end Chrom.Export
