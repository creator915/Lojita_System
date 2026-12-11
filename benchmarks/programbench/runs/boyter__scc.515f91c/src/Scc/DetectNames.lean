import Scc.Catalog
import Scc.Types
import Std.Data.HashMap.Basic
namespace Scc.DetectNames

open Scc.Types

/-- The catalog prints basename entries and suffix entries in the same column. -/
private def wholeNames : List String := [
  ".bash_login", ".bash_logout", ".bash_profile", ".bashrc", ".cshrc", ".dockerignore",
  "dockerfile", ".gitignore", "gemfile", ".ignore", ".kshrc", "copying", "copying3",
  "copyright", "licence", "licence-apache", "licence-mit", "license", "license-apache",
  "license-mit", "unlicence", "unlicense", "makefile", "gnumakefile", "rake", "rakefile",
  ".tcshrc", "snakefile", "_gvimrc", "_vimrc", ".gvimrc", ".vimrc", "gvimrc", "vimrc",
  ".zlogin", ".zlogout", ".zprofile", ".zshenv", ".zshrc", "xmake.lua", "xpack.lua"
]

abbrev SuffixIndex := Std.HashMap String (List String)

structure Index where
  suffix : SuffixIndex := {}
  whole : Std.HashMap String String := {}
  language : Std.HashMap String String := {}
  deriving Inhabited

private def indexRow (idx : Index) (line : String) : Index :=
  match (line.splitOn " (").reverse with
  | raw :: tail =>
    if tail.isEmpty then idx else
    let name := String.intercalate " (" tail.reverse
    let keys := (raw.dropEnd 1).toString.splitOn ","
    keys.eraseDups.foldl (fun a key =>
      let whole := wholeNames.contains key
      let suffix := !whole || keys.count key > 1
      { a with
        whole := if whole then a.whole.insert key name else a.whole
        suffix := if suffix then a.suffix.insert key (a.suffix.getD key [] ++ [name]) else a.suffix
      }) {idx with language := idx.language.insert name.toLower name}
  | [] => idx

def tables : Index :=
  (Scc.Catalog.languages.splitOn "\n").foldl indexRow {}

/-- Each count-as entry sees the extension aliases installed by earlier entries.
A language name takes precedence over an extension with the same spelling. -/
def withAliases (rules : String) : SuffixIndex :=
  if rules.isEmpty then tables.suffix else
  (rules.splitOn ",").foldl (fun ex rule =>
    match rule.toLower.splitOn ":" with
    | [k, target] =>
      match tables.language.get? target with
      | some l => ex.insert k [l]
      | none =>
        match ex.get? target with
        | some langs => ex.insert k langs
        | none => ex
    | _ => ex) tables.suffix

structure Candidate where
  ext : String
  langs : List String
  deriving Repr, Inhabited

private def suffixCandidate (ex : SuffixIndex) (low : String) : Option Candidate :=
  if let some ls := ex.get? low then some ⟨"", ls⟩ else
  match (low.splitOn ".").reverse with
  | last :: before :: more =>
    let doubleExt := before ++ "." ++ last
    match (if more.isEmpty then none else ex.get? doubleExt) with
    | some ls => some ⟨doubleExt, ls⟩
    | none =>
      if before.isEmpty then none
      else (ex.get? last).map (fun ls => ⟨last, ls⟩)
  | _ => none

private def isBareName (s : String) : Bool :=
  match s.splitOn "." with
  | [_] | ["", _] => true
  | _ => false

private def choose (cfg : Config) (incEmpty : Bool) (filename : String) : Option Candidate :=
  let low := filename.toLower
  if incEmpty then
    if let some l := tables.whole.get? low then
      if !cfg.flag "count-ignore" && (low == ".gitignore" || low == ".ignore") then none
      else some ⟨filename, [l]⟩
    else if isBareName low then some ⟨filename, ["#!"]⟩
    else suffixCandidate (withAliases (cfg.get "count-as")) low
  else suffixCandidate (withAliases (cfg.get "count-as")) low

private def extensions (cfg : Config) (key : String) : List String :=
  let items := cfg.items key
  if items == [""] then [] else items

def candidate (cfg : Config) (filename : String) : Option Candidate := do
  let inc := extensions cfg "include-ext"
  let exc := extensions cfg "exclude-ext"
  let c ← choose cfg inc.isEmpty filename
  guard ((inc.isEmpty || inc.contains c.ext) && !exc.contains c.ext)
  return c

end Scc.DetectNames

