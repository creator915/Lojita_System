import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Reviser.Types
import Reviser.Groups
import Reviser.Lex
import Reviser.Rewrite
import Reviser.Platform
import Reviser.GoTools
import Reviser.Paths
namespace Reviser.Engine
open LojitaCtx.Posix Reviser.Types Reviser.Lex Reviser.Rewrite Reviser.Platform Reviser.GoTools Reviser.Paths

def pkgInfo (data : String) : Names × String := Id.run do
  let mut pkgs : Names := []
  let mut errors := ""
  let mut direct : List String := []
  for line in data.splitOn "\n" do
    let rest := (line.drop 1).toString
    if line.startsWith "I" then direct := (rest.splitOn " ").headD "" :: direct
    else if line.startsWith "P" then
      if let [path, name] := rest.splitOn " " then pkgs := (path,name) :: pkgs
    else if line.startsWith "E" then
      if rest.contains ": pattern " then continue
      let err := if rest.startsWith ": no Go files in " || rest.contains "build constraints exclude all Go files" then "-: no Go files in"
                 else if rest.startsWith ":" then "-" ++ rest else rest
      errors := errors ++ err ++ "\n"
    else if line.startsWith "\t" && !errors.isEmpty then errors := errors ++ line ++ "\n"
  return (pkgs.filter (fun p => direct.contains p.1), errors)

def buildTags (ts : Array Token) : String := Id.run do
  for t in ts do
    if !t.comment then break
    if t.val.startsWith "//go:build " then
      let terms := ((t.val.drop 11).toString.replace "(" " ").replace ")" " "
      return String.intercalate "," ((terms.splitOn " ").filter fun part =>
        !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_' || c == '.'))
  return ""

def resolve (dir tags : String) : Sys (Except String Names) := do
  let (rc, info) ← packages dir tags
  if rc != 0 && info.contains "(replaced by " && info.contains "go.mod: no such file" then
    put 2 ("-: " ++ info)
    return .error "package has an errors"
  if rc != 0 then return .error ("err: exit status " ++ toString rc ++ ": stderr: " ++ info)
  let (names, errs) := pkgInfo info
  if !errs.isEmpty then
    put 2 errs
    return .error "package has an errors"
  return .ok names

def invalid (path : String) (empty : Bool) (detail : String) : String :=
  let reason := if empty then "file is empty and cannot be parsed as Go source"
                else "file has invalid Go source content"
  reason ++ ", use -excludes flag to skip this file: " ++ path ++ ":" ++ detail

def diagnostic (path msg : String) : String :=
  let ls := (msg.splitOn "\n").filter (fun x => !x.isEmpty)
  let first := (ls.headD "").replace "/dev/stdin:" ""
  let extra := if ls.length <= 1 then "" else " (and " ++ toString (ls.length-1) ++ " more errors)"
  invalid path false (first ++ extra)

def fixText (cfg : Config) (path src : String) : Sys (Except String String) := do
  let ts := lex src
  if src.isEmpty then return .error (invalid path true "1:1: expected 'package', found 'EOF'")
  let (code, canonical) ← gofmt src
  if code != 0 && !canonical.startsWith "panic:" then return .error (diagnostic path canonical)
  if !cfg.generated && isGenerated ts then return .ok src
  let ds := declarations ts
  if ds.length == 1 && ds.all cgo then return .ok src
  let mut pkgs := []
  if cfg.rmUnused || cfg.setAlias then
    let tags := buildTags ts
    let mut result ← resolve (parent path) tags
    if !tags.isEmpty then
      if let .error _ := result then result ← resolve (parent path) ""
    match result with
    | .ok res => pkgs := res
    | .error e => return .error e
  let mut result := canonical
  if !ds.isEmpty then
    let edited := replaceImports cfg src ts pkgs ds
    if code != 0 || edited != src then
      let (rc, formatted) ← gofmt edited
      if rc != 0 then return .error (diagnostic path formatted)
      result := formatted
  if cfg.format then
    let spaced := spaceDecls result
    if spaced != result then
      let (rc, formatted) ← gofmt spaced
      if rc == 0 then result := formatted
  return .ok result

structure Revised where
  content : String
  changed : Bool

def fix (cfg : Config) (path : String) : Sys (Except String Revised) := do
  let data ← if path == "<standard-input>" then readFd 0 else read path
  match data with
  | .ok bs =>
    let some src := String.fromUTF8? bs.toByteArray
      | if bs.take 2 == [255,254] || bs.take 2 == [254,255] then
          return .error (invalid path false "1:1: illegal UTF-8 encoding (got UTF-16) (and 1 more errors)")
        let (_, reason) ← invoke "/usr/local/go/bin/gofmt" ["/dev/stdin"] bs
        return .error (diagnostic path reason)
    match ← fixText cfg path src with
    | .error e => return .error e
    | .ok content => return .ok ⟨content,content != src⟩
  | .err .EISDIR => return .error ("read " ++ path ++ ": is a directory")
  | .err e => return .error ("open " ++ path ++ ": " ++ describe e)
  | _ => return .error ("open " ++ path ++ ": resource temporarily unavailable")

end Reviser.Engine
