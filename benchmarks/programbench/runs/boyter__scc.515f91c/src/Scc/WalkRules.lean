import Scc.Types
import Scc.WalkPattern
namespace Scc.WalkRules

open Scc.Types Scc.WalkPattern

-- Display paths are cleaned lexically. The walker keeps syscall paths separate.
def clean (s : String) : String :=
  let abs := s.startsWith "/"
  let rev := (s.splitOn "/").foldl (fun (acc : List String) p =>
    if p.isEmpty || p == "." then acc else
    if p != ".." then p :: acc else
    match acc with
    | [] => if abs then [] else [".."]
    | h :: tl => if h == ".." then p :: acc else tl) []
  let body := String.intercalate "/" rev.reverse
  if abs then "/" ++ body else if body.isEmpty then "." else body

def join (dir name : String) : String :=
  if dir == "." || dir.isEmpty then name
  else if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

def parentOf (path : String) : String :=
  let cs := path.toList.reverse.dropWhile (· != '/')
  if cs.isEmpty then "." else clean (String.ofList cs.reverse)

def relativeTo (base path : String) : String :=
  if base == "." then path
  else if path == base then "."
  else
    let p := if base.endsWith "/" then base else base ++ "/"
    if path.startsWith p then (path.drop p.length).toString else path

inductive Source where
  | git | ignore | scc | modules
  deriving Inhabited, Repr, DecidableEq

def Source.name : Source → String
  | .git => ".gitignore" | .ignore => ".ignore" | .scc => ".sccignore" | .modules => ".gitmodules"

structure Rule where
  base : String
  pattern : Glob
  onName : Bool
  dirOnly : Bool
  reinclude : Bool

private def trimRevSpaces : List Char → List Char
  | ' ' :: cs =>
    if (cs.takeWhile (· == '\\')).length % 2 == 1 then ' ' :: cs else trimRevSpaces cs
  | cs => cs

private def ignoreRule (base : String) (line : String) : Option Rule := do
  let cs := line.toList.reverse
  let cs := trimRevSpaces (if cs.head? == some '\r' then cs.drop 1 else cs)
  let cs := cs.reverse
  if cs.isEmpty || cs.head? == some '#' then none else
  let inc := cs.head? == some '!'
  let cs := if inc then cs.drop 1 else cs
  let anchor := cs.head? == some '/'
  let cs := if anchor then cs.drop 1 else cs
  let dir := cs.getLast? == some '/'
  let cs := if dir then cs.dropLast else cs
  if cs.isEmpty then none else
    return ⟨base, glob (String.ofList cs), !anchor && !cs.contains '/', dir, inc⟩

private def gitValue : List Char → Bool → List Char
  | [], _ => []
  | '"' :: tail, q => gitValue tail (!q)
  | '\\' :: c :: tail, q =>
    (match c with | 't' => '\t' | 'n' => '\n' | _ => c) :: gitValue tail q
  | c :: tail, q =>
    if !q && (c == '#' || c == ';') then [] else c :: gitValue tail q

private def moduleRule (base line : String) : Option Rule := do
  let k :: v :: vs := line.splitOn "=" | none
  if k.trimAscii.toString.toLower != "path" then none else
  let path := (String.ofList (gitValue (String.intercalate "=" (v :: vs)).toList false)).trimAscii.toString
  if path.isEmpty then none else return ⟨base, if path.contains '/' then glob ("**/" ++ path) else .plain path, !path.contains '/', true, false⟩

-- Newest rule first: the last matching line in the deepest scope wins.
def addRules (src : Source) (base contents : String) (old : List Rule) : List Rule :=
  (contents.splitOn "\n").foldl (fun acc line =>
    let rule := match src with
      | .modules => moduleRule base line
      | _ => ignoreRule base line
    match rule with | none => acc | some r => r :: acc) old

def ignored (rules : List Rule) (path name : String) (dir : Bool) : Bool :=
  (rules.find? fun r =>
    (!r.dirOnly || dir) && r.pattern.matches (if r.onName then name else relativeTo r.base path)
    ).any (!·.reinclude)

structure Policy where
  sources : List Source
  omitDirs : List String
  notMatch : List Expr
  links : Bool
  verbose : Bool
  trace : Bool
  byteLimit : Option Nat

def policy (cfg : Config) : Policy where
  sources := ([.git, .ignore, .scc, .modules] : List Source).filter fun
    | .git => !cfg.flag "no-gitignore"
    | .ignore => !cfg.flag "no-ignore"
    | .scc => !cfg.flag "no-scc-ignore"
    | .modules => !cfg.flag "no-gitmodule"
  omitDirs := cfg.items "exclude-dir" [".git", ".hg", ".svn"]
  notMatch := (cfg.items "not-match").filterMap regex
  links := cfg.flag "include-symlinks"
  verbose := cfg.flag "verbose"
  trace := cfg.flag "trace"
  byteLimit := if cfg.flag "no-large" then some ((cfg.get "large-byte-count").toInt?.getD 1000000).toNat else none

def Policy.skipsPattern (p : Policy) (path name : String) : Bool :=
  p.notMatch.any (fun e => e.search name || e.search path)

def Policy.omitDir (p : Policy) (path : String) : Bool :=
  p.omitDirs.any (fun d => path == d || path.endsWith ("/" ++ d))

end Scc.WalkRules

