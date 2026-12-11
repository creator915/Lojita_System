import Srgn.FilePattern
namespace Srgn.FileIgnore
open Srgn.FilePattern

structure Rule where
  -- Empty at discovery root, otherwise ends in '/'.
  base : String
  anchored : Bool
  dirOnly : Bool
  keep : Bool
  pat : Pattern

inductive Source where
  | ignoreFile
  | gitFile
  | repoExclude

structure Rules where
  ordinary : List Rule := []
  git : List Rule := []
  exclude : List Rule := []

-- Strip unquoted trailing spaces, but not the space in a pattern such as
-- "build\ ". Input and output of this helper are reversed.
private def trimSpaces : List Char → List Char
  | ' ' :: rest =>
    if (rest.takeWhile (· == '\\')).length % 2 == 1 then ' ' :: rest
    else trimSpaces rest
  | other => other

def parseLine (dir line : String) : Option Rule := do
  let rev := line.toList.reverse
  let rev := if rev.head? == some '\r' then rev.drop 1 else rev
  let cs := (trimSpaces rev).reverse
  if cs.isEmpty || cs.head? == some '#' then none else
    let keep := cs.head? == some '!'
    let cs := if keep then cs.drop 1 else cs
    let rev := cs.reverse
    let dirOnly := rev.head? == some '/'
    let cs := if dirOnly then (rev.drop 1).reverse else cs
    let anchored := cs.contains '/'
    let cs := if cs.head? == some '/' then cs.drop 1 else cs
    if cs.isEmpty then none else
      let p ← (compile true (String.ofList cs)).toOption
      return ⟨if dir.isEmpty then "" else dir ++ "/", anchored, dirOnly, keep, p⟩

-- Later lines and nested files are searched first within each source class.
def Rules.extend (rs : Rules) (dir : String) (kind : Source) (contents : String) : Rules :=
  let lines := contents.splitOn "\n"
  let add (old : List Rule) := lines.foldl (fun acc line =>
    match parseLine dir line with
    | none => acc
    | some r => r :: acc) old
  match kind with
  | .ignoreFile => {rs with ordinary := add rs.ordinary}
  | .gitFile => {rs with git := add rs.git}
  | .repoExclude => {rs with exclude := add rs.exclude}

def Rule.matches (r : Rule) (path name : String) (isDir : Bool) : Bool :=
  (!r.dirOnly || isDir) && path.startsWith r.base &&
    (r.pat.matches (if r.anchored then (path.drop r.base.length).toString else name))

private def decideIn (rules : List Rule) (path name : String) (isDir : Bool) : Option Bool :=
  rules.findSome? (fun r => if r.matches path name isDir then some r.keep else none)

def Rules.visible (rs : Rules) (path name : String) (isDir showHidden : Bool) : Bool :=
  let rule := (decideIn rs.ordinary path name isDir) <|>
    (decideIn rs.git path name isDir) <|> (decideIn rs.exclude path name isDir)
  rule.getD (showHidden || !name.startsWith ".")

end Srgn.FileIgnore
