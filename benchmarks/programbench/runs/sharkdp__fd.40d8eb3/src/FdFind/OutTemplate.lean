import FdFind.Types
namespace FdFind.OutTemplate

open FdFind.Types

inductive Field where
  | path | name | dir | pathStem | nameStem
  deriving Repr, Inhabited

inductive Piece where
  | text (s : String)
  | field (key : Field)
  deriving Repr, Inhabited

abbrev Template := List Piece

private def flush (s : String) (acc : Template) : Template :=
  if s.isEmpty then acc else .text s :: acc

/-- Scan left to right. Escaped braces produce text, never another substitution. -/
private def scan (acc : Template) (s : String) : List Char → Template
  | [] => (flush s acc).reverse
  | '{' :: '{' :: cs => scan acc (s.push '{') cs
  | '}' :: '}' :: cs => scan acc (s.push '}') cs
  | '{' :: '}' :: cs => scan (.field .path :: flush s acc) "" cs
  | '{' :: '/' :: '}' :: cs => scan (.field .name :: flush s acc) "" cs
  | '{' :: '/' :: '/' :: '}' :: cs => scan (.field .dir :: flush s acc) "" cs
  | '{' :: '.' :: '}' :: cs => scan (.field .pathStem :: flush s acc) "" cs
  | '{' :: '/' :: '.' :: '}' :: cs => scan (.field .nameStem :: flush s acc) "" cs
  | c :: cs => scan acc (s.push c) cs

def parse (s : String) : Template := scan [] "" s.toList

def hasField (t : Template) : Bool :=
  t.any fun | .text _ => false | .field _ => true

def withSep (sep s : String) : String :=
  if sep == "/" then s else s.replace "/" sep

/-- The last dot separates the extension unless it starts the whole basename. -/
def stem (name : String) : String :=
  if name == ".." then name else
  match name.toList.reverse.dropWhile (· != '.') with
  | '.' :: h :: t => String.ofList ((h :: t).reverse)
  | _ => name

structure Views where
  path : String
  name : String
  dir : String
  pathStem : String
  nameStem : String
  deriving Inhabited

def views (sep : String) (e : Entry) : Views :=
  let pref := (e.path.dropEnd e.name.length).toString
  let ds := (pref.splitOn "/").filter (fun p => !p.isEmpty && p != ".")
  let joined := String.intercalate "/" ds
  let normDir := if pref.startsWith "/" then "/" ++ joined else joined
  let dir := if normDir.isEmpty then "." else if pref.startsWith "./" then "./" ++ normDir else normDir
  let st := stem e.name
  ⟨withSep sep e.path, e.name, withSep sep dir, withSep sep (joinPath normDir st), st⟩

def Views.get (v : Views) : Field → String
  | .path => v.path
  | .name => v.name
  | .dir => v.dir
  | .pathStem => v.pathStem
  | .nameStem => v.nameStem

def expand (v : Views) (t : Template) : String :=
  t.foldl (fun s p => match p with
    | .text a => s ++ a
    | .field k => s ++ v.get k) ""

end FdFind.OutTemplate
