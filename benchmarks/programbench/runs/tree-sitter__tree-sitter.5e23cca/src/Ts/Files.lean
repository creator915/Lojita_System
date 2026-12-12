import Ts.Types
namespace Ts.Files
open Ts.Types

def cause (what why : String) := what ++ "\n\nCaused by:\n    " ++ why.replace "\n" "\n    "

def inSet (c : Char) : Chars → Bool
  | a::'-'::b::xs => (a ≤ c && c ≤ b) || inSet c xs
  | a::xs => c == a || inSet c xs
  | [] => false

def glob : Nat → Chars → Chars → Bool
  | 0, _, _ => false
  | _+1, [], xs => xs.isEmpty
  | n+1, '*'::'*'::'/'::p, xs =>
    glob n p xs || (xs.zipIdx.any fun (x,i) => x == '/' && glob n p (xs.drop (i+1)))
  | n+1, '*'::p, xs => glob n p xs || (!xs.isEmpty && xs.head? != some '/' && glob n ('*'::p) (xs.drop 1))
  | n+1, '?'::p, x::xs => x != '/' && glob n p xs
  | n+1, '['::p, x::xs =>
    let vs := p.takeWhile (· != ']')
    let inside := if vs.head? == some '!' then !inSet x (vs.drop 1) else inSet x vs
    inside && glob n (p.drop (vs.length+1)) xs
  | n+1, a::p, b::xs => a == b && glob n p xs
  | _, _, _ => false

def expand (c : Ctx) (s : String) : Except Out (List String) := do
  if c.exists s && s != "" then return [s]
  let invalid := fun i msg => error (cause ("Invalid glob pattern " ++ s)
    ("Pattern syntax error near position " ++ toString (i : Nat) ++ ": " ++ msg))
  if s.contains '[' && !s.contains ']' then throw (invalid (s.toList.idxOf '[') "invalid range pattern")
  if s.contains "**" then
    let mut pos := 0
    for part in s.splitOn "/" do
      if part.contains "**" && part != "**" then
        if part.contains "***" then throw (invalid (pos+2) "wildcards are either regular `*` or recursive `**`")
        throw (invalid (if part.startsWith "**" then pos+2 else pos) "recursive wildcards must form a single path component")
      pos := pos + part.length + 1
  if !(s.contains '*' || s.contains '?' || s.contains '[') then return []
  let p := (norm s).toList
  let all := c.files.map Prod.fst ++ c.dirs
  let matched := all.filter fun x => !x.isEmpty && glob (p.length+x.length+2) p x.toList
  return (matched.mergeSort (· ≤ ·)).map fun x => if s.startsWith "/" then c.abs x else x

def fetchTest (c : Ctx) : Except Out Unit := do
  if !c.isDir "test/corpus" then
    throw (error ("Test corpus directory not found in current directory, see " ++
      "https://tree-sitter.github.io/tree-sitter/creating-parsers/5-writing-tests"))
  let corpus := c.files.filter (fun f => f.1.startsWith "test/corpus/")
  let count := corpus.foldl (fun n f => n + ((f.2.splitOn "\n").filter (fun line => (trim line).startsWith "===")).length / 2) 0
  let num := c.get "test-number"
  if count == 0 || count < num.toNat?.getD 0 then throw (error ("Failed to fetch contents of test #" ++ num))

def paths (c : Ctx) : Except Out (Option (List String)) := do
  if c.has "test-number" then
    fetchTest c
    return none
  if let some file := c.opts.lookup "paths" then
    let some data := c.read file | throw (error (cause ("Failed to read paths file " ++ file)
      (if c.isDir file then "Is a directory (os error 21)" else enoent)))
    let ps := trim data
    return some (if ps.isEmpty then [] else ps.replace "\r\n" "\n" |>.splitOn "\n")
  let args := if c.cmd == "query" then c.paths.drop 1 else c.paths
  if args.isEmpty then return none
  let matched := (← args.mapM (expand c)).flatten
  if matched.isEmpty then throw (error "No files were found at or matched by the provided pathname/glob")
  return some matched

def validRange (s : String) :=
  match s.splitOn ":" with
  | a::b::_ => a.toNat?.isSome && b.toNat?.isSome
  | _ => false

def checkRanges (c : Ctx) : Except Out Unit := do
  for k in ["byte-range","row-range","containing-byte-range","containing-row-range"] do
    if let some s := c.opts.lookup k then
      if !validRange s then throw (error ("Invalid range '" ++ s ++ "', expected 'start:end'"))

end Ts.Files
