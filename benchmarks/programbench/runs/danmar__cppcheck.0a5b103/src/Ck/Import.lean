import Ck.Base
namespace Ck.Import
open Ck.Base

private abbrev Chars := List Char

private inductive Json where
  | str (s : String)
  | arr (xs : List Json)
  | obj (fields : List (String × Json))
  | atom

private def hex4 (a b c d : Char) : Option Nat := do
  let mut n := 0
  for x in [a,b,c,d] do
    let k := x.toLower.toNat
    if x.isDigit then n := n*16 + (k-48)
    else if 97 ≤ k && k ≤ 102 then n := n*16 + (k-87)
    else failure
  return n

private def quoted (acc : String) : Chars → Option (String × Chars)
  | [] => none
  | '"' :: xs => some (acc, xs)
  | '\\' :: 'u' :: a :: b :: c :: d :: xs => do
    let n ← hex4 a b c d
    if 0xd800 ≤ n && n ≤ 0xdbff then
      let '\\' :: 'u' :: e :: f :: g :: h :: ys := xs | failure
      let m ← hex4 e f g h
      guard (0xdc00 ≤ m && m ≤ 0xdfff)
      quoted (acc.push (Char.ofNat (65536 + (n-0xd800)*1024 + (m-0xdc00)))) ys
    else
      guard (n < 0xdc00 || n > 0xdfff)
      quoted (acc.push (Char.ofNat n)) xs
  | '\\' :: x :: xs => do
    let c ← [('n','\n'),('r','\r'),('t','\t'),('b','\x08'),('f','\x0c'),
      ('"','"'),('\\','\\'),('/','/')].lookup x
    quoted (acc.push c) xs
  | x :: xs => if x.toNat < 32 then none else quoted (acc.push x) xs

private def ws (xs : Chars) := xs.dropWhile Char.isWhitespace

private def digits (xs : Chars) : Option Chars := do
  guard (xs.head?.any Char.isDigit)
  return xs.dropWhile Char.isDigit

private def number (cs : Chars) : Option Chars := do
  let xs := if cs.head? == some '-' then cs.tail else cs
  let mut ys ← if xs.head? == some '0' then some xs.tail else digits xs
  if ys.head? == some '.' then ys ← digits ys.tail
  if ys.head?.map Char.toLower == some 'e' then
    ys := ys.tail
    if ys.head? == some '-' || ys.head? == some '+' then ys := ys.tail
    ys ← digits ys
  return ys

-- Arrays and objects share a tail-recursive comma-list parser.
private def items (read : Chars → Option (Json × Chars)) (obj : Bool)
    (acc : List (String × Json)) : Nat → Chars → Option (Json × Chars)
  | 0, _ => none
  | n+1, cs => do
    let stop := if obj then '}' else ']'
    let xs := ws cs
    if acc.isEmpty && xs.head? == some stop then
      return (if obj then .obj [] else .arr [], xs.tail)
    let (key, rest) ← if obj then do
        let '"' :: raw := xs | failure
        let (k, tail) ← quoted "" raw
        let ':' :: tail := ws tail | failure
        pure (k, ws tail)
      else pure ("", xs)
    let (v, tail) ← read rest
    let pairs := (key,v) :: acc
    let c :: tail := ws tail | failure
    if c == ',' then items read obj pairs n tail
    else
      guard (c == stop)
      return (if obj then .obj pairs.reverse else .arr (pairs.reverse.map Prod.snd), tail)

private def json : Nat → Chars → Option (Json × Chars)
  | 0, _ => none
  | n+1, cs => do
    match cs with
    | '"' :: xs =>
      let (s, rest) ← quoted "" xs
      return (.str s, rest)
    | '[' :: xs => items (json n) false [] n xs
    | '{' :: xs => items (json n) true [] n xs
    | 't'::'r'::'u'::'e'::xs | 'n'::'u'::'l'::'l'::xs
    | 'f'::'a'::'l'::'s'::'e'::xs => return (.atom, xs)
    | _ => return (.atom, ← number cs)

private def resolve (base path : String) : String :=
  let p := slash path
  if p.toList[1]? == some ':' then normalize p else joinPath base p

private def defineValue (v : String) := if v.contains '=' then v else v ++ "=1"

private def words (s : String) : List String := Id.run do
  let mut out := []
  let mut word := ""
  let mut q := none
  let mut esc := false
  for c in s.toList do
    if esc then
      if !c.isWhitespace && !['"', '\'', '\\'].contains c then word := word.push '\\'
      word := word.push c
      esc := false
    else if c == '\\' && q != some '\'' then esc := true
    else if q == some c then q := none
    else if q.isNone && (c == '"' || c == '\'') then q := some c
    else if q.isNone && c.isWhitespace then
      if !word.isEmpty then out := word :: out
      word := ""
    else word := word.push c
  if !word.isEmpty then out := word :: out
  return out.reverse

private def flags (cwd : String) (args : List String) : Files := Id.run do
  let mut out := []
  let mut pending := ""
  for arg in args do
    let mut k := pending
    let mut v := arg
    pending := ""
    if k.isEmpty then
      if arg.startsWith "-std=" || arg.startsWith "/std:" then
        out := ("std", skip arg 5) :: out
        continue
      if arg == "-x" then pending := "language"; continue
      if arg == "-isystem" || arg == "-iquote" then pending := "I"; continue
      if !["-I","-D","-U","/I","/D","/U"].contains (arg.take 2).toString then continue
      k := skip (arg.take 2).toString 1
      v := skip arg 2
      if v.isEmpty then pending := k; continue
    if k == "D" then v := defineValue v
    if k == "I" then v := resolve cwd v
    out := (k,v) :: out
  return out.reverse

private def field (fs : List (String × Json)) (k : String) : Except String String :=
  let msg := "'" ++ k ++ "' field in compilation database entry "
  match fs.lookup k with
  | none => .error (msg ++ "missing")
  | some (.str s) => .ok s
  | _ => .error (msg ++ "is not a string")

private def database (src : String) : Except String Project := do
  let bad := "compilation database is not a JSON array"
  let some (.arr rows, rest) := json (src.length + 1) (ws src.toList) | throw bad
  unless (ws rest).isEmpty do throw bad
  let mut paths := []
  let mut options := []
  let mut notices := ""
  for row in rows do
    let .obj fs := row | throw "compilation database entry is not a JSON object"
    let cwd ← field fs "directory"
    let args ← match fs.lookup "arguments" with
      | some (.arr xs) => pure (xs.filterMap fun
        | .str s => some s
        | _ => none)
      | some _ => throw "'arguments' field in compilation database entry is not a JSON array"
      | none => do
        unless (fs.lookup "command").isSome do
          throw "no 'arguments' or 'command' field found in compilation database entry"
        pure (words (← field fs "command"))
    let some (.str file) := fs.lookup "file" |
      notices := notices ++ "cppcheck: error: skip compilation database entry because it does not have a proper 'file' field\n"
      continue
    paths := resolve cwd file :: paths
    options := (flags cwd args).reverse ++ options
  return { paths := paths.reverse, options := options.reverse, notices }

private def decodeXml (s : String) : String :=
  ((((s.replace "&quot;" "\"").replace "&apos;" "'").replace "&lt;" "<").replace "&gt;" ">").replace "&amp;" "&"

private def attr (tag key : String) : String := Id.run do
  let s := ((tag.replace "\t" " ").replace "\n" " ").replace "\r" " "
  for part in (s.splitOn (" " ++ key)).tail do
    let a := clean part
    if !a.startsWith "=" then continue
    let b := clean (skip a 1)
    for q in ["\"", "'"] do
      if b.startsWith q then return decodeXml (before (skip b 1) q)
  return ""

private def xml (ext base src : String) : Except String Project := do
  let name := match ext with
    | "cppcheck" => "Cppcheck GUI"
    | "vcxproj" => "Visual Studio"
    | _ => "Borland"
  let bad := name ++ " project file is not a valid XML - XML_ERROR_"
  if src.isEmpty then throw (bad ++ "EMPTY_DOCUMENT")
  if !src.startsWith "<" then throw (bad ++ "PARSING_TEXT")
  let mut stack : List String := []
  let mut paths := []
  let mut opts := []
  let mut seen := false
  let mut comment := false
  for chunk in (src.splitOn "<").tail do
    if comment || chunk.startsWith "!--" then
      comment := !(chunk.contains "-->")
      continue
    if !chunk.contains '>' then throw (bad ++ "PARSING_ELEMENT")
    let raw := clean (before chunk ">")
    if raw.startsWith "?" || raw.startsWith "!" then continue
    if raw.startsWith "/" then
      if stack.head? != some (clean (skip raw 1)) then throw (bad ++ "MISMATCHED_ELEMENT")
      stack := stack.tail
      continue
    let tag := String.ofList (raw.toList.takeWhile fun c => !c.isWhitespace && c != '/')
    if tag.isEmpty then throw (bad ++ "PARSING")
    if ext == "cppcheck" && !seen && tag != "project" then
      throw "Cppcheck GUI project file has no XML root node"
    seen := true
    let body := decodeXml (clean (after chunk ">"))
    let parent := stack.headD ""
    if !raw.endsWith "/" then stack := tag :: stack
    match ext with
    | "cppcheck" =>
      let v := attr raw "name"
      match parent, tag with
      | "paths", "dir" => if v != "" then paths := resolve base v :: paths
      | "includedir", "dir" => opts := ("I", resolve base v) :: opts
      | "exclude", "path" | "ignore", "path" => opts := ("i", resolve base v) :: opts
      | "defines", "define" => opts := ("D", defineValue v) :: opts
      | "undefines", "undefine" => opts := ("U", if v.isEmpty then body else v) :: opts
      | "libraries", "library" => opts := ("library", body) :: opts
      | _, "importproject" => if !body.isEmpty then opts := ("importproject",resolve base body) :: opts
      | _, "platform" => if !body.isEmpty then opts := ("platform",body) :: opts
      | _, _ => pure ()
    | "vcxproj" =>
      if tag == "ClCompile" then
        let file := attr raw "Include"
        if file != "" then paths := resolve base file :: paths
      if tag == "PreprocessorDefinitions" || tag == "AdditionalIncludeDirectories" then
        for item in body.splitOn ";" do
          let v := clean item
          if v.isEmpty || v.startsWith "%(" then continue
          if tag == "PreprocessorDefinitions" then opts := ("D", defineValue v) :: opts
          else opts := ("I", resolve base v) :: opts
    | _ =>
      if tag == "FILE" then
        let file := attr raw "FILENAME"
        if [".c",".cpp",".cxx",".cc"].any (file.toLower.endsWith ·) then
          paths := resolve base file :: paths
      if tag == "INCLUDEPATH" || tag == "USERDEFINES" then
        for v in (attr raw "value").splitOn ";" do
          if v.isEmpty then continue
          if tag == "USERDEFINES" then opts := ("D", defineValue v) :: opts
          else opts := ("I", resolve base v) :: opts
  if comment then throw (bad ++ "PARSING_COMMENT")
  if !stack.isEmpty then throw (bad ++ "MISMATCHED_ELEMENT")
  if !seen then throw (bad ++ "EMPTY_DOCUMENT")
  return { paths := paths.reverse, options := opts.reverse }

private def solution (base src : String) : Except String Project := do
  let lines := src.splitOn "\n"
  if src == "" then throw "Visual Studio solution file is empty"
  unless (lines.headD "").startsWith "Microsoft Visual Studio Solution File, Format Version " do
    throw "Visual Studio solution file header not found"
  let mut paths := []
  for line in lines do
    if (clean line).startsWith "Project(" then
      let some file := (line.splitOn "\"")[5]? | continue
      if file.toLower.endsWith ".vcxproj" then paths := resolve base file :: paths
  if paths.isEmpty then throw "no projects found in Visual Studio solution file"
  return { paths := paths.reverse }

def parseProject (path src : String) : Except String Project := do
  let err := "cppcheck: error: "
  let fail := err ++ "failed to load project '" ++ path ++ "'. "
  let ext := ((path.splitOn ".").getLast?.getD "").toLower
  let src := clean (if src.startsWith "\uFEFF" then skip src 1 else src)
  let result ← match ext with
    | "json" => pure (database src)
    | "cppcheck" | "vcxproj" | "bpr" => pure (xml ext (dir path) src)
    | "sln" => pure (solution (dir path) src)
    | _ => throw (fail ++ "The format is unknown.\n")
  match result with
  | .ok p => return p
  | .error e => throw (err ++ e ++ "\n" ++ fail ++ "An error occurred.\n")

end Ck.Import
