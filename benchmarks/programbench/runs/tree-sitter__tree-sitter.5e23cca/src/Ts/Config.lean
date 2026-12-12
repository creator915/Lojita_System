import Ts.Types
namespace Ts.Config
open Ts.Types

private def typeError (j : J) (expected : String) : String :=
  let actual := match j with
    | .null => "null"
    | .obj _ => "map"
    | .arr _ => "sequence"
    | .str s => "string " ++ quote s
    | .bool b => "boolean `" ++ toString b ++ "`"
    | .num n =>
      (if n.toList.any (fun ch => ".eE".toList.contains ch) then "floating point" else "integer") ++
        " `" ++ n ++ "`"
  "invalid type: " ++ actual ++ ", expected " ++ expected

private def checkVersion (s : String) : Except String Unit := do
  if s.isEmpty then throw "empty string, expected a semver version"
  let mut rest := s.toList
  for part in ["major","minor","patch"] do
    let label := part ++ " version number"
    let digits := rest.takeWhile Char.isDigit
    let unexpected := fun (cs : Chars) => match cs with
      | [] => "unexpected end of input"
      | x::_ => "unexpected character '" ++ String.singleton x ++ "'"
    if digits.isEmpty then throw (unexpected rest ++ " while parsing " ++ label)
    if digits.length > 1 && digits.head? == some '0' then
      throw ("invalid leading zero in " ++ label)
    rest := rest.drop digits.length
    if part != "patch" then
      if rest.head? != some '.' then throw (unexpected rest ++ " while parsing " ++ label)
      rest := rest.drop 1
    else if !rest.isEmpty && rest.head? != some '-' && rest.head? != some '+' then
      throw (unexpected rest ++ " after " ++ label)

-- A manifest is decoded as a typed record in source order. The config file,
-- on the other hand, is first read as untyped JSON and checked afterwards.
private def fieldType (parent k : String) : String :=
  match parent with
  | "TreeSitterJSON" => match k with
    | "grammars" => "grammars"
    | "metadata" => "Metadata"
    | "$schema" => "optional"
    | "bindings" => "Bindings"
    | _ => ""
  | "grammars" => "Grammar"
  | "Grammar" => match k with
    | "name" | "scope" => "string"
    | "path" => "path"
    | "file-types" => "types"
    | "camelcase" | "content-regex" | "first-line-regex" | "injection-regex" => "optional"
    | "highlights" | "injections" | "locals" | "tags" | "external-files" => "paths"
    | _ => ""
  | "types" => "string"
  | "Metadata" => match k with
    | "version" => "version"
    | "description" | "license" => "optional"
    | "authors" => "authors"
    | "links" => "Links"
    | _ => ""
  | "authors" => "Author"
  | "Author" => match k with
    | "name" => "string"
    | "email" | "url" => "optional"
    | _ => ""
  | "Bindings" => if ["c","go","node","python","rust","swift","zig"].contains k then "bool" else ""
  | _ => ""

private def isString : J → Bool | .str _ => true | _ => false

private def validate (ty : String) (j : J) : Except String Unit := do
  match ty, j with
  | "", _ => pure ()
  | "version", .str s => checkVersion s
  | "version", _ => throw (typeError j "semver version")
  | "bool", .bool _ => pure ()
  | "bool", _ => throw (typeError j "a boolean")
  | "optional", .null | "path", .null | "types", .null | "paths", .null
  | "authors", .null | "Links", .null => pure ()
  | "optional", .str _ | "string", .str _ | "path", .str _ | "paths", .str _ => pure ()
  | "optional", _ | "string", _ => throw (typeError j "a string")
  | "path", _ => throw (typeError j "path string")
  | "paths", v =>
    if !(match v with | .arr xs => xs.all isString | _ => false) then
      throw "data did not match any variant of untagged enum PathsJSON"
  | "types", .arr _ | "grammars", .arr _ | "authors", .arr _ => pure ()
  | "types", _ | "grammars", _ | "authors", _ => throw (typeError j "a sequence")
  | _, .obj _ =>
    let required := match ty with
      | "TreeSitterJSON" => ["grammars","metadata"]
      | "Grammar" => ["name","scope"]
      | "Metadata" => ["version"]
      | "Author" => ["name"]
      | _ => []
    for key in required do
      if !j.has key then throw ("missing field `" ++ key ++ "`")
  | _, .arr xs =>
    let n := match ty with | "TreeSitterJSON" => 4 | "Grammar" => 14 | "Metadata" => 6 | _ => 3
    throw (s!"invalid length {xs.length}, expected struct {ty} with {n} elements")
  | _, _ => throw (typeError j ("struct " ++ ty))

-- Diagnostics use UTF-8 byte columns, with EOF pointing at the final byte.
private def location (src tail : Chars) (msg : String) : String :=
  let read := src.take (src.length - tail.length)
  let (line,col) := read.foldl (fun (l,c) ch =>
    if ch == '\n' then (l+1,0) else (l,c+ch.utf8Size)) (1,0)
  s!"{msg} at line {line} column {col}"

private def scanString (src : Chars) : Chars → Except String Chars
  | [] => .error (location src [] "EOF while parsing a string")
  | '"'::xs => .ok xs
  | '\\'::'u'::a::b::c::d::xs =>
    if [a,b,c,d].all (fun ch => ch.isDigit || ('a' ≤ ch.toLower && ch.toLower ≤ 'f')) then
      scanString src xs
    else .error (location src xs "invalid escape")
  | '\\'::e::xs =>
    if "\"\\/bfnrt".toList.contains e then scanString src xs
    else .error (location src xs "invalid escape")
  | ch::xs =>
    if ch.toNat < 32 then .error (location src xs "control character (\\u0000-\\u001F) found while parsing a string")
    else scanString src xs

private abbrev Reader := String → Chars → Except String (J × Chars)

private def members (src : Chars) (readVal : Reader) (ty : String) (obj : Bool) :
    Nat → List (String × J) → Chars → Except String (J × Chars)
  | 0, _, xs => .error (location src xs "recursion limit exceeded")
  | n+1, acc, input => do
    let xs := skipWS input
    let close := if obj then '}' else ']'
    let eof := location src [] -- delayed until an actual error
    let eofMsg := if obj then "EOF while parsing an object" else "EOF while parsing a list"
    if xs.isEmpty then throw (eof eofMsg)
    if xs.head? == some close then
      if !acc.isEmpty then throw (location src xs.tail "trailing comma")
      return (if obj then .obj [] else .arr [],xs.tail)
    let mut key := ""
    let mut ys := xs
    if obj then
      let '"'::ks := xs | throw (location src xs.tail "key must be a string")
      let rest ← scanString src ks
      let some (k,_) := parseString "" ks | throw (eof "EOF while parsing a string")
      if fieldType ty k != "" && (acc.lookup k).isSome then
        throw (location src rest ("duplicate field `" ++ k ++ "`"))
      let zs := skipWS rest
      if zs.isEmpty then throw (eof eofMsg)
      if zs.head? != some ':' then throw (location src zs.tail "expected `:`")
      key := k
      ys := zs.tail
    let (v,tail) ← readVal (fieldType ty key) ys
    let rest := skipWS tail
    let acc := (key,v)::acc
    if rest.isEmpty then throw (eof eofMsg)
    if rest.head? == some close then
      return (if obj then .obj acc.reverse else .arr (acc.reverse.map Prod.snd),rest.tail)
    if rest.head? != some ',' then
      throw (location src rest.tail (if obj then "expected `,` or `}`" else "expected `,` or `]`"))
    members src readVal ty obj n acc rest.tail

private def atom (src xs : Chars) : Except String (J × Chars) := do
  let some ch := xs.head? | throw (location src [] "EOF while parsing a value")
  if ch == '"' then
    let _ ← scanString src xs.tail
    let some (s,rest) := parseString "" xs.tail | throw (location src [] "EOF while parsing a string")
    return (.str s,rest)
  for (word,val) in [("null",J.null),("false",J.bool false),("true",J.bool true)] do
    if word.toList.head? == some ch then
      let mut rest := xs
      for letter in word.toList do
        if rest.isEmpty then throw (location src [] "EOF while parsing a value")
        if rest.head? != some letter then throw (location src rest.tail "expected ident")
        rest := rest.tail
      return (val,rest)
  if !ch.isDigit && ch != '-' then throw (location src xs.tail "expected value")
  let mut rest := if ch == '-' then xs.tail else xs
  let mut num := if ch == '-' then "-" else ""
  for phase in [0,1,2] do
    let next := rest.headD ' '
    if phase == 1 then
      if next != '.' then continue
      num := num.push next
      rest := rest.tail
    if phase == 2 then
      if next.toLower != 'e' then continue
      num := num.push next
      rest := rest.tail
      if ['+','-'].contains (rest.headD ' ') then
        num := num.push (rest.headD ' ')
        rest := rest.tail
    let ds := rest.takeWhile Char.isDigit
    if ds.isEmpty then
      throw (location src rest.tail (if rest.isEmpty then "EOF while parsing a value" else "invalid number"))
    if phase == 0 && ds.head? == some '0' && ds.length > 1 then
      throw (location src (rest.drop 2) "invalid number")
    num := num ++ String.ofList ds
    rest := rest.drop ds.length
  return (.num num,rest)

private def value (src : Chars) : Nat → Reader
  | 0, _, xs => .error (location src xs "recursion limit exceeded")
  | n+1, ty, input => do
    let xs := skipWS input
    let (j,tail) ← match xs with
      | '{'::ys => members src (value src n) ty true 100000 [] ys
      | '['::ys => members src (value src n) ty false 100000 [] ys
      | _ => atom src xs
    match validate ty j with
    | .error msg =>
      let pos := if msg.startsWith "invalid type: map" || msg.startsWith "invalid type: sequence" then xs.tail else tail
      throw (location src pos msg)
    | .ok _ => return (j,tail)

private def decode (s ty : String) : Except String J := do
  let src := s.toList
  let (j,tail) ← value src 128 ty src
  let rest := skipWS tail
  if !rest.isEmpty then throw (location src rest.tail "trailing characters")
  return j

private def homeDir (c : Ctx) := c.getenv "HOME" c.cwd

private def expand (c : Ctx) (p : String) : String :=
  match p.splitOn "/" with
  | first::rest =>
    if first == "~" || first == "$HOME" then rest.foldl join (homeDir c) else p
  | _ => p

def defaultPath (c : Ctx) : Option String :=
  let xdg := c.getenv "XDG_CONFIG_HOME" (join c.cwd ".config")
  let base := if xdg.startsWith "/" then xdg else join (homeDir c) ".config"
  let paths := match c.env.lookup "TREE_SITTER_DIR" with
    | some d => [join d "config.json"]
    | none => [join base "tree-sitter/config.json",join (homeDir c) ".tree-sitter/config.json"]
  paths.find? c.exists

private def dirNames (c : Ctx) (v : J) : Except Out (List String) := do
  let .arr xs := v | throw (error (typeError v "a sequence"))
  xs.mapM fun x => match x with
    | .str p => .ok (expand c p)
    | _ => .error (error (typeError x "path string"))

def config (c : Ctx) : Except Out (List String) := do
  let some path := (c.opts.lookup "config-path").orElse (fun _ => defaultPath c) | return []
  let some raw := c.read path | do
    let reason := if !path.isEmpty && (path == c.cwd || c.isDir path) then
        "Is a directory (os error 21)" else enoent
    throw (error (reason ++ " (" ++ path ++ ")"))
  match decode raw "" with
  | .error msg => throw (error ("Bad JSON config " ++ path ++ " -- " ++ msg))
  | .ok (.obj fields) =>
    dirNames c ((fields.reverse.lookup "parser-directories").getD (.arr []))
  | .ok (.arr []) => return []
  | .ok (.arr (head::tail)) =>
    let dirs ← dirNames c head
    if !tail.isEmpty then throw (error s!"invalid length {tail.length+1}, expected fewer elements in array")
    return dirs
  | .ok j => throw (error (typeError j "struct Config"))

def noDirs : String :=
  warning ("You have not configured any parser directories!\n" ++
    "Please run `tree-sitter init-config` and edit the resulting\n" ++
    "configuration file to indicate where we should look for\nlanguage grammars.\n")

-- Only immediate tree-sitter-* subdirectories are candidates. Retain the
-- original path spelling and directory traversal order for dump-languages.
private def candidates (c : Ctx) (dir : String) : List String := Id.run do
  if dir.isEmpty then return []
  let key := if dir == c.cwd then "" else norm dir
  let pre := if key.isEmpty then "" else key ++ "/"
  let mut found : List String := []
  for name in c.dirs ++ c.files.map Prod.fst do
    if !name.startsWith (pre ++ "tree-sitter-") then continue
    let part := (((name.drop pre.length).toString.splitOn "/").headD "")
    if !found.contains part then found := part::found
  return found.reverse.map (join dir)

private def fallback (c : Ctx) (root : String) : List (String × J) :=
  match c.json (join root "src/grammar.json") with
  | some obj =>
    match obj.get "name" with
    | .str name => [(root, .obj [("name",.str name),("scope",.str ""),("file-types",.arr [])])]
    | _ => []
  | _ => []

def readRoot (c : Ctx) (root : String) : String × List (String × J) :=
  let file := join root "tree-sitter.json"
  match c.read file with
  | none => ("",fallback c root)
  | some raw =>
    match decode raw "TreeSitterJSON" with
    | .error msg => (warning ("Failed to parse " ++ file ++ " -- " ++ msg),fallback c root)
    | .ok obj =>
      let gs := (obj.get "grammars").items
      if gs.isEmpty then ("",fallback c root)
      else ("",gs.map fun g =>
        let p := g.string "path" "."
        (if p.isEmpty then root ++ "/" else join root p, g))

def discover (c : Ctx) (dirs : List String) : String × List (String × J) :=
  if dirs.isEmpty then (noDirs,[])
  else
    let groups := (dirs.flatMap (candidates c)).map (readRoot c)
    (String.join (groups.map Prod.fst),groups.flatMap Prod.snd)

private def showList (xs : List J) :=
  "[" ++ String.intercalate ", " (xs.map fun v => quote v.asStr) ++ "]"

private def highlights : J → String
  | .arr xs => "Some(" ++ showList xs ++ ")"
  | .str s => "Some([" ++ quote s ++ "])"
  | _ => "None"

-- Invalid regexes are silently omitted by the loader. Check delimiters
-- without interpreting escaped punctuation as regex syntax.
private def validPattern (s : String) : Bool := Id.run do
  if ["*","+","?"].any (fun sub => s.startsWith sub) || ["(?=","(?!","(?<=","(?<!"].any (fun sub => s.contains sub) then return false
  let mut depth := 0
  let mut bracket := false
  let mut escaped := false
  for ch in s.toList do
    if escaped then
      if ch.isDigit && ch != '0' then return false
      escaped := false
    else if ch == '\\' then escaped := true
    else if bracket then bracket := ch != ']'
    else if ch == '[' then bracket := true
    else if ch == '(' then depth := depth + 1
    else if ch == ')' then
      if depth == 0 then return false
      depth := depth - 1
  return !bracket && !escaped && depth == 0

private def regex : J → String
  | .str s => if validPattern s then "Some(Regex(" ++ quote s ++ "))" else "None"
  | _ => "None"

private def dump (pair : String × J) : String :=
  let (p,g) := pair
  "name: " ++ g.string "name" ++ "\nscope: " ++ g.string "scope" ++
  "\nparser: " ++ quote p ++ "\nhighlights: " ++ highlights (g.get "highlights") ++
  "\nfile_types: " ++ showList (g.get "file-types").items ++
  "\ncontent_regex: " ++ regex (g.get "content-regex") ++
  "\ninjection_regex: " ++ regex (g.get "injection-regex") ++ "\n\n"

def run (c : Ctx) : Out :=
  match config c with
  | .error out => out
  | .ok dirs =>
    let (msg,gs) := discover c dirs
    { stderr := msg ++ String.join (gs.map dump) }

end Ts.Config
