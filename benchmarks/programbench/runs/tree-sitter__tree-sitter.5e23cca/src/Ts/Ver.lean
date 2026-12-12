import Ts.Types
namespace Ts.Ver
open Ts.Types

structure Version where
  major : Nat
  minor : Nat
  patch : Nat
  pre : List String := []
  build : List String := []

def Version.showPart (mark : String) (parts : List String) : String :=
  if parts.isEmpty then "" else mark ++ String.intercalate "." parts

def Version.format (v : Version) :=
  toString v.major ++ "." ++ toString v.minor ++ "." ++ toString v.patch ++
  showPart "-" v.pre ++ showPart "+" v.build

def limit : Nat := 18446744073709551616

def Version.bump (v : Version) (kind : String) : Version :=
  match kind with
  | "major" => ⟨(v.major+1) % limit, 0, 0, v.pre, v.build⟩
  | "minor" => ⟨v.major, (v.minor+1) % limit, 0, v.pre, v.build⟩
  | _ => ⟨v.major, v.minor, (v.patch+1) % limit, v.pre, v.build⟩

def unexpected (rest : Chars) (part : String) (after := false) :=
  match rest with
  | [] => "unexpected end of input while parsing " ++ part
  | c::_ =>
    let ch := match c with
      | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r"
      | '\'' => "\\'" | '\\' => "\\\\" | _ => String.singleton c
    "unexpected character '" ++ ch ++ (if after then "' after " else "' while parsing ") ++ part

def number (xs : Chars) (name : String) (dot : Bool) : Except String (Nat × Chars) := do
  let part := name ++ " version number"
  let ds := xs.takeWhile Char.isDigit
  if ds.isEmpty then throw (unexpected xs part)
  if ds.head? == some '0' && ds.length > 1 then throw ("invalid leading zero in " ++ part)
  let n := if ds.length > 20 then limit else (String.ofList ds).toNat?.getD limit
  if n >= limit then throw ("value of " ++ part ++ " exceeds u64::MAX")
  let rest := xs.drop ds.length
  if dot then
    let '.'::tail := rest | throw (unexpected rest part true)
    return (n,tail)
  return (n,rest)

def identifiers (xs : Chars) (pre : Bool) : Except String (List String × Chars) := do
  let name := if pre then "pre-release identifier" else "build metadata"
  let cs := xs.takeWhile fun ch => ch.isAlphanum || ch == '-' || ch == '.'
  let ids := (String.ofList cs).splitOn "."
  for s in ids do
    if s.isEmpty then throw ("empty identifier segment in " ++ name)
    if pre && s.startsWith "0" && s.length > 1 && s.toList.all Char.isDigit then
      throw ("invalid leading zero in " ++ name)
  let rest := xs.drop cs.length
  if !rest.isEmpty && !(pre && rest.head? == some '+') then throw (unexpected rest name true)
  return (ids,rest)

def semver (s : String) : Except String Version := do
  if s.isEmpty then throw "empty string, expected a semver version"
  let (major,xs) ← number s.toList "major" true
  let (minor,xs) ← number xs "minor" true
  let (patch,xs) ← number xs "patch" false
  let (pre,xs) ← match xs with
    | '-'::rest => identifiers rest true
    | _ => pure ([],xs)
  let build ← match xs with
    | '+'::rest => do pure (← identifiers rest false).1
    | [] => pure []
    | _ => throw (unexpected xs "patch version number" true)
  return { major, minor, patch, pre, build }

-- Numeric identifiers have no length bound. Compare significant digits first.
def cmpIds : List String → List String → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a::as, b::bs =>
    if a == b then cmpIds as bs else
    match a.toList.all Char.isDigit, b.toList.all Char.isDigit with
    | true, false => .lt
    | false, true => .gt
    | false, false => compare a b
    | true, true =>
      let x := (a.dropWhile (· == '0')).toString
      let y := (b.dropWhile (· == '0')).toString
      if x == y then compare a.length b.length
      else if x.length != y.length then compare x.length y.length
      else compare x y

def Version.cmp (a b : Version) : Ordering :=
  if a.major != b.major then compare a.major b.major
  else if a.minor != b.minor then compare a.minor b.minor
  else if a.patch != b.patch then compare a.patch b.patch
  else if a.pre == b.pre then cmpIds a.build b.build
  else if a.pre.isEmpty then .gt
  else if b.pre.isEmpty then .lt
  else cmpIds a.pre b.pre

-- Store the actual string boundaries: editing metadata must not reserialize
-- the user's JSON or change unrelated occurrences of the old version.
structure Slot where
  value : String
  start : Chars
  rest : Chars

def location (src : String) (rest : Chars) : String :=
  let consumed := (src.take (src.length - rest.length)).toString
  let lines := consumed.splitOn "\n"
  let col := (lines.getLast?.getD "").utf8ByteSize
  " at line " ++ toString lines.length ++ (if col == 0 then "" else " column " ++ toString col)

def problem (src : String) (xs : Chars) (msg : String) :=
  msg ++ location src (xs.drop 1)

def required : String → List String
  | "root" => ["grammars", "metadata"]
  | "versionRoot" => ["metadata"]
  | "grammar" => ["name", "scope"]
  | "metadata" => ["version"]
  | _ => []

def field : String → String → String
  | "root", "grammars" => "grammars"
  | "versionRoot", "metadata" | "root", "metadata" => "metadata"
  | "root", "bindings" => "bindings"
  | "metadata", "version" => "version"
  | "package", "version" => "packageVersion"
  | "grammar", "name" | "grammar", "scope" | "grammar", "path" => "string"
  | "grammar", "file-types" => "strings"
  | _, _ => ""

def element : String → String
  | "grammars" => "grammar"
  | "strings" => "string"
  | _ => ""

def expected : String → String
  | "root" => "struct TreeSitterJSON"
  | "metadata" => "struct Metadata"
  | "grammar" => "struct Grammar"
  | "bindings" => "struct Bindings"
  | "version" => "semver version"
  | "string" => "a string"
  | "strings" | "grammars" => "a sequence"
  | _ => ""

def describe : J → String
  | .str s => "string " ++ quote s
  | .null => "null"
  | .num s => (if s.contains '.' then "floating point" else "integer") ++ " `" ++ s ++ "`"
  | .bool b => "boolean `" ++ toString b ++ "`"
  | .obj _ => "map"
  | .arr _ => "sequence"

abbrev Scan := String → Chars → Except String (Option Slot × Chars)

def members (src : String) (parse : Scan) (role : String) (obj : Bool) :
    Nat → List String → Option Slot → Chars → Except String (Option Slot × Chars)
  | 0, _, _, _ => .error "too many entries"
  | n+1, keys, slot, xs => do
    let close := if obj then '}' else ']'
    let kind := if obj then "object" else "list"
    let xs := skipWS xs
    let some ch := xs.head? | throw (problem src xs ("EOF while parsing " ++ (if obj then "an " else "a ") ++ kind))
    if ch == close then
      for k in required role do
        if !keys.contains k then throw (problem src xs ("missing field `" ++ k ++ "`"))
      return (slot,xs.drop 1)
    let (key,ys) ← if obj then do
        let '"'::tail := xs | throw (problem src xs "key must be a string")
        let some (key,rest) := parseString "" tail
          | throw (locationError src)
        let zs := skipWS rest
        let ':'::zs := zs | throw (problem src zs "expected `:`")
        if keys.contains key && field role key != "" then
          throw ("duplicate field `" ++ key ++ "`" ++ location src rest)
        pure (key,zs)
      else pure ("",xs)
    let (found,rest) ← parse (if obj then field role key else element role) ys
    let slot := found.orElse (fun _ => slot)
    let zs := skipWS rest
    let some sep := zs.head? | throw (problem src zs ("EOF while parsing " ++ (if obj then "an " else "a ") ++ kind))
    let keys := if obj then key::keys else keys
    if sep == close then return ← members src parse role obj n keys slot zs
    if sep != ',' then
      throw (problem src zs ("expected `,` or `" ++ String.singleton close ++ "`"))
    let tail := skipWS (zs.drop 1)
    if tail.head? == some close then throw (problem src tail "trailing comma")
    members src parse role obj n keys slot tail
where
  locationError (s : String) := "EOF while parsing a string" ++ location s []

def scan (src : String) : Nat → Scan
  | 0, _, xs => .error (problem src xs "recursion limit exceeded")
  | n+1, role, input => do
    let xs := skipWS input
    let some ch := xs.head? | throw (problem src xs "EOF while parsing a value")
    let want := expected role
    if ch == '{' || ch == '[' then
      let obj := ch == '{'
      if want != "" && !(if obj then want.startsWith "struct" else want == "a sequence") then
        throw (problem src xs ("invalid type: " ++ (if obj then "map" else "sequence") ++
          ", expected " ++ want))
      return ← members src (scan src n) role obj 100000 [] none (xs.drop 1)
    let some (j,rest) := parseValue 2 xs | do
      if ch == '"' then throw ("EOF while parsing a string" ++ location src [])
      if ['n','t','f'].contains ch then
        let word := if ch == 'n' then "null" else if ch == 't' then "true" else "false"
        let suffix := xs.drop ((xs.zip word.toList).takeWhile fun (a,b) => a == b).length
        throw (problem src suffix (if suffix.isEmpty then "EOF while parsing a value" else "expected ident"))
      throw (problem src xs "expected value")
    if want != "" && !((role == "version" || role == "string") &&
        (match j with | .str _ => true | _ => false)) then
      throw ("invalid type: " ++ describe j ++ ", expected " ++ want ++ location src rest)
    if role == "version" || role == "packageVersion" then
      if let .str s := j then
        if role == "version" then
          if let .error msg := semver s then throw (msg ++ location src rest)
        return (some ⟨s,xs,rest⟩, rest)
    return (none,rest)

def findSlot (src role : String) : Except String (Option Slot) := do
  let (slot,rest) ← scan src 128 role src.toList
  let tail := skipWS rest
  if !tail.isEmpty then throw (problem src tail "trailing characters")
  return slot

def replaceSlot (src : String) (slot : Slot) (next : String) :=
  (src.take (src.length - slot.start.length)).toString ++ quote next ++ String.ofList slot.rest

-- The release updater works line by line; no reserialization of manifests.
def updateJSONLine (line next : String) : Option String := do
  let sep := "\"version\":"
  let first::rest := line.splitOn sep | return line
  if rest.isEmpty then return line
  let tail := String.intercalate sep rest
  let left::old::post := tail.splitOn "\"" | none
  return first ++ sep ++ left ++ quote next ++ String.intercalate "\"" post

def rewrite (file src next : String) : Option String := do
  let lines := (src.replace "\r\n" "\n").splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let updated ← lines.mapM fun l =>
    if file == "Makefile" then some (if l.startsWith "VERSION" then "VERSION := " ++ next else l)
    else if file.endsWith ".toml" then some (if l.startsWith "version =" then "version = " ++ quote next else l)
    else updateJSONLine l next
  return String.intercalate "\n" updated ++ "\n"

def notice (old next : Version) : String :=
  let delta := old.format ++ " to " ++ next.format
  match old.cmp next with
  | .eq => "Keeping version " ++ old.format ++ "\n"
  | .lt => "Bumping version " ++ delta ++ "\n"
  | .gt => warning "New version is lower than current!" ++ warning ("Reverting version " ++ delta)

-- A missing Makefile does not roll back the successful writes.
def update (c : Ctx) (_slot : Slot) (old next : Version) : Out := Id.run do
  let mut writes := []
  let mut failures := ""
  for file in ["tree-sitter.json","Cargo.toml","package.json","pyproject.toml","Makefile"] do
    let path := join (c.get "grammar-path" c.cwd) file
    if let some src := c.read path then
      let some body := rewrite file src next.format | return {
        code := 101, writes := writes.reverse
        stderr := notice old next ++ "\nthread 'main' (7) panicked at crates/cli/src/version.rs:247:60:\ncalled `Option::unwrap()` on a `None` value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
      writes := (path,body) :: writes
    else if file == "Makefile" || c.isDir path then
      let msg := if c.isDir path then "Is a directory (os error 21)" else enoent
      failures := failures ++ "Failed to update " ++ path ++ ":\n" ++ msg ++ "\n\n"
  let out : Out := if failures.isEmpty then {} else
    error ("Failed to update one or more files:\n\n" ++ failures)
  return {out with stderr := notice old next ++ out.stderr, writes := writes.reverse}

def execute (c : Ctx) (explicitVersion : Option Version) : Out := Id.run do
  let file := join (c.get "grammar-path") "tree-sitter.json"
  let some src := c.read file | return error (if c.isDir file then "Is a directory (os error 21)" else enoent)
  match findSlot src "root" with
  | .error msg => return error msg
  | .ok none => return error "missing field `version`"
  | .ok (some slot) =>
    match semver slot.value with
    | .error msg => return error msg
    | .ok old =>
      if let some next := explicitVersion then return update c slot old next
      if c.has "bump" then return update c slot old (old.bump (c.get "bump"))
      return {stderr := "Current version: " ++ old.format ++ "\n"}

def run (c : Ctx) : Out :=
  match c.paths with
  | [] => execute c none
  | arg::_ =>
    match semver arg with
    | .ok v => execute c (some v)
    | .error msg =>
      {code := 2, stderr := "error: invalid value '" ++ arg ++ "' for '[VERSION]': " ++
        msg ++ "\n\nFor more information, try '--help'.\n"}

end Ts.Ver
