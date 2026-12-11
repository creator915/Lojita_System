import Ag.AliasText
namespace Ag.Alias

open Ag.AliasText

structure Entry where
  keyword : String
  template : String
  deriving Repr, BEq, Inhabited

private inductive Value where
  | string (s : String)
  | other (description : String)

private def digitRun (ok : Char → Bool) (s : String) : Bool :=
  !(s == "") && (s.splitOn "_").all fun part => !part.isEmpty && part.toList.all ok

private def unsigned (s : String) : String :=
  if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s

private def decimal (s : String) : Bool :=
  digitRun Char.isDigit s && (s == "0" || !s.startsWith "0")

private def digitsN (s : String) (n : Nat) : Bool := s.length == n && s.toList.all Char.isDigit

private def dateLike (s : String) : Bool :=
  match s.splitOn "-" with
  | [y,m,d] => digitsN y 4 && digitsN m 2 && digitsN d 2 &&
    m ≥ "01" && m ≤ "12" && d ≥ "01" && d ≤ "31"
  | _ => false

private def timeLike (s : String) : Bool :=
  match s.splitOn ":" with
  | [h,m,ss] =>
    let ps := ss.splitOn "."
    let sec := ps[0]?.getD ""
    digitsN h 2 && h ≤ "23" && digitsN m 2 && m ≤ "59" &&
    digitsN sec 2 && sec ≤ "60" && (ps.length == 1 ||
      (ps.length == 2 && digitRun Char.isDigit (ps[1]?.getD "") && !ss.contains '_'))
  | _ => false

private def dateTimeLike (s : String) : Bool := Id.run do
  if dateLike s || timeLike s then return true
  let cs := s.toList
  let some sep := cs[10]? | return false
  if !(sep == 'T' || sep == 't' || sep == ' ') || !dateLike (String.ofList (cs.take 10)) then
    return false
  let clock := cs.drop 11
  let body := clock.takeWhile fun c => c != 'Z' && c != 'z' && c != '+' && c != '-'
  if !timeLike (String.ofList body) then return false
  match clock.drop body.length with
  | [] | ['Z'] | ['z'] => return true
  | sign :: more =>
    if sign != '+' && sign != '-' then return false
    match (String.ofList more).splitOn ":" with
    | [h,m] => return digitsN h 2 && h ≤ "23" && digitsN m 2 && m ≤ "59"
    | _ => return false

private def scalarKind (s : String) : Option String := Id.run do
  if s == "false" || s == "true" then return some ("boolean `" ++ s ++ "`")
  if dateTimeLike s then return some "a datetime"
  let a := unsigned s
  if a == "inf" || a == "nan" then return some ("floating point `" ++ s ++ "`")
  let ds := (s.drop 2).toString
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  if (s.startsWith "0x" && digitRun hex ds) ||
      (s.startsWith "0o" && digitRun (fun c => '0' ≤ c && c ≤ '7') ds) ||
      (s.startsWith "0b" && digitRun (fun c => c == '0' || c == '1') ds) ||
      decimal a then
    return some ("integer `" ++ s ++ "`")
  let exp := (a.replace "E" "e").splitOn "e"
  let mant := (exp[0]?.getD "").splitOn "."
  if exp.length > 2 || mant.length > 2 || !decimal (mant[0]?.getD "") then return none
  if exp.length == 2 && !digitRun Char.isDigit (unsigned (exp[1]?.getD "")) then return none
  if mant.length == 2 && !digitRun Char.isDigit (mant[1]?.getD "") then return none
  if exp.length == 2 || mant.length == 2 then return some ("floating point `" ++ s ++ "`")
  return none

private def scalar (c : Cursor) : Result (Value × Cursor) := do
  let normal (x : Char) := !(horizontal x || x == '\n' || x == ',' || x == ']' || x == '}' || x == '#')
  let xs := c.cs.takeWhile normal
  let str := String.ofList xs
  let tail := c.cs.drop xs.length
  if dateLike str then
    match tail with
    | ' ' :: more =>
      let ys := more.takeWhile normal
      let dt := str ++ " " ++ String.ofList ys
      if dateTimeLike dt then return (.other "a datetime", ⟨more.drop ys.length, c.pos+xs.length+1+ys.length⟩)
    | _ => pure ()
  match scalarKind str with
  | some kind => return (.other kind, ⟨tail, c.pos+xs.length⟩)
  | none => failAt c.pos "invalid value"

private def conflicts (path : List String) (xs : List (List String)) : Bool :=
  xs.any fun k => k.isPrefixOf path || path.isPrefixOf k

/- Alias fields themselves are strings. Parse, but do not evaluate or retain,
    values of unrelated TOML fields. Each recursive boundary consumes a
    delimiter or key; the budget is derived from the file size. -/
mutual
private def readValue : Nat → Cursor → Result (Value × Cursor)
  | 0, c => failAt c.pos "incomplete value"
  | n+1, c => do
    match c.cs with
    | '"' :: cs =>
      let (s,t) ← quoted '"' cs (c.pos+1) true
      return (.string s, t)
    | '\'' :: cs =>
      let (s,t) ← quoted '\'' cs (c.pos+1) true
      return (.string s, t)
    | '[' :: cs => return (.other "a sequence", ← arrayBody n ⟨cs, c.pos+1⟩)
    | '{' :: cs => return (.other "a map", ← inlineBody n ⟨cs, c.pos+1⟩ true [])
    | _ => scalar c

private def arrayBody : Nat → Cursor → Result Cursor
  | 0, c => failAt c.pos "unterminated array"
  | n+1, c => do
    let c := trivia c
    if let ']' :: cs := c.cs then return ⟨cs, c.pos+1⟩
    let (_, t) ← readValue n c
    let t := trivia t
    match t.cs with
    | ']' :: cs => return ⟨cs, t.pos+1⟩
    | ',' :: cs => arrayBody n ⟨cs, t.pos+1⟩
    | _ => failAt t.pos "expected `,`, `]`"

private def inlineBody : Nat → Cursor → Bool → List (List String) → Result Cursor
  | 0, c, _, _ => failAt c.pos "unterminated inline table"
  | n+1, c, canClose, keys => do
    let c := hspace c
    if canClose then
      if let '}' :: cs := c.cs then return ⟨cs, c.pos+1⟩
    let (path, t) ← keyPath (n+1) c []
    if conflicts path keys then failAt c.pos "duplicate key"
    let '=' :: cs := t.cs | failAt t.pos "expected `.`, `=`"
    let (_, t) ← readValue n (hspace ⟨cs, t.pos+1⟩)
    let t := hspace t
    match t.cs with
    | '}' :: cs => return ⟨cs, t.pos+1⟩
    | ',' :: cs => inlineBody n ⟨cs, t.pos+1⟩ false (path :: keys)
    | _ => failAt t.pos "expected `,`, `}`"
end

private structure Doc where
  keyword : Option String := none
  template : Option String := none
  scope : List String := []
  values : List (List String) := []
  tables : List (List String) := []

private def endLine (c : Cursor) : Result Cursor := do
  let c := hspace c
  match c.cs with
  | [] => return c
  | '\n' :: _ | '#' :: _ => return trivia c
  | _ => failAt c.pos "expected newline, `#`"

private def header (n : Nat) (s : Cursor) (doc : Doc) : Result (Doc × Cursor) := do
  let (arr, body) := match s.cs with
    | '[' :: '[' :: cs => (true, Cursor.mk cs (s.pos+2))
    | '[' :: cs => (false, Cursor.mk cs (s.pos+1))
    | _ => (false, s)
  let (path, t) ← keyPath (n+1) body []
  let ']' :: rest := t.cs | failAt t.pos "expected `]`"
  let stop : Cursor := ⟨rest, t.pos+1⟩
  let stop ← if arr then
    match rest with
    | ']' :: more => pure (Cursor.mk more (t.pos+2))
    | _ => failAt (t.pos+1) "expected `]`"
    else pure stop
  if path.head? == some "keyword" || path.head? == some "template" then
    failAt s.pos "invalid type: a map, expected a string" (stop.pos - s.pos)
  if doc.values.any (·.isPrefixOf path) || doc.tables.contains path then
    failAt s.pos "invalid table header"
  -- Isolate successive array-of-table entries so their properties can repeat.
  let scope := if arr then path ++ ["\x00" ++ toString s.pos] else path
  return ({doc with scope := scope, tables := scope :: doc.tables}, ← endLine stop)

private def assign (n : Nat) (s : Cursor) (doc : Doc) : Result (Doc × Cursor) := do
  let (key, t) ← keyPath (n+1) s []
  let path := doc.scope ++ key
  let '=' :: cs := t.cs | failAt t.pos "expected `.`, `=`"
  if conflicts path doc.values || doc.tables.any (path.isPrefixOf ·) then
    failAt s.pos ("duplicate key `" ++ String.intercalate "." key ++ "`") (t.pos - s.pos)
  let start := hspace ⟨cs, t.pos+1⟩
  let (v, stop) ← readValue (2*n+4) start
  let t ← endLine stop
  let doc := {doc with values := path :: doc.values}
  match path with
  | ["keyword"] | ["template"] =>
    match v with
    | .string str =>
      if path == ["keyword"] then return ({doc with keyword := some str}, t)
      else return ({doc with template := some str}, t)
    | .other kind => failAt start.pos ("invalid type: " ++ kind ++ ", expected a string") (stop.pos-start.pos)
  | k :: _ =>
    if k == "keyword" || k == "template" then failAt s.pos "invalid type: a map, expected a string"
    else return (doc, t)
  | [] => failAt s.pos "invalid key"

private def readDoc (size : Nat) : Nat → Cursor → Doc → Result Entry
  | 0, s, _ => failAt s.pos "incomplete document"
  | n+1, s, doc => do
    let c := trivia s
    match c.cs with
    | [] =>
      let some kw := doc.keyword | failAt 0 "missing field `keyword`" size
      let some tmpl := doc.template | failAt 0 "missing field `template`" size
      return ⟨kw, tmpl⟩
    | '[' :: _ =>
      let (doc,t) ← header size c doc
      readDoc size n t doc
    | _ =>
      let (doc,t) ← assign size c doc
      readDoc size n t doc

/-- Decode an alias file as one root table with required string fields
    `keyword` and `template`. Quoting and backslash handling belong to TOML
    here; the returned template is decoded query text, not TOML source. -/
def parse (contents : String) : Except String Entry :=
  let src := (contents.dropPrefix "\uFEFF").toString.replace "\r\n" "\n"
  let cs := src.toList
  match readDoc cs.length (cs.length+1) ⟨cs,0⟩ {} with
  | .ok v => .ok v
  | .error e => .error (diagnostic src e)

/-- Formats the warning through its final newline, ready to prefix to stderr. -/
def warning (path err : String) : String :=
  "warning: invalid alias: " ++ err ++ "\n\n--> " ++ path ++ "\n |\n |\n"

def apache : Entry := {
  keyword := "apache",
  template := "parse \"* - * [*] \\\"* * *\\\" * *\" as ip, name, timestamp, method, url, protocol, status, contentlength" }

def nginx : Entry := {
  keyword := "nginx",
  template := "parse \"* - * [*] \\\"* * *\\\" * * \\\"*\\\" \\\"*\\\" \\\"*\\\"\" as addr, user, timestamp, method, url, protocol, status, bytes_sent, http_referer, http_user_agent, gzip_ratio" }

def builtins : List Entry := [apache, nginx]

/-- Exact, case-sensitive lookup, first definition in the list wins. -/
def lookup? (entries : List Entry) (keyword : String) : Option String :=
  (entries.find? fun a => a.keyword == keyword).map Entry.template

def builtin? (keyword : String) : Option String := lookup? builtins keyword

end Ag.Alias
