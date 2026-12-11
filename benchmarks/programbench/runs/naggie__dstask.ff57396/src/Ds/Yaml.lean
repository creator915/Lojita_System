import Ds.Types
namespace Ds.Yaml
open Ds.Types

private def trim (s : String) := s.trimAscii.toString
private def left (s : String) := s.trimAsciiStart.toString
private def drop (s : String) (n := 1) := (s.drop n).toString
private def cut (s : String) := ((s.drop 1).dropEnd 1).toString
private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def isNull (s : String) :=
  ["", "~", "null", "Null", "NULL"].contains s

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87

private def unescape (cs : List Char) (acc := "") : Except String String := do
  match cs with
  | [] => return acc
  | '\\' :: c :: rest =>
    let n := match c with | 'u' => 4 | 'U' => 8 | 'x' => 2 | _ => 0
    if n > 0 then
      let part := rest.take n
      unless part.length == n && part.all (fun x => x.isDigit || ('a' ≤ x.toLower && x.toLower ≤ 'f')) do
        throw "did not find expected hexadecimal number"
      let x := part.foldl (fun v a => v * 16 + hexVal a) 0
      return ← unescape (rest.drop n) (acc.push (Char.ofNat x))
    let some d := (List.zip "0abtnvfre \"\\/N_LP".toList
      "\x00\x07\x08\t\n\x0b\x0c\r\x1b \"\\/\u0085\u00a0\u2028\u2029".toList).lookup c
      | throw "found unknown escape character"
    unescape rest (acc.push d)
  | c :: rest => unescape rest (acc.push c)
termination_by cs.length
decreasing_by all_goals simp <;> omega

private def scalar (s : String) : Except String String := do
  if isNull s then return ""
  if s.startsWith "!!str " then return trim (drop s 6)
  if s.startsWith "'" || s.startsWith "\"" then
    if s.length < 2 || s.toList.head? != s.toList.getLast? then
      throw "found unexpected end of stream"
    if s.startsWith "'" then return (cut s).replace "''" "'"
    return ← unescape (cut s).toList
  if ["@", "\x60", "%"].any (s.startsWith ·) then
    throw "found character that cannot start any token"
  if s.contains ": " then throw "mapping values are not allowed in this context"
  return s

-- Only delimiters outside quotes split a flow collection. A comment must
-- start at a word boundary (so e.g. URL fragments survive).
private structure Scan where
  q : Char := ' '
  esc : Bool := false
  start : Bool := true
  comment : Bool := false
  depth : Nat := 0
  cur : String := ""
  parts : List String := []

private def splitOutside (s : String) (sep := '\n') : List String :=
  let r := s.toList.foldl (fun (a : Scan) c =>
    let b := {a with cur := a.cur.push c, start := c.isWhitespace}
    if a.comment then a
    else if a.q != ' ' then
      if a.esc then {b with esc := false}
      else if c == a.q then {b with q := ' ', start := c == '\''}
      else {b with esc := a.q == '"' && c == '\\'}
    else if a.start && c == '#' then {a with comment := true}
    else if a.start && (c == '\'' || c == '"') then {b with q := c}
    else if c == '[' || c == '{' then {b with depth := a.depth+1, start := true}
    else if c == ']' || c == '}' then {b with depth := a.depth-1}
    else if c == sep && a.depth == 0 then {parts := trim a.cur :: a.parts}
    else if c == ',' then {b with start := true}
    else b) {}
  (trim r.cur :: r.parts).reverse

private def clean (s : String) := (splitOutside s).headD ""

private def pad2 (n : Nat) := (if n < 10 then "0" else "") ++ toString n
private def date? (s : String) : Option String := do
  let [y,m,d] := s.splitOn "-" | none
  guard (y.length == 4 && m.length ≤ 2 && d.length ≤ 2)
  let yr ← y.toNat?
  let mo ← m.toNat?
  let dy ← d.toNat?
  let leap := yr % 4 == 0 && (yr % 100 != 0 || yr % 400 == 0)
  let limit := if mo == 2 then (if leap then 29 else 28)
               else if [4,6,9,11].contains mo then 30 else 31
  guard (0 < mo && mo ≤ 12 && 0 < dy && dy ≤ limit)
  return y ++ "-" ++ pad2 mo ++ "-" ++ pad2 dy

private def stamp? (s : String) : Option String := do
  match (((s.replace "t" "T").replace " " "T").splitOn "T") with
  | [day] => return (← date? day) ++ "T00:00:00Z"
  | [day,clock] =>
    let date ← date? day
    let body := String.ofList (clock.toList.takeWhile fun c =>
      c.isDigit || c == ':' || c == '.' || c == ',')
    let zone := drop clock body.length
    let [hh,mm,sec] := body.splitOn ":" | none
    let parts := (sec.replace "," ".").splitOn "."
    let ss := parts.headD ""
    let f := parts[1]?.getD ""
    guard (parts.length == 1 || (parts.length == 2 && !f.isEmpty))
    guard ((← hh.toNat?) < 24 && (← mm.toNat?) < 60 && (← ss.toNat?) < 60)
    guard (hh.length ≤ 2 && mm.length == 2 && ss.length == 2 && f.toList.all Char.isDigit)
    unless ["", "Z", "+00:00", "-00:00"].contains zone do
      guard (zone.startsWith "+" || zone.startsWith "-")
      let [h,m] := (drop zone).splitOn ":" | none
      guard (zone.length == 6 && (← h.toNat?) ≤ 24 && (← m.toNat?) ≤ 60)
    let z := if ["", "+00:00", "-00:00"].contains zone then "Z" else zone
    let frac := String.ofList (((f.toList.take 9).reverse.dropWhile (· == '0')).reverse)
    return date ++ "T" ++ pad2 (← hh.toNat?) ++ ":" ++ mm ++ ":" ++ ss ++
      (if frac.isEmpty then "" else "." ++ frac) ++ z
  | _ => none

private def indent (s : String) := (s.toList.takeWhile (· == ' ')).length
private def blank (s : String) := (trim s).isEmpty
private def skip (s : String) := blank s || (left s).startsWith "#"
private def dash (s : String) := s == "-" || s.startsWith "- " || s.startsWith "-\t"

private def folded (lines : List String) : String :=
  let (out, _, _) := lines.foldl (fun (a : String × Bool × Bool) l =>
    if l.isEmpty then (a.1 ++ "\n", false, a.2.2)
    else
      let more := l.startsWith " "
      let pre := if a.1.isEmpty then "" else if more || a.2.2 then "\n"
                 else if a.2.1 then " " else ""
      (a.1 ++ pre ++ l, true, more)) ("",false,false)
  out

private def block (style : String) (ls : List String) : String × List String :=
  let amount := (style.toList.find? Char.isDigit).map hexVal
  let n := max 1 (amount.getD (indent ((ls.dropWhile blank).headD "")))
  let inside := fun s => blank s || indent s ≥ n
  let body := (ls.takeWhile inside).map (fun s => drop s n)
  let core := (body.reverse.dropWhile String.isEmpty).reverse
  let v := if style.startsWith ">" then folded core else String.intercalate "\n" core
  let count := if style.contains "+" then body.length - core.length + (if core.isEmpty then 0 else 1)
               else if style.contains "-" || core.isEmpty then 0 else 1
  (v ++ String.ofList (List.replicate count '\n'), ls.dropWhile inside)

private def lineErr (n : Nat) (msg : String) :=
  "yaml: line " ++ toString n ++ ": " ++ msg

private def badType (n : Nat) (s ty : String) :=
  let repr := if s.startsWith "[" then "!!seq" else if s.startsWith "{" then "!!map"
              else "!!str \x60" ++ (if s.length > 10 then (s.take 7).toString ++ "..." else s) ++ "\x60"
  "yaml: unmarshal errors:\n  line " ++ toString n ++ ": cannot unmarshal " ++ repr ++ " into " ++ ty

private def missingEnd (n : Nat) (s : String) :=
  if s.endsWith "[" || s.endsWith "," then lineErr n "did not find expected node content"
  else lineErr n "did not find expected ',' or ']'"

private def readList (n : Nat) (raw : String) (ls : List String) :
    Except String (List String × List String) := do
  if raw.startsWith "[" then
    let more := if raw.endsWith "]" then [] else ls.takeWhile (fun s => !(clean s).endsWith "]")
    let tail := ls.drop more.length
    let full := if raw.endsWith "]" then raw else
      String.intercalate " " (raw :: (more ++ tail.take 1).map clean)
    unless full.endsWith "]" do throw (missingEnd n (trim full))
    let items := splitOutside (cut full) ','
    let mut xs := []
    for item in items do
      unless isNull item do
        xs := (← (scalar item).mapError (lineErr n)) :: xs
    return (xs.reverse, if raw.endsWith "]" then ls else tail.drop 1)
  unless raw.isEmpty do
    if isNull raw then return ([],ls)
    throw (badType n raw "[]string")
  let pred := fun s => skip s || dash (trim s)
  let mut xs := []
  for l in ls.takeWhile pred do
    unless skip l do
      let x := clean (drop (trim l))
      unless isNull x do xs := (← (scalar x).mapError (lineErr (n+1))) :: xs
  return (xs.reverse,ls.dropWhile pred)

private def setText (t : Task) (k v : String) : Except String Task := do
  match k with
  | "summary" => return {t with summary := v}
  | "notes" => return {t with notes := v}
  | "project" => return {t with project := v}
  | "priority" => return {t with priority := v}
  | "delegatedto" => return {t with delegatedto := v}
  | "created" | "due" | "resolved" =>
    let some time := stamp? v | throw ("parsing time \"" ++ v ++
      "\" as \"2006-01-02T15:04:05Z07:00\": cannot parse \"" ++ v ++ "\" as \"2006\"")
    if k == "created" then return {t with created := time}
    if k == "due" then return {t with due := time}
    return {t with resolved := time}
  | _ => return t

private def fields : Nat → Nat → Task → List String → Except String Task
  | 0, _, t, _ => .ok t
  | _+1, _, t, [] => .ok t
  | fuel+1, n, t, l :: ls => do
    let row := clean l
    if row == "..." || (row == "---" && n > 1) then return t
    if row.isEmpty || row == "---" then return ← fields fuel (n+1) t ls
    if l.startsWith "\t" then throw (lineErr n "found character that cannot start any token")
    if dash row then throw (badType n "[]" "task.Task")
    let key := (row.splitOn ":").headD ""
    if key == row then
      if n == 1 && (ls.all skip) then
        if isNull row then return t
        throw (badType n row "task.Task")
      throw (lineErr n "could not find expected ':'")
    let k ← (scalar (trim key)).mapError (lineErr n)
    let raw := trim (drop row (key.length+1))
    if ["tags","dependencies","subtasks"].contains k then
      let (items, rest) ← readList n raw ls
      let next := if k == "tags" then
                    {t with tags := items.mergeSort, tagsNull := isNull raw && items.isEmpty}
                  else if k == "subtasks" then {t with subtasks := items}
                  else {t with dependencies := items}
      return ← fields fuel (n+1+ls.length-rest.length) next rest
    let indented := fun s => blank s || indent s > 0
    if !["summary","notes","project","priority","delegatedto","created","due","resolved"].contains k then
      let rest := ls.dropWhile (fun s => indented s || dash s)
      return ← fields fuel (n+1+ls.length-rest.length) t rest
    if raw.startsWith "|" || raw.startsWith ">" then
      let (v,rest) := block raw ls
      return ← fields fuel (n+1+ls.length-rest.length) (← setText t k v) rest
    let more := (ls.takeWhile indented).filter (fun s => !(left s).startsWith "#")
    let rest := ls.dropWhile indented
    let value := trim (folded (raw :: more.map clean))
    if isNull value then return ← fields fuel (n+1+ls.length-rest.length) t rest
    if value.startsWith "[" || value.startsWith "{" then
      if value.startsWith "[" && !value.endsWith "]" then
        throw (missingEnd n value)
      throw (badType n value "string")
    let v ← (scalar value).mapError (lineErr n)
    fields fuel (n+1+ls.length-rest.length) (← setText t k v) rest

def parse (uuid status content : String) : Except String Task :=
  let s := ((content.replace "\r\n" "\n").replace "\r" "\n").dropPrefix "\ufeff" |>.toString
  let raw := s.splitOn "\n"
  let ls := if s.endsWith "\n" then raw.dropLast else raw
  let ls := if (trim s).startsWith "{" && (trim s).endsWith "}" then
              splitOutside (cut (trim s)) ','
            else ls
  let base := indent ((ls.dropWhile skip).headD "")
  let lines := if base == 0 then ls else ls.map fun l => drop l (min base (indent l))
  fields lines.length 1 {uuid, status, tagsNull := true} lines

private def ambiguous (s : String) : Bool :=
  let x := s.toLower
  let num := if x.startsWith "-" || x.startsWith "+" then drop x else x
  let digs := num.replace "_" ""
  let number := digs.toList.any Char.isDigit &&
    digs.toList.all (fun c => c.isDigit || ".e-+".toList.contains c) &&
    (digs.splitOn ".").length ≤ 2 && (digs.splitOn "e").length ≤ 2 &&
    !(digs.replace "e-" "e" |>.contains "-") && !(digs.replace "e+" "e" |>.contains "+")
  isNull s || ["y","n","yes","no","true","false","on","off","<<",".nan",".inf","-.inf","+.inf"].contains x ||
    number || (stamp? s).isSome ||
    (digs.startsWith "0x" && (drop digs 2).toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))) ||
    (digs.startsWith "0b" && (drop digs 2).toList.all (fun c => c == '0' || c == '1'))

private def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x00' => "\\0"
  | '\x07' => "\\a"
  | '\x08' => "\\b"
  | '\x0b' => "\\v"
  | '\x0c' => "\\f"
  | '\x1b' => "\\e"
  | _ =>
    if c.toNat < 32 || c.toNat == 127 then
      let hex := "0123456789ABCDEF".toList
      String.ofList ['\\','x',hex[c.toNat / 16]?.getD '0',hex[c.toNat % 16]?.getD '0']
    else String.singleton c

private def literal (s : String) : String :=
  let count := (s.toList.reverse.takeWhile (· == '\n')).length
  let indicator := if s.startsWith " " || s.startsWith "\n" then "2" else ""
  let chomp := if count == 0 then "-" else if count > 1 || s == "\n" then "+" else ""
  let lines := s.splitOn "\n"
  let parts := if count == 0 then lines else lines.dropLast
  "|" ++ indicator ++ chomp ++ "\n" ++
    String.intercalate "\n" (parts.map fun l => if l.isEmpty then "" else spaces 2 ++ l)

private def render (s : String) (multi := true) : String :=
  if s.toList.any (fun c => (c.toNat < 32 && c != '\n') || c.toNat == 127) ||
      s.contains " \n" || (!multi && s.contains "\n") then
    "\"" ++ String.join (s.toList.map escapeChar) ++ "\""
  else if s.contains "\n" then literal s
  else if ambiguous s then "\"" ++ s ++ "\""
  else if s != trim s || s.contains ": " || s.contains " #" || s.endsWith ":" ||
      ["---","...","- ","? ",": "].any (s.startsWith ·) || s == "-" || s == "?" ||
      "!&*#|>'\"%@\x60[]{},".toList.contains (s.toList.headD ' ') then
    "'" ++ s.replace "'" "''" ++ "'"
  else s

private def sequence (k : String) (xs : List String) : String :=
  if xs.isEmpty then k ++ ": []\n"
  else k ++ ":\n" ++ String.join (xs.map fun s => "- " ++ render s false ++ "\n")

private def timeText (s : String) :=
  if s.isEmpty then zeroTime else (stamp? s).getD s

def encode (t : Task) : String :=
  "summary: " ++ render t.summary ++ "\n" ++
  "notes: " ++ render t.notes ++ "\n" ++
  sequence "tags" t.tags.mergeSort ++
  "project: " ++ render t.project ++ "\n" ++
  "priority: " ++ render t.priority ++ "\n" ++
  "delegatedto: " ++ render t.delegatedto ++ "\n" ++
  sequence "subtasks" t.subtasks ++
  sequence "dependencies" t.dependencies ++
  "created: " ++ timeText t.created ++ "\n" ++
  "resolved: " ++ timeText t.resolved ++ "\n" ++
  "due: " ++ timeText t.due ++ "\n"

end Ds.Yaml
