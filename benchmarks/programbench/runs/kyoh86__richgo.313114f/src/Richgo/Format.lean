import Richgo.Types
namespace Richgo.Format

open Richgo.Types

private def hspace (c : Char) : Bool := c == ' ' || c == '\t'

private def splitWhile (p : Char → Bool) (s : String) : String × String :=
  ((s.takeWhile p).toString, (s.dropWhile p).toString)

private def unpad (s : String) : String := (s.dropWhile hspace).toString

private def word (s : String) : String × String := splitWhile (fun c => !hspace c) s

-- Only numbers generated here (never arbitrary configuration text) enter a CSI.
private def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else none

private def hexPair? (a b : Char) : Option Nat := do
  return (← hexDigit? a) * 16 + (← hexDigit? b)

private def channel? (arg : String) : Option Nat :=
  let t := arg.trimAscii.toString
  match t.toList with
  | ['0', 'x', a] => hexDigit? a
  | ['0', 'x', a, b] => hexPair? a b
  | _ => do
    let n ← t.toNat?
    guard (n ≤ 256)
    -- The documented decimal range includes 256; terminals have byte channels.
    return min n 255

private def rgb? (col : String) : Option (Nat × Nat × Nat) := do
  if col.startsWith "#" then
    let ['#', a, b, c, d, e, f] := col.toList | none
    return (← hexPair? a b, ← hexPair? c d, ← hexPair? e f)
  else
    guard (col.startsWith "rgb(" && col.endsWith ")")
    let [r, g, b] := ((col.drop 4).dropEnd 1).toString.splitOn "," | none
    return (← channel? r, ← channel? g, ← channel? b)

private def basicIndex? : String → Option Nat
  | "black" => some 0
  | "red" => some 1
  | "green" => some 2
  | "yellow" => some 3
  | "blue" => some 4
  | "magenta" => some 5
  | "cyan" => some 6
  | "white" => some 7
  | _ => none

private def colorCode? (bg : Bool) (value : String) : Option String := do
  let col := value.trimAscii.toString.toLower
  if col == "" then none
  else if col == "default" then some (if bg then "49" else "39")
  else if col.startsWith "#" || col.startsWith "rgb(" then
    let (r, g, b) ← rgb? col
    return String.intercalate ";" [if bg then "48;2" else "38;2", toString r, toString g, toString b]
  else
    let (base, bright) :=
      if col == "gray" || col == "grey" then ("black", true)
      else if col == "lightgray" || col == "lightgrey" then ("white", false)
      else if col.startsWith "light" then ((col.drop 5).toString, true)
      else if col.startsWith "bright" then ((col.drop 6).toString, true)
      else (col, false)
    let n ← basicIndex? base
    return toString (n + (if bg then 40 else 30) + (if bright then 60 else 0))

-- Use canonical SGR order independently of the order of YAML keys.
private def attrCodes : List (String × String) :=
  [("bold", "1"), ("faint", "2"), ("italic", "3"), ("underline", "4"),
   ("blinkSlow", "5"), ("blinkRapid", "6"), ("inverse", "7"), ("conceal", "8"),
   ("crossOut", "9"), ("frame", "51"), ("encircle", "52"), ("overline", "53")]

private def paint (st : Style) (txt : String) : String := Id.run do
  if txt.isEmpty then return txt
  let codes := attrCodes.filterMap fun (name, code) =>
    if st.attrs.contains name then some code else none
  let codes := codes ++ (colorCode? false st.foreground).toList ++ (colorCode? true st.background).toList
  if codes.isEmpty then return txt
  return "\x1b[" ++ String.intercalate ";" codes ++ "m" ++ txt ++ "\x1b[0m"

private structure Kind where
  key : String
  long : String
  short : String

private def buildK : Kind := ⟨"buildStyle", "BUILD", "!!"⟩
private def startK : Kind := ⟨"startStyle", "START", ">"⟩
private def passK : Kind := ⟨"passStyle", "PASS", "o"⟩
private def failK : Kind := ⟨"failStyle", "FAIL", "x"⟩
private def skipK : Kind := ⟨"skipStyle", "SKIP", "-"⟩

private def label (s : Settings) (k : Kind) : String :=
  match s.labelType with
  | "none" => ""
  | "short" => k.short
  | _ => k.long

private def labeled (s : Settings) (k : Kind) (body : String) (sep := " ") : String :=
  let tag := label s k
  if tag.isEmpty then body else if body.isEmpty then tag else tag ++ sep ++ body

private def whole (s : Settings) (k : Kind) (indent body : String) : Option String :=
  let st := s.style k.key
  if st.hide then none else some (indent ++ paint st (labeled s k body))

-- Split the protocol fields, not the name at '/'. The entire suffix of the
-- name (duration, spacing, etc.) is data and need not be parsed or reformatted.
private def testEvent? (txt : String) : Option (Kind × String) := do
  guard (txt.startsWith "===" || txt.startsWith "---")
  let (sigil, rest) := word txt
  let (event, tail) := word (unpad rest)
  let k ← match sigil, event with
    | "===", "RUN" => some startK
    | "---", "PASS:" => some passK
    | "---", "FAIL:" => some failK
    | "---", "SKIP:" => some skipK
    | _, _ => none
  let body := unpad tail
  guard (!body.isEmpty)
  return (k, body)

private def testBody (s : Settings) (body : String) : String :=
  if s.leaveTestPrefix || !body.startsWith "Test" then body
  else
    let rest := (body.drop 4).toString
    -- Do not turn a top-level function literally named "Test" into no name.
    if rest.isEmpty || rest.startsWith "/" || rest.startsWith " " || rest.startsWith "\t" then body
    else rest

private def percentage? (token : String) : Option Float := do
  guard (token.endsWith "%")
  let num := (token.dropEnd 1).toString
  let parts : Option (Nat × Nat) := match num.splitOn "." with
    | [w] => do return (← w.toNat?, 0)
    | [w, f] => do
      guard (!w.isEmpty && !f.isEmpty)
      return (← (w ++ f).toNat?, f.length)
    | _ => none
  let (mantissa, places) ← parts
  let n := Float.ofScientific mantissa true places
  guard (n ≤ 100.0)
  return n

private def coverage? (s : Settings) (txt : String) : Option (Kind × String) := do
  let (field, tail) := word txt
  guard (field == "coverage:")
  let body := unpad tail
  let n ← percentage? (word body).1
  let key := if n ≥ s.coverThreshold then "coveredStyle" else "uncoveredStyle"
  return (⟨key, "COVER", "%"⟩, body)

private def buildMessage? (txt : String) : Option String := do
  if txt.startsWith "# " || txt.startsWith "#\t" then
    let body := unpad ((txt.drop 1).toString)
    guard (!body.isEmpty)
    return body
  -- High-confidence tool diagnostics; e.g. "go: downloading ..." is not an error.
  guard ((txt.startsWith "go build " && txt.contains ':') || txt.startsWith "go: errors parsing " ||
         txt.startsWith "go: cannot " || txt.startsWith "go: go.mod file not found" ||
         txt.startsWith "go: inconsistent vendoring")
  return txt

-- Unlike PASS/FAIL on a line by themselves, a go tool summary contains
-- package data. Do not discard that data just because package markers are hidden.
private structure Summary where
  kind : Kind
  sep : String
  body : String
  cover : Option (String × Kind × String) := none

private def digits (v : String) : Bool := !v.isEmpty && v.toList.all Char.isDigit

private def seconds (v : String) : Bool :=
  v.endsWith "s" &&
    match (v.dropEnd 1).toString.splitOn "." with
    | [w] => digits w
    | [w, f] => digits w && digits f
    | _ => false

private def summary? (s : Settings) (txt : String) : Option Summary := do
  guard (txt.startsWith "PASS" || txt.startsWith "FAIL" || txt.startsWith "ok")
  let (status, after) := word txt
  let (sep, body) := splitWhile hspace after
  if body.isEmpty then
    if status == "PASS" then return ⟨{passK with key := "passPackageStyle"}, sep, "", none⟩
    if status == "FAIL" then return ⟨{failK with key := "failPackageStyle"}, sep, "", none⟩
    failure
  let k ← match status with
    | "ok" | "PASS" => some passK
    | "FAIL" => some failK
    | _ => none
  let (pkg, fields) := word body
  let (gap, info) := splitWhile hspace fields
  let (time, extra) := word info
  if time == "(cached)" || seconds time then
    let (pad, tail) := splitWhile hspace extra
    if let some (cov, desc) := coverage? s tail then
      return ⟨k, sep, pkg ++ gap ++ time, some (pad, cov, desc)⟩
    else return ⟨k, sep, body, none⟩
  else
    let note := info.trimAscii.toString
    guard (note == "[build failed]" || note == "[setup failed]" ||
           note == "[no test files]" || (info.isEmpty && sep.contains '\t'))
    return ⟨k, sep, body, none⟩

private def packageLine (s : Settings) (sum : Summary) : Option String := do
  let st := s.style sum.kind.key
  guard (!st.hide)
  let main := paint st (labeled s sum.kind sum.body sum.sep)
  let some (pad, k, body) := sum.cover | return main
  let cs := s.style k.key
  if cs.hide then return main
  return main ++ pad ++ paint cs (labeled s k body)

-- A location is anchored after indentation, not a global substitution in the
-- log payload. Keep the filename, decimal coordinates and untouched remainder.
private structure Location where
  file : String
  row : String
  col : Option String
  tail : String

private def coordEnd (s : String) : Bool :=
  s.isEmpty || s.startsWith ":" || s.startsWith " " || s.startsWith "\t"

-- A path with an explicit directory may contain spaces. Without a directory
-- require a filename token: neither "finished job at 12:40:00" nor an IPv4
-- endpoint is a source location.
private def fileLike (file : String) : Bool := Id.run do
  let cs := file.toList
  if cs.isEmpty || cs.any (fun c => c.toNat < 32) || file.endsWith " " then return false
  let (head, rest) := word file
  let letter := fun (c : Char) => c.isAlpha || c.toNat ≥ 128
  if head.contains '/' || head.contains '\\' then
    -- A leading YYYY/MM/DD HH:MM:SS from Go's logger is not a path.
    return rest.isEmpty || cs.any letter
  if !rest.isEmpty then return false
  if file.startsWith "<" && file.endsWith ">" then return true
  let nameChar := fun (c : Char) => letter c || c.isDigit || c == '.' || c == '-' || c == '_' || c == '+'
  return cs.all nameChar && (cs.head?.any letter || file.startsWith "_" ||
    (file.contains '.' && cs.any letter))

private def location? (txt : String) : Option Location := do
  guard (txt.contains ':')
  let (first, tail) := splitWhile (· != ':') txt
  guard (!first.isEmpty)
  let after := (tail.drop 1).toString
  -- The colon of a Windows drive is not a source position delimiter.
  let (file, pos) :=
    if first.length == 1 && first.toList.all Char.isAlpha &&
        (after.startsWith "/" || after.startsWith "\\") then
      let (path, rest) := splitWhile (· != ':') after
      (first ++ ":" ++ path, (rest.drop 1).toString)
    else (first, after)
  let (row, more) := splitWhile Char.isDigit pos
  guard (!row.isEmpty && coordEnd more && fileLike file)
  if more.startsWith ":" then
    let (col, suffix) := splitWhile Char.isDigit ((more.drop 1).toString)
    if !col.isEmpty && coordEnd suffix then return ⟨file, row, some col, suffix⟩
  return ⟨file, row, none, more⟩

private def locatedLine (s : Settings) (indent : String) (loc : Location) : Option String := do
  let fs := s.style "fileStyle"
  let ls := s.style "lineStyle"
  guard (!fs.hide && !ls.hide)
  let pos := match loc.col with
    | none => loc.row
    | some col => loc.row ++ ":" ++ col
  let locText := paint fs loc.file ++ ":" ++ paint ls pos
  let diagnostic := loc.col.isSome || loc.tail.startsWith ": syntax error" || loc.tail.startsWith ": undefined:"
  if indent.isEmpty && diagnostic && loc.tail.startsWith ":" then
    -- Compiler locations normally include a column; some only report the row.
    let bs := s.style buildK.key
    guard (!bs.hide)
    let tag := label s buildK
    let pre := if tag.isEmpty then "" else paint bs tag ++ " "
    return pre ++ locText ++ paint bs loc.tail
  return indent ++ locText ++ loc.tail

/-- Format one already-framed line in colored mode. No terminator is added;
    blank and unknown lines pass through. A hidden *line* is `none`, not a
    synthetic blank line. With inline coverage only the annotation is optional. -/
def line (s : Settings) (input : String) : Option String := Id.run do
  let (indent, txt) := splitWhile hspace input
  if let some (k, body) := testEvent? txt then return whole s k indent (testBody s body)
  if let some body := buildMessage? txt then return whole s buildK indent body
  if txt.startsWith "coverage:" then
    if let some (k, body) := coverage? s txt then return whole s k indent body
    -- In particular, "[no statements]" isn't a measured 0%.
    return some input
  if indent.isEmpty then
    if let some sum := summary? s txt then return packageLine s sum
  if let some loc := location? txt then return locatedLine s indent loc
  return some input

end Richgo.Format
