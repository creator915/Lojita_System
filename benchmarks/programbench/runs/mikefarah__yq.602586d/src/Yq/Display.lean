import Yq.Types
namespace Yq.Display

open Yq.Types

private def digits (p : Char → Bool) (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all p

private def unsigned : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def decimalNumber (cs : List Char) : Bool :=
  let (whole, rest) := cs.span Char.isDigit
  let (frac, rest) := match rest with
    | '.' :: tail => tail.span Char.isDigit
    | tail => ([], tail)
  (!whole.isEmpty || !frac.isEmpty) &&
    match rest with
    | [] => true
    | 'e' :: es | 'E' :: es => digits Char.isDigit (unsigned es)
    | _ => false

private def yamlNumber (s : String) : Bool :=
  let cs := unsigned s.toList
  match cs with
  | '0' :: x :: xs =>
    let ds := xs.filter (· != '_')
    if x == 'x' || x == 'X' then
      digits (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')) ds
    else if x == 'o' || x == 'O' then digits (fun c => '0' ≤ c && c ≤ '7') ds
    else if x == 'b' || x == 'B' then digits (fun c => c == '0' || c == '1') ds
    else decimalNumber (cs.filter (· != '_'))
  | _ =>
    cs.head?.any (fun c => c == '.' || c.isDigit) &&
      (decimalNumber (cs.filter (· != '_')) ||
       [".inf", ".Inf", ".INF", ".nan", ".NaN", ".NAN"].contains (String.ofList cs))

private def yamlNull (s : String) : Bool :=
  ["", "~", "null", "Null", "NULL"].contains s

private def yamlBool (s : String) : Bool :=
  ["true", "True", "TRUE", "false", "False", "FALSE"].contains s

-- The encoder has already chosen scalar spellings, flow layout, quotes, and
-- indentation. Keep the spelling and trivia, rather than parsing to a value
-- and then trying to reconstruct either from that value.
private inductive Kind where
  | plain | quoted | mapColon | punct | anchor | alias | tag | comment | blockText
  deriving BEq, Inhabited

private structure Lexeme where
  kind : Kind
  gap  : String  -- whitespace before this token
  body : String  -- source spelling, NOT the decoded scalar
  deriving Inhabited

private inductive Mode where
  | space
  | plain
  | quote (q : Char) (escapeNext : Bool)
  | run (kind : Kind)
  | comment
  deriving Inhabited

private structure BlockBody where
  base : Nat
  indent : Option Nat
  pieces : List String := []  -- reverse order, line endings retained

private structure Scan where
  rev    : List Lexeme := []
  pad    : List Char := []
  buf    : List Char := []
  mode   : Mode := .space
  flow   : Nat := 0
  block? : Option BlockBody := none
  deriving Inhabited

private def chars (rev : List Char) : String := String.ofList rev.reverse

private def emitText (s : Scan) (k : Kind) (body : String) : Scan :=
  { s with rev := ⟨k, chars s.pad, body⟩ :: s.rev, pad := [], buf := [], mode := .space }

private def finish (s : Scan) : Scan :=
  match s.mode with
  | .space => s
  | .plain => emitText s .plain (chars s.buf)
  | .quote .. => emitText s .quoted (chars s.buf)
  | .run k => emitText s k (chars s.buf)
  | .comment => emitText s .comment (chars s.buf)

private def wsNext : List Char → Bool
  | [] => true
  | c :: _ => c.isWhitespace

private def flowChar (c : Char) : Bool :=
  c == ',' || c == '[' || c == ']' || c == '{' || c == '}'

private def isColon (json : Bool) (c : Char) (rest : List Char) (s : Scan) : Bool :=
  c == ':' && (json || wsNext rest || (s.flow > 0 && rest.head?.any flowChar))

private def docMark (c : Char) : List Char → Bool
  | b :: d :: tail => (c == '-' || c == '.') && b == c && d == c && wsNext tail
  | _ => false

private def headerIndent (base : Nat) (cs : List Char) : Option Nat :=
  let first := match cs with | '+' :: more | '-' :: more => more | more => more
  match first with
  | c :: _ => if '1' ≤ c && c ≤ '9' then some (base + (c.toNat - '0'.toNat)) else none
  | [] => none

private def startChar (json : Bool) (base col : Nat) (s : Scan) (c : Char)
    (rest : List Char) : Scan :=
  let beginTk (m : Mode) := {s with mode := m, buf := [c]}
  let markTk (k : Kind) := emitText s k (String.singleton c)
  if c.isWhitespace then {s with pad := c :: s.pad}
  else if c == '"' || (!json && c == '\'') then beginTk (.quote c false)
  else if c == '#' && !json then beginTk .comment
  else if isColon json c rest s ||
      (c == ':' && s.flow > 0 && s.pad.isEmpty && s.rev.head?.any (·.kind == .quoted)) then
    markTk .mapColon
  else if c == '[' || c == '{' then {markTk .punct with flow := s.flow + 1}
  else if c == ']' || c == '}' then {markTk .punct with flow := s.flow - 1}
  else if c == ',' && s.flow > 0 then markTk .punct
  else if (c == '-' || c == '?') && wsNext rest then markTk .punct
  else if !json && (c == '|' || c == '>') && s.flow == 0 then
    {beginTk (.run .punct) with block? := some {base, indent := headerIndent base rest}}
  else if !json && col == 0 && (docMark c rest || c == '%') then beginTk (.run .punct)
  else if !json && c == '&' then beginTk (.run .anchor)
  else if !json && c == '*' then beginTk (.run .alias)
  else if !json && c == '!' then beginTk (.run .tag)
  else beginTk .plain

private def shiftChar (json : Bool) (base col : Nat) (s : Scan) (c : Char)
    (rest : List Char) : Scan :=
  let more := {s with buf := c :: s.buf}
  let delim := (s.flow > 0 && flowChar c) || isColon json c rest s
  match s.mode with
  | .space => startChar json base col s c rest
  | .plain =>
    if delim || (c == '#' && !json && s.buf.head?.any Char.isWhitespace) then
      startChar json base col (finish s) c rest
    else more
  | .run _ =>
    if c.isWhitespace || delim then startChar json base col (finish s) c rest
    else more
  | .comment => more
  | .quote q esc =>
    if esc then {more with mode := .quote q false}
    else if (q == '"' && c == '\\') || (q == '\'' && c == q && rest.head? == some q) then
      {more with mode := .quote q true}
    else if c == q then finish more
    else more

private def lineChars (json : Bool) (base : Nat) : List Char → Nat → Scan → Scan
  | [], _, s => s
  | c :: cs, col, s => lineChars json base cs (col + 1) (shiftChar json base col s c cs)

private def endLine (s : Scan) (lf : Bool) : Scan :=
  if !lf then finish s else
  match s.mode with
  | .quote q _ => {s with mode := .quote q false, buf := '\n' :: s.buf}
  | .comment => finish {s with buf := '\n' :: s.buf}
  | _ => let t := finish s; {t with pad := '\n' :: t.pad}

private def closeBlock (s : Scan) : Scan :=
  match s.block? with
  | none => s
  | some b =>
    let s := {s with block? := none}
    let body := String.join b.pieces.reverse
    if body.isEmpty then s
    else if body.endsWith "\n" then
      {emitText s .blockText (body.dropEnd 1).toString with pad := ['\n']}
    else emitText s .blockText body

private def lexLine (json lf : Bool) (s : Scan) (line : String) : Scan :=
  let cs := line.toList
  let (indent, rest) := cs.span (· == ' ')
  let base := indent.length
  let normal (s : Scan) := endLine (lineChars json base cs 0 s) lf
  match s.block? with
  | none => normal s
  | some b =>
    let blank := rest.all Char.isWhitespace
    if blank || base ≥ b.indent.getD (b.base + 1) then
      let required := if b.indent.isSome || blank then b.indent else some base
      let piece := if lf then line ++ "\n" else line
      {s with block? := some {b with indent := required, pieces := piece :: b.pieces}}
    else normal (closeBlock s)

private def lexLines (json : Bool) : List String → Scan → Scan
  | [], s => closeBlock (finish s)
  | line :: rest, s => lexLines json rest (lexLine json (!rest.isEmpty) s line)

-- A buffered plain token owns whitespace up to the next token. In contrast
-- a quote is complete at its closing quote, and punctuation at the marker.
-- Comments consume their terminating LF. Keep these distinctions even when
-- the only thing between a prefix and a reset is the empty string.
private def buffered (k : Kind) : Bool := k == .plain || k == .blockText

private def colourCode (t : Lexeme) (key : Bool) : String :=
  match t.kind with
  | .plain =>
    if key then "36" else
    let s := t.body.trimAscii.toString
    if yamlNull s then ""
    else if yamlBool s || yamlNumber s then "95" else "32"
  | .quoted => if key then "36" else "32"
  | .comment => "90"
  | .blockText => "32"
  | .anchor | .alias => "33"
  | _ => ""

private def painted (code body : String) : String :=
  if code.isEmpty then body else
  let esc := String.singleton (Char.ofNat 27)
  let pre := esc ++ "[" ++ code ++ "m"
  let reset := esc ++ "[0m"
  pre ++ body.replace "\n" (reset ++ "\n" ++ pre) ++ reset

private def paintTokens : List Lexeme → Bool → String → String
  | [], _, out => out
  | t :: ts, prevBuffered, out =>
    let leading := if prevBuffered then "" else t.gap
    let takeGap := buffered t.kind
    let following := if takeGap then (ts.head?.map Lexeme.gap).getD "" else ""
    let key := ts.head?.any (·.kind == .mapColon)
    let part := painted (colourCode t key) (leading ++ t.body ++ following)
    paintTokens ts takeGap (out ++ part)

/-- Colour the *encoded* stream, without decoding or serializing it again. -/
def colorize (fmt encoded : String) : String :=
  let s := lexLines (fmt == "json") (encoded.splitOn "\n") {}
  let out := paintTokens s.rev.reverse false "" ++ chars s.pad
  if out.endsWith "\n" then out else out ++ "\n"


-- In the diagnostic document even a numeric node's "value" is a string.
-- YAML's emitter double-quotes strings which would resolve to other types.
-- This includes the YAML 1.1 bool/sexagesimal spellings for compatibility.
private def yaml11Bool (s : String) : Bool :=
  ["y", "Y", "yes", "Yes", "YES", "n", "N", "no", "No", "NO",
   "on", "On", "ON", "off", "Off", "OFF"].contains s

private def sexagesimal (s : String) : Bool :=
  let u := String.ofList (unsigned s.toList)
  let (clock, fracOk) := match u.splitOn "." with
    | [c] => (c, true)
    | [c, f] => (c, f.toList.all (fun x => x.isDigit || x == '_'))
    | _ => ("", false)
  match clock.splitOn ":" with
  | first :: h :: t =>
    fracOk && first.toList.head?.any Char.isDigit &&
      first.toList.all (fun c => c.isDigit || c == '_') &&
      (h :: t).all (fun d => (d.length == 1 || d.length == 2) &&
        digits Char.isDigit d.toList && (d.toNat?.getD 60 < 60))
  | _ => false

private def dateForm (s : String) : Bool :=
  match s.splitOn "-" with
  | [y, m, d] =>
    let year := y.toNat?.getD 0
    let month := m.toNat?.getD 0
    let day := d.toNat?.getD 0
    let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
    let limit := if month == 2 then (if leap then 29 else 28)
      else if [4, 6, 9, 11].contains month then 30 else 31
    y.length == 4 && digits Char.isDigit y.toList &&
      m.length ≤ 2 && 0 < month && month ≤ 12 &&
      d.length ≤ 2 && 0 < day && day ≤ limit
  | _ => false

private def timePart (s : String) (maxVal : Nat) : Bool :=
  s.length ≤ 2 && (s.toNat?.any fun n => n ≤ maxVal)

private def timeForm (tm : List Char) : Bool :=
  let (main, frac) := tm.span (fun c => c != '.' && c != ',')
  (frac.isEmpty || digits Char.isDigit frac.tail) &&
    match (String.ofList main).splitOn ":" with
    | [h, m, s] => timePart h 23 && timePart m 59 && timePart s 59
    | _ => false

private def yamlDate (s : String) : Bool :=
  let (date, rest) := s.toList.span fun c => c != 'T' && c != 't' && c != ' '
  dateForm (String.ofList date) &&
    match rest with
    | [] => true
    | ' ' :: tm => timeForm tm
    | _ :: tail =>
      let (tm, zone) := tail.span fun c => c != 'Z' && c != '+' && c != '-'
      timeForm tm &&
        match zone with
        | ['Z'] => true
        | sign :: a :: b :: ':' :: c :: d :: [] =>
          (sign == '-' || sign == '+') &&
          timePart (String.ofList [a, b]) 23 && timePart (String.ofList [c, d]) 59
        | _ => false

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat + n else 'A'.toNat + (n - 10))

private def hexChars : Nat → Nat → List Char → List Char
  | 0, _, cs => cs
  | width + 1, n, cs => hexChars width (n / 16) (hexDigit (n % 16) :: cs)

private def special (c : Char) : Bool :=
  let n := c.toNat
  (n < 0x20 && n != 0x0A) || (0x7F ≤ n && n < 0xA0) || n == 0xFEFF ||
    n == 0xFFFE || n == 0xFFFF || n == 0x2028 || n == 0x2029

private def escapeChar (c : Char) : String :=
  match c.toNat with
  | 0 => "\\0"
  | 7 => "\\a"
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 11 => "\\v"
  | 12 => "\\f"
  | 13 => "\\r"
  | 27 => "\\e"
  | 34 => "\\\""
  | 92 => "\\\\"
  | 0x85 => "\\N"
  | 0xA0 => "\\_"
  | 0x2028 => "\\L"
  | 0x2029 => "\\P"
  | n =>
    if special c then
      if n < 256 then "\\x" ++ String.ofList (hexChars 2 n [])
      else "\\u" ++ String.ofList (hexChars 4 n [])
    else String.singleton c

private def doubleQuote (s : String) : String :=
  s.toList.foldl (fun out c => out ++ escapeChar c) "\"" ++ "\""

private def unsafePairs : List Char → Bool
  | a :: tail@(b :: _) =>
    (a == ':' && b.isWhitespace) || (a.isWhitespace && b == '#') || unsafePairs tail
  | [a] => a == ':'
  | [] => false

private def needsSingle (s : String) : Bool :=
  match s.toList with
  | [] => false
  | h :: tail =>
    h.isWhitespace || s.endsWith " " || s.startsWith "---" || s.startsWith "..." ||
    "!#&*[]{},>|'\"%@\u0060".toList.contains h ||
    ((h == '-' || h == '?' || h == ':') && wsNext tail) ||
    unsafePairs (h :: tail)

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def literal (s : String) (fieldIndent textIndent : Nat) : String :=
  let rows := s.splitOn "\n"
  let rows := if s.endsWith "\n" then rows.dropLast else rows
  let chomp := if !s.endsWith "\n" then "-" else if s == "\n" || s.endsWith "\n\n" then "+" else ""
  let indHint := if s.startsWith " " || s.startsWith "\n" then toString (textIndent - fieldIndent) else ""
  let pad := spaces textIndent
  "|" ++ indHint ++ chomp ++ "\n" ++ String.intercalate "\n"
    (rows.map fun row => if row.isEmpty then "" else pad ++ row)

private def yamlString (s : String) (fieldIndent textIndent : Nat) : String :=
  if s.toList.any special then doubleQuote s
  else if s.contains '\n' then
    if s.contains " \n" || s.endsWith " " then doubleQuote s else literal s fieldIndent textIndent
  else if yamlNull s || yamlBool s || yamlNumber s || yaml11Bool s ||
      s == "<<" || sexagesimal s || yamlDate s then doubleQuote s
  else if needsSingle s then "'" ++ s.replace "'" "''" ++ "'"
  else s

private def styleName (a : Ann) : String :=
  match a.style.trimAscii.toString.toLower with
  | "double" | "doublequoted" | "doublequotedstyle" | "\"" => "DoubleQuotedStyle"
  | "single" | "singlequoted" | "singlequotedstyle" | "'" => "SingleQuotedStyle"
  | "literal" | "literalstyle" | "|" => "LiteralStyle"
  | "folded" | "foldedstyle" | ">" => "FoldedStyle"
  | "flow" | "flowstyle" => "FlowStyle"
  | "tagged" | "taggedstyle" => "TaggedStyle"
  | _ => if a.tag.startsWith "!" && !a.tag.startsWith "!!" then "TaggedStyle" else ""

private def kindName (v : Val) : String :=
  if !v.ann.alias.isEmpty then "AliasNode" else
  match v with
  | .scalar .. => "ScalarNode"
  | .seq .. => "SequenceNode"
  | .obj .. => "MappingNode"

-- 'content' is a sequence in the diagnostic document, even for a YAML
-- mapping. Nested maps interleave their key *nodes* and value nodes; the
-- original key's tag/style/comments/position must not be lost.
private def fields (v : Val) (depth : Nat) (out : String) : String :=
  let base := 4 * depth
  let n := if depth == 0 then base else base + 2
  let pad := spaces n
  let addStr (out key val : String) := if val.isEmpty then out else
    out ++ pad ++ key ++ ": " ++ yamlString val n (base + 4) ++ "\n"
  let addNat (out key : String) (val : Nat) := if val == 0 then out else
    out ++ pad ++ key ++ ": " ++ toString val ++ "\n"
  let a := v.ann
  let out := out ++ spaces base ++ (if depth == 0 then "" else "- ") ++
    "kind: " ++ kindName v ++ "\n"
  let out := addStr out "style" (styleName a)
  let out := addStr out "anchor" a.anchor
  let out := addStr out "tag" (if a.alias.isEmpty then v.tag else "")
  let note := fun (s : String) => if s.isEmpty then "" else String.intercalate "\n" ((s.splitOn "\n").map fun l => if l.startsWith "#" then l else "# " ++ l)
  let out := addStr out "headComment" (note a.head)
  let out := addStr out "lineComment" (note a.line)
  let out := addStr out "footComment" (note a.foot)
  let out := addStr out "value" (if a.alias.isEmpty then v.text else a.alias)
  let out := addNat out "line" a.row
  let out := addNat out "column" a.col
  let hasChildren := match v with
    | .obj ps _ => !ps.isEmpty
    | .seq vs _ => !vs.isEmpty
    | .scalar .. => false
  if hasChildren && a.alias.isEmpty then out ++ pad ++ "content:\n" else out

mutual
  private def renderNode (v : Val) (depth : Nat) (out : String) : String :=
    let out := fields v depth out
    match v with
    | .obj ps a => if a.alias.isEmpty then renderPairs ps (depth + 1) out else out
    | .seq vs a => if a.alias.isEmpty then renderItems vs (depth + 1) out else out
    | .scalar .. => out

  private def renderItems (vs : List Val) (depth : Nat) (out : String) : String :=
    match vs with
    | [] => out
    | v :: rest => renderItems rest depth (renderNode v depth out)

  private def renderPairs (ps : List (Val × Val)) (depth : Nat) (out : String) : String :=
    match ps with
    | [] => out
    | (k, v) :: rest => renderPairs rest depth (renderNode v depth (renderNode k depth out))
end

/-- Render a node's metadata as a YAML diagnostic document, including the
    final blank line. Names and comments are the node's stored strings. -/
def debugNode (v : Val) : String := renderNode v 0 "" ++ "\n"

end Yq.Display
