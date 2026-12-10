import Yj.Types
import Yj.YamlResolve
namespace Yj.YamlFmtScalar

open Yj.Types Yj.YamlResolve

def isBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

private def blank (c : Char) : Bool := c == ' ' || c == '\t' || isBreak c

private def printable (c : Char) : Bool :=
  let n := c.toNat
  n == 10 || (n >= 32 && n <= 126) || (n >= 160 && n <= 0xfffd && n != 0xfeff)

private def hexDigits (n width : Nat) : String :=
  String.ofList (((List.range width).reverse).map fun i => (hexDigit (n / 16^i)).toUpper)

private def dqChar (c : Char) : String :=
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
  | 133 => "\\N"
  | 0x2028 => "\\L"
  | 0x2029 => "\\P"
  | n =>
    if printable c then String.singleton c
    else if n <= 0xff then "\\x" ++ hexDigits n 2
    else if n <= 0xffff then "\\u" ++ hexDigits n 4
    else "\\U" ++ hexDigits n 8

def doubleQuote (cs : List Char) : String :=
  (cs.foldl (fun s c => s ++ dqChar c) "\"") ++ "\""

private def singleQuote (indent : String) (cs : List Char) : String := Id.run do
  let mut s := "'"
  let mut atBreak := false
  for c in cs do
    if atBreak && !isBreak c then s := s ++ indent
    if c == '\'' then s := s ++ "''" else s := s.push c
    atBreak := isBreak c
  return (if atBreak then s ++ indent else s) ++ "'"

private def adjacent (a b : Char → Bool) : List Char → Bool
  | x :: y :: rest => (a x && b y) || adjacent a b (y :: rest)
  | _ => false

private def plain (s : String) (cs : List Char) : Bool :=
  match cs with
  | [] => false
  | h :: rest =>
    !blank h && !(cs.getLast?.any (fun c => blank c || c == ':')) &&
    !s.startsWith "---" && !s.startsWith "..." &&
    !"#,[]{}&*!|>'\"%@\x60".contains h &&
    !("-?:".contains h && (rest.isEmpty || rest.head?.any blank)) &&
    !cs.any isBreak && !adjacent (· == ':') blank cs && !adjacent blank (· == '#') cs

private def indentHint (cs : List Char) : Bool :=
  cs.head?.any (fun c => c == ' ' || isBreak c)

private def literalBody (cs : List Char) : List Char :=
  match cs with
  | h :: rest => if isBreak h then rest else cs
  | [] => []

-- The first leading break terminates the header rather than producing an
-- empty body line. Chomping and the indent hint describe the *input*, not
-- the body remaining after that break.
private def literalLines (indent : String) (hint : Bool) (cs body : List Char)
    (margin : Nat) : String := Id.run do
  let chomp := match cs.reverse with
    | last :: prev :: _ => if !isBreak last then "-" else if isBreak prev then "+" else ""
    | [c] => if isBreak c then "+" else "-"
    | [] => "-"
  let mut s := "|" ++ (if hint then "2" else "") ++ chomp ++ "\n"
  let mut start := true
  let mut skip := margin
  for c in body do
    if isBreak c then
      s := s.push c
      start := true
      skip := margin
    else if start && skip > 0 && c == ' ' then skip := skip - 1
    else
      if start then s := s ++ indent
      s := s.push c
      start := false
  if start then return s
  return s.push '\n'

-- Preserve the existing stringText path used for key formatting. Values
-- use literalText after the enclosing mapping-value passes are complete.
private def literal (indent : String) (s : String) (cs : List Char) : String :=
  let margin := if cs.head? == some ' ' then
      (((s.splitOn "\n").filter (!·.isEmpty)).map (fun l => (l.toList.takeWhile (· == ' ')).length)).min?.getD 0
    else 0
  literalLines indent (indentHint cs && margin == 0) cs (cs.dropWhile isBreak) margin

def valueLiteral (s : String) : Bool :=
  s.contains '\n' && (let cs := s.toList
    !cs.any (fun c => c != '\t' && !printable c) &&
    cs.getLast? != some ' ' && !adjacent (· == ' ') isBreak cs)

def literalText (col : Nat) (s : String) : String :=
  let cs := s.toList
  literalLines (spaces col) (indentHint cs) cs (literalBody cs) 0

private def scanError (line : Nat) (msg : String) : String :=
  "Error writing YAML: yaml: line " ++ toString line ++ ": " ++ msg

-- Model one encode/read of a mapping value. In that intermediate layout
-- an explicit indent hint asks for four spaces but a sequence item supplies
-- only two; the balance must come from the scalar, on each nonempty line.
-- line is the zero-based header line *in this pass*, and the returned cursor
-- counts lines before any normalization, for diagnostics on later siblings.
def readLiteral (item : Bool) (line : Nat) (s : String) (shortKey : Bool := false) : Except String (String × Nat) := do
  let cs := s.toList
  let body := literalBody cs
  let nextLine := line + 1 + body.countP isBreak +
    (if body.getLast?.any (fun c => !isBreak c) then 1 else 0)
  let tabError := "found a tab character where an indentation space is expected"
  if cs.head? == some '\t' then throw (scanError (line+2) tabError)
  if !item || !indentHint cs then
    return (if cs.head?.any isBreak then String.ofList body else s, nextLine)
  let mut out := ""
  let mut need := 2
  let mut pos := line + 1
  for c in body do
    if isBreak c then
      out := out.push c
      pos := pos + 1
      need := 2
    else if need == 0 then out := out.push c
    else if c == ' ' then need := need - 1
    else if c == '\t' then throw (scanError (pos+1) tabError)
    else throw (scanError pos (if shortKey then "did not find expected key" else "did not find expected '-' indicator"))
  return (out, nextLine)

-- Return an emitted block-context scalar with its terminating break. "col"
-- is the content indentation for a literal or continued quoted scalar.
def stringText (col : Nat) (s : String) : String :=
  let cs := s.toList
  let unsafeChar := cs.any (!printable ·)
  if unsafeChar then doubleQuote cs ++ "\n"
  else if s.contains '\n' then
    if cs.getLast? == some ' ' || adjacent (· == ' ') isBreak cs then
      doubleQuote cs ++ "\n"
    else literal (spaces col) s cs
  else if stringNeedsTagProtection s then doubleQuote cs ++ "\n"
  else if plain s cs then s ++ "\n"
  else if adjacent isBreak (· == ' ') cs || adjacent (· == ' ') isBreak cs then doubleQuote cs ++ "\n"
  else singleQuote (spaces col) cs ++ "\n"

def simpleKey (s : String) : Bool := s.utf8ByteSize <= 128 && !s.toList.any isBreak

end Yj.YamlFmtScalar
