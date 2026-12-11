import LuaVM.Types
namespace LuaVM.Lexer

inductive Kind where
  | sym (s : String)
  | name (s : String)
  | num (s : String)
  | str (s : String)
  | eof
  | bad (diagnosis : String)
  deriving BEq, Inhabited

structure Token where
  kind : Kind := .eof
  line : Nat := 1
  deriving Inhabited

def diagnostic (src : String) (line : Nat) (msg : String) : String :=
  src ++ ":" ++ toString line ++ ": " ++ msg

def Kind.nearText : Kind → String
  | .eof => "<eof>"
  | .bad _ => "<invalid token>"
  | .sym s | .name s | .num s | .str s => "'" ++ s ++ "'"

def isDigit (c : Char) := '0' ≤ c && c ≤ '9'
def isAlpha (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
def isWord (c : Char) := isDigit c || isAlpha c

def hexValue (c : Char) : Nat :=
  if isDigit c then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 97 + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 65 + 10
  else 16

def isSpace (c : Char) := c == ' ' || c == '\n' || c == '\t' || c.toNat == 11 || c.toNat == 12

private def keyword (s : String) := [
  "and","break","do","else","elseif","end","false","for","function","goto",
  "if","in","local","nil","not","or","repeat","return","then","true","until","while"
].contains s

-- Count LF, CR, CRLF and LFCR as single line endings, including in long strings.
private def lines : List Char → List Char → List Char
  | '\r' :: '\n' :: cs, acc | '\n' :: '\r' :: cs, acc => lines cs ('\n' :: acc)
  | '\r' :: cs, acc => lines cs ('\n' :: acc)
  | c :: cs, acc => lines cs (c :: acc)
  | [], acc => acc.reverse

private def stripHeader (input : List Char) : List Char :=
  let cs := match input with
    | a :: b :: c :: rest => if a.toNat == 239 && b.toNat == 187 && c.toNat == 191 then rest
                             else if a.toNat == 65279 then b :: c :: rest else input
    | a :: rest => if a.toNat == 65279 then rest else input
    | [] => []
  match cs with
  | '#' :: '!' :: rest => rest.dropWhile (· != '\n')
  | _ => cs

private def wordTail : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | c :: cs, acc => if isWord c then wordTail cs (c :: acc) else (String.ofList acc.reverse, c :: cs)

private def startsWithHex : List Char → Bool
  | '0' :: x :: _ => x == 'x' || x == 'X'
  | _ => false

private def expMark (hex : Bool) (c : Char) :=
  if hex then c == 'p' || c == 'P' else c == 'e' || c == 'E'

-- Scan the whole numeral-looking word before validating; 1..2 is not three tokens.
private def numberTail (hex : Bool) : List Char → List Char → Bool → String × List Char
  | [], acc, _ => (String.ofList acc.reverse, [])
  | c :: cs, acc, signOK =>
    if isWord c || c == '.' || (signOK && (c == '+' || c == '-')) then
      numberTail hex cs (c :: acc) (expMark hex c)
    else (String.ofList acc.reverse, c :: cs)

def validNumeral (s : String) : Bool :=
  let cs := s.toList
  let hex := startsWithHex cs
  let digs : Char → Bool := if hex then (fun c => hexValue c < 16) else isDigit
  let body := if hex then cs.drop 2 else cs
  let whole := body.head?.any digs
  let (fract, tail) := match body.dropWhile digs with
    | '.' :: ds => (ds.head?.any digs, ds.dropWhile digs)
    | rest => (false, rest)
  (whole || fract) && match tail with
    | [] => true
    | c :: ds =>
      let mag := match ds with | '+' :: xs | '-' :: xs => xs | _ => ds
      expMark hex c && !mag.isEmpty && mag.all isDigit

private def longOpen : List Char → Nat → Option (Nat × List Char)
  | '=' :: cs, n => longOpen cs (n+1)
  | '[' :: cs, n => some (n, cs)
  | _, _ => none

private def longClose : Nat → List Char → Option (List Char)
  | 0, ']' :: rest => some rest
  | n+1, '=' :: rest => longClose n rest
  | _, _ => none

private abbrev ReadText := Except String (String × List Char × Nat)

private def longBody (src : String) (start level : Nat) (keep : Bool) :
    List Char → Nat → List Char → ReadText
  | [], line, _ =>
    .error (diagnostic src line ("unfinished long " ++ (if keep then "string" else "comment") ++
        " (starting at line " ++ toString start ++ ") near <eof>"))
  | c :: cs, line, acc =>
    match (if c == ']' then longClose level cs else none) with
    | some rest => .ok (String.ofList acc.reverse, rest, line)
    | none => longBody src start level keep cs (if c == '\n' then line+1 else line)
        (if keep then c :: acc else acc)

private def readLong (src : String) (start level : Nat) (keep : Bool) :
    List Char → ReadText
  | '\n' :: rest => longBody src start level keep rest (start+1) []
  | cs => longBody src start level keep cs start []

private def skipSpaces : List Char → Nat → List Char × Nat
  | [], line => ([],line)
  | c :: cs, line => if isSpace c then skipSpaces cs (if c == '\n' then line+1 else line)
                     else (c :: cs,line)

-- Lua strings and Types.byteText both carry one Char per byte. \u emits UTF-8
-- bytes, including Lua's extended 5- and 6-byte encodings.
private def utf8Tail : Nat → Nat → List Char → Nat × List Char
  | 0, n, cs => (n,cs)
  | k+1, n, cs => utf8Tail k (n / 64) (Char.ofNat (128 + n % 64) :: cs)

private def utf8 (v : Nat) : List Char :=
  if v < 128 then [Char.ofNat v] else
  let (k, hdr) : Nat × Nat :=
    if v < 0x800 then (1,192) else if v < 0x10000 then (2,224)
    else if v < 0x200000 then (3,240) else if v < 0x4000000 then (4,248) else (5,252)
  let (n, cs) := utf8Tail k v []
  Char.ofNat (hdr+n) :: cs

private def readUnicode (src : String) (line : Nat) :
    List Char → Nat → Except String (List Char × List Char × Nat)
  | '}' :: cs, v => .ok (utf8 v, cs, line)
  | c :: cs, v => do
    let d := hexValue c
    if d >= 16 then throw (diagnostic src line "missing '}' in UTF-8 escape")
    let w := v*16+d
    if w > 0x7fffffff then throw (diagnostic src line "UTF-8 value too large")
    readUnicode src line cs w
  | [], _ => .error (diagnostic src line "missing '}' in UTF-8 escape")

private def byteEscape : Char → Option Char
  | 'a' => some (Char.ofNat 7)
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | 'v' => some (Char.ofNat 11)
  | '\\' => some '\\'
  | '"' => some '"'
  | '\'' => some '\''
  | _ => none

private def readEscape (src : String) (line : Nat) :
    List Char → Except String (List Char × List Char × Nat)
  | [] => .error (diagnostic src line "unfinished string near <eof>")
  | '\n' :: cs => .ok (['\n'],cs,line+1)
  | 'z' :: cs =>
    let (tail, ln) := skipSpaces cs line
    .ok ([],tail,ln)
  | 'x' :: cs =>
    match cs with
    | a :: b :: rest =>
      if hexValue a < 16 && hexValue b < 16 then .ok ([Char.ofNat (hexValue a*16 + hexValue b)], rest, line)
      else .error (diagnostic src line "hexadecimal digit expected")
    | _ => .error (diagnostic src line "hexadecimal digit expected")
  | 'u' :: cs =>
    match cs with
    | '{' :: a :: rest =>
      if hexValue a < 16 then readUnicode src line rest (hexValue a)
      else .error (diagnostic src line "hexadecimal digit expected")
    | '{' :: [] => .error (diagnostic src line "hexadecimal digit expected")
    | _ => .error (diagnostic src line "missing '{' in UTF-8 escape")
  | c :: cs => do
    if let some v := byteEscape c then return ([v], cs, line)
    if !isDigit c then throw (diagnostic src line ("invalid escape sequence near '\\" ++ String.singleton c ++ "'"))
    let add := fun (v : Nat) (tail : List Char) => match tail with
      | d :: ds => if isDigit d then (v*10+(d.toNat-48), ds) else (v,tail)
      | [] => (v,tail)
    let (n1,s1) := add (c.toNat-48) cs
    let (n,s2) := add n1 s1
    if n > 255 then throw (diagnostic src line "decimal escape too large")
    return ([Char.ofNat n], s2, line)

private def shortBody (src : String) (quoteChar : Char) : Nat → List Char → Nat → List Char → ReadText
  | 0, _, line, _ => .error (diagnostic src line "unfinished string")
  | _+1, [], line, _ => .error (diagnostic src line "unfinished string near <eof>")
  | _+1, '\n' :: _, line, acc => .error (diagnostic src line ("unfinished string near '" ++ String.ofList acc.reverse ++ "'"))
  | n+1, '\\' :: cs, line, acc => do
    let (out, rest, line') ← readEscape src line cs
    shortBody src quoteChar n rest line' (out.reverse ++ acc)
  | n+1, c :: cs, line, acc =>
    if c == quoteChar then .ok (String.ofList acc.reverse, cs, line)
    else shortBody src quoteChar n cs line (c :: acc)

private def symbol : Char → List Char → String × List Char
  | '.', '.' :: '.' :: cs => ("...",cs)
  | '.', '.' :: cs => ("..",cs)
  | ':', ':' :: cs => ("::",cs)
  | '/', '/' :: cs => ("//",cs)
  | '<', '<' :: cs => ("<<",cs)
  | '>', '>' :: cs => (">>",cs)
  | c, '=' :: cs => if ['<','>','=','~'].contains c then (String.ofList [c,'='], cs)
                    else (String.singleton c, '=' :: cs)
  | c, cs => (String.singleton c, cs)

private abbrev Step := Except String (Option Kind × List Char × Nat)

private def next (src : String) (room line : Nat) (c : Char) (cs : List Char) : Step := do
  if c == '-' then
    if let '-' :: body := cs then
      if let '[' :: after := body then
        if let some (level, rest) := longOpen after 0 then
          let (_,tail,ln) ← readLong src line level false rest
          return (none,tail,ln)
      return (none,body.dropWhile (· != '\n'),line)
  if isSpace c then
    let (rest,ln) := skipSpaces cs (if c == '\n' then line+1 else line)
    return (none,rest,ln)
  if isAlpha c then
    let (s,rest) := wordTail cs [c]
    return (some (if keyword s then .sym s else .name s),rest,line)
  if isDigit c || (c == '.' && cs.head?.any isDigit) then
    let (s,rest) := numberTail (startsWithHex (c :: cs)) (c :: cs) [] false
    if !validNumeral s then throw (diagnostic src line ("malformed number near '" ++ s ++ "'"))
    return (some (.num s),rest,line)
  if c == '"' || c == '\'' then
    let (s,rest,ln) ← shortBody src c room cs line []
    return (some (.str s),rest,ln)
  if c == '[' then
    if let some (level,rest) := longOpen cs 0 then
      let (s,tail,ln) ← readLong src line level true rest
      return (some (.str s),tail,ln)
    if cs.head? == some '=' then throw (diagnostic src line "invalid long string delimiter")
  let (s,rest) := symbol c cs
  return (some (.sym s),rest,line)

private def scan (src : String) : Nat → List Char → Nat → Array Token → Array Token
  | _, [], line, ts => ts.push ⟨.eof,line⟩
  | 0, _ :: _, line, ts => ts.push ⟨.bad (diagnostic src line "invalid lexer progress"),line⟩
  | n+1, c :: cs, line, ts =>
    match next src (n+1) line c cs with
    | .ok (some k,rest,ln) => scan src n rest ln (ts.push ⟨k,line⟩)
    | .ok (none,rest,ln) => scan src n rest ln ts
    | .error msg => ts.push ⟨.bad msg,line⟩

-- Preserve the valid prefix on lexical errors. This lets the recursive descent
-- parser report its first error without a later unfinished string masking it.
def tokenize (sourceName code : String) : Array Token :=
  let cs := stripHeader (lines code.toList [])
  scan sourceName (cs.length+1) cs 1 #[]

def lex (sourceName code : String) : Except String (Array Token) :=
  let ts := tokenize sourceName code
  match ts.back? with
  | some ⟨.bad msg,_⟩ => .error msg
  | _ => .ok ts

end LuaVM.Lexer
