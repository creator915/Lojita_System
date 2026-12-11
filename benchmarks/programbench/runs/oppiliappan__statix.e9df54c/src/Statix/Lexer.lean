import Statix.Types
namespace Statix.Lexer

open Statix.Types

/-- Significant tokens retain scalar and UTF-8 ranges. Whitespace and comments
    remain in the source, including trivia between two parts of one expression. -/
structure Tok where
  k : String := ""
  raw : String := ""
  sp : Span := {}
  blo : Nat := 0
  bhi : Nat := 0
  deriving Inhabited, Repr

abbrev Chars := Array Char

def atC (a : Chars) (i : Nat) : Char := a[i]?.getD '\x00'

def lexeme (a : Chars) (i j : Nat) : String :=
  String.ofList (a.extract i j).toList

def scanLoop (a : Chars) (p : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if p (atC a i) then scanLoop a p n (i+1) else i

def scan (a : Chars) (i : Nat) (p : Char → Bool) : Nat :=
  scanLoop a p (a.size - i) i

def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
  (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 ||
  n == 8287 || n == 12288

def alpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def nameChar (c : Char) : Bool :=
  alpha c || digit c || c == '_' || c == '-' || c == '\''

def schemeChar (c : Char) : Bool :=
  alpha c || digit c || c == '+' || c == '-' || c == '.'

def pathChar (c : Char) : Bool := schemeChar c || c == '_'

def uriChar (c : Char) : Bool :=
  pathChar c || "/?:@&=$,!~*'%".toList.contains c

def kw (s : String) : Bool :=
  ["assert","else","if","in","inherit","let","or","rec","then","with"].contains s

inductive Frame where
  | quote (indented : Bool)
  | brace
  | interp
  | path
  deriving Inhabited, BEq

structure Piece where
  k : String
  past : Nat
  stack : List Frame

def blockEnd (a : Chars) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if atC a i == '*' && atC a (i+1) == '/' then some (i+2)
    else blockEnd a n (i+1)

/-- Consume one run of un-tokenized string text, respecting Nix's two
    different quoting disciplines. Stop *before* an interpolation or close. -/
def textEnd (a : Chars) (ind : Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    if i ≥ a.size then a.size else
    let c := atC a i
    let d := atC a (i+1)
    if c == '$' && d == '{' then i
    else if c == '$' && d == '$' then textEnd a ind n (i+2)
    else if !ind && c == '"' then i
    else if !ind && c == '\\' then textEnd a ind n (min a.size (i+2))
    else if ind && c == '\'' && d == '\'' then
      match atC a (i+2) with
      | '\'' | '$' => textEnd a ind n (i+3)
      | '\\' => textEnd a ind n (min a.size (i+4))
      | _ => i
    else textEnd a ind n (i+1)

def strPiece (a : Chars) (i : Nat) (ind : Bool) (rest : List Frame) : Piece :=
  let stk := Frame.quote ind :: rest
  if atC a i == '$' && atC a (i+1) == '{' then ⟨"ds",i+2,.interp :: stk⟩
  else
    let j := textEnd a ind (a.size-i) i
    if j == i then ⟨"sEnd", i + (if ind then 2 else 1), rest⟩
    else ⟨if j == a.size then "bad" else "sText", j, stk⟩

def pathPiece (a : Chars) (i j : Nat) (first : Bool) (stk : List Frame) : Piece :=
  let interp := atC a j == '$' && atC a (j+1) == '{'
  let err := j > i && atC a (j-1) == '/' && !interp
  ⟨if err then "bad" else if first then "path" else "frag", j,
   if interp then .path :: stk else stk⟩

def numeric (a : Chars) (i : Nat) (stk : List Frame) : Piece :=
  let whole := scan a i digit
  if atC a whole != '.' then ⟨"int",whole,stk⟩ else
  let dec := scan a (whole+1) digit
  if atC a dec != 'e' && atC a dec != 'E' then ⟨"float",dec,stk⟩ else
  let p := dec + (if atC a (dec+1) == '+' || atC a (dec+1) == '-' then 2 else 1)
  let j := scan a p digit
  ⟨if j == p then "bad" else "float", j, stk⟩

def opPiece (a : Chars) (i : Nat) (stk : List Frame) : Piece :=
  let c := atC a i
  let d := atC a (i+1)
  if c == '.' && d == '.' && atC a (i+2) == '.' then ⟨"...",i+3,stk⟩
  else
    let pair := lexeme a i (i+2)
    if ["++","//","==","!=","<=",">=","&&","||","->","|>","<|"].contains pair then
      ⟨pair,i+2,stk⟩
    else if "()[]+-*/=<>!?.:;,@".toList.contains c then ⟨String.singleton c,i+1,stk⟩
    else ⟨"bad",i+1,stk⟩

def regular (a : Chars) (i : Nat) (stk : List Frame) : Piece :=
  let c := atC a i
  let d := atC a (i+1)
  if white c then ⟨"",scan a (i+1) white,stk⟩
  else if c == '#' then ⟨"",scan a (i+1) (· != '\n'),stk⟩
  else if c == '/' && d == '*' then
    match blockEnd a (a.size-(i+2)) (i+2) with
    | some j => ⟨"",j,stk⟩
    | none => ⟨"bad",a.size,stk⟩
  else if c == '{' then ⟨"{",i+1,.brace :: stk⟩
  else if c == '}' then
    match stk with
    | .interp :: rest => ⟨"de",i+1,rest⟩
    | .brace :: rest => ⟨"}",i+1,rest⟩
    | _ => ⟨"}",i+1,stk⟩
  else if c == '$' && d == '{' then ⟨"ds",i+2,.interp :: stk⟩
  else if c == '"' then ⟨"sStart",i+1,.quote false :: stk⟩
  else if c == '\'' && d == '\'' then ⟨"sStart",i+2,.quote true :: stk⟩
  else if c == '.' && d == '.' && atC a (i+2) == '.' then ⟨"...",i+3,stk⟩
  else if c == '~' then
    if d == '/' then pathPiece a i (scan a (i+2) (fun x => pathChar x || x == '/')) true stk
    else ⟨"bad",min a.size (i+2),stk⟩
  else
    let j := scan a i pathChar
    let afterSlash := atC a (j+1)
    if atC a j == '/' && j+1 < a.size && !white afterSlash &&
       afterSlash != '/' && afterSlash != '*' then
      pathPiece a i (scan a (j+1) (fun x => pathChar x || x == '/')) true stk
    else if alpha c && atC a j == ':' && uriChar (atC a (j+1)) &&
         (scan a i schemeChar == j) then ⟨"uri",scan a (j+1) uriChar,stk⟩
    else if alpha c || c == '_' then
      let n := scan a (i+1) nameChar
      let name := lexeme a i n
      ⟨if kw name then name else "id",n,stk⟩
    else if digit c || (c == '.' && digit d) then numeric a i stk
    else if c == '<' then
      let n := scan a (i+1) fun x => pathChar x || x == '/'
      if atC a n == '>' then ⟨"path",n+1,stk⟩ else opPiece a i stk
    else opPiece a i stk

def nextPiece (a : Chars) (i : Nat) : List Frame → Piece
  | .quote ind :: rest => strPiece a i ind rest
  | .path :: rest =>
    if atC a i == '$' && atC a (i+1) == '{' then ⟨"ds",i+2,.interp :: .path :: rest⟩
    else if pathChar (atC a i) || atC a i == '/' then
      pathPiece a i (scan a i (fun c => pathChar c || c == '/')) false rest
    else regular a i rest
  | stk => regular a i stk

def tokenizeLoop (a : Chars) : Nat → Nat → Nat → List Frame → Array Tok → Array Tok
  | 0, _, _, _, acc => acc
  | n+1, i, bytes, stk, acc =>
    if i ≥ a.size then acc else
    let p := nextPiece a i stk
    let raw := lexeme a i p.past
    let pastBytes := bytes + raw.utf8ByteSize
    let acc := if p.k == "" then acc else acc.push ⟨p.k,raw,⟨i,p.past⟩,bytes,pastBytes⟩
    tokenizeLoop a n p.past pastBytes p.stack acc

def tokenize (a : Chars) : Array Tok := tokenizeLoop a a.size 0 0 [] #[]

def tokenName (k : String) : String := "TOKEN_" ++ (match k with
  | "id" => "IDENT"
  | "int" => "INTEGER"
  | "float" => "FLOAT"
  | "uri" => "URI"
  | "path" | "frag" => "PATH"
  | "ds" => "INTERPOL_START"
  | "de" => "INTERPOL_END"
  | "sStart" => "STRING_START"
  | "sEnd" => "STRING_END"
  | "sText" => "STRING_CONTENT"
  | "bad" => "ERROR"
  | "(" => "L_PAREN"
  | ")" => "R_PAREN"
  | "{" => "L_BRACE"
  | "}" => "R_BRACE"
  | "[" => "L_BRACK"
  | "]" => "R_BRACK"
  | ":" => "COLON"
  | ";" => "SEMICOLON"
  | "?" => "QUESTION"
  | "." => "DOT"
  | "," => "COMMA"
  | "@" => "AT"
  | "..." => "ELLIPSIS"
  | "=" => "ASSIGN"
  | "+" => "ADD"
  | "-" => "SUB"
  | "*" => "MUL"
  | "/" => "DIV"
  | ">" => "MORE"
  | "<" => "LESS"
  | "==" => "EQUAL"
  | "!=" => "NOT_EQUAL"
  | "<=" => "LESS_OR_EQ"
  | ">=" => "MORE_OR_EQ"
  | "&&" => "AND_AND"
  | "||" => "OR_OR"
  | "//" => "UPDATE"
  | "++" => "CONCAT"
  | "!" => "INVERT"
  | "->" => "IMPLICATION"
  | "<|" => "PIPE_LEFT"
  | "|>" => "PIPE_RIGHT"
  | s => s.toUpper)

end Statix.Lexer
