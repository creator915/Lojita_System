import Ty.Types
namespace Ty.Lex
open Ty.Types

abbrev Tokens := List String
def inner (s : String) := ((s.drop 1).dropEnd 1).toString
def isGrp (s : String) := s.startsWith "("
def isBody (s : String) := s.startsWith "["
def ident (c : Char) := c.isAlpha || c == '_' || c.toNat > 127
def idMore (c : Char) := ident c || c.isDigit || c == '-'
def close : Char → Char
  | '(' => ')'
  | '[' => ']'
  | '{' => '}'
  | c => c

def readGroup (cs : List Char) (op : Char) :
    Except String (String × List Char) := do
  let mut stack := [close op]
  let mut str := String.singleton op
  let mut escaped := false
  let mut pos := 0
  let mut lineComment := false
  for c in cs do
    pos := pos+1
    str := str.push c
    let top := stack.headD ' '
    if lineComment then
      if c == '\n' then lineComment := false
    else if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if top == c then
      stack := stack.tail
      if stack.isEmpty then return (str, cs.drop pos)
    else if top != '"' && top != '$' && top != '\x60' then
      if top != ']' && str.endsWith "//" then lineComment := true
      else if "([{".toList.contains c || (top != ']' && c == '"') || c == '$' || c == '\x60' then
        stack := close c :: stack
  throw (match stack.headD ' ' with | '"' => "unclosed string" | '$' => "unclosed math equation" | _ => "unclosed delimiter")

def readNum (cs : List Char) : String × List Char := Id.run do
  let mut str := ""
  let mut rest := cs
  let mut dot := false
  for c in cs do
    if c == '.' && !dot && ((rest.tail.headD ' ').isDigit || str.isEmpty) then dot := true
    else if c == '%' then return (str.push c,rest.tail)
    else if (c == '-' || c == '+') && (str.endsWith "e" || str.endsWith "E") && (rest.tail.headD ' ').isDigit then pure ()
    else if !c.isAlphanum then break
    str := str.push c
    rest := rest.tail
  return (str, rest)

def badchar (c : Char) := "the character " ++ String.singleton '\x60' ++ String.singleton c ++ "\x60 is not valid in code" ++
  (if c == '#' then "\n = hint: you are already in code mode\n = hint: try removing the \x60#\x60" else "")

def lex (s : String) (lines := true) : Except String Tokens := do
  let mut cs := s.toList
  let mut ts : Tokens := []
  for _ in [:cs.length] do
    let c :: rest := cs | break
    let d := rest.headD ' '
    cs := rest
    if c.isWhitespace then
      if lines && c == '\n' && !["",";","=","=>",",","+","-","*","/","and","or"].contains (ts.headD "") then
        ts := ";" :: ts
      continue
    if c == '/' && d == '/' then
      cs := rest.dropWhile (· != '\n')
      continue
    if c == '/' && d == '*' then
      let r := String.intercalate "*/" ((String.ofList rest.tail).splitOn "*/").tail
      cs := r.toList
      continue
    if "([{\"$\x60".toList.contains c then
      let (g,t) ← readGroup rest c
      ts := g :: ts
      cs := t
    else if c.isDigit || (c == '.' && d.isDigit) then
      let (num,t) := readNum (c::rest)
      ts := num :: ts
      cs := t
    else if ident c then
      let name := rest.takeWhile idMore
      let id := String.ofList (c::name)
      if id == "else" && ts.head? == some ";" then ts := ts.tail
      ts := id :: ts
      cs := rest.drop name.length
    else if c == '<' && idMore d && (rest.dropWhile (fun x => idMore x || x == ':' || x == '.')).head? == some '>' then
      let label := rest.takeWhile (· != '>')
      ts := String.ofList (c :: label ++ ['>']) :: ts
      cs := rest.drop (label.length+1)
    else if c == '<' && idMore d then throw "unclosed label"
    else if ") ]}".toList.contains c then throw ("unexpected closing delimiter")
    else if !"+-*/=,.:;<>!".toList.contains c then throw (badchar c)
    else
      let op := String.ofList [c,d]
      if ["==", "!=", "=>", "..", "<=", ">=", "+=", "-=", "*=", "/="].contains op then
        ts := op :: ts
        cs := rest.tail
      else
        if c == '.' && ts.head? == some ";" then ts := ts.tail
        ts := String.singleton c :: ts
  return ts.reverse

def hexNat (xs : List Char) : Nat := xs.foldl (fun a c =>
  16*a + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

def unquote (s : String) : Except String String := do
  let mut out := ""
  let mut rest := (inner s).toList
  for _ in [:rest.length] do
    let c::cs := rest | break
    rest := cs
    if c != '\\' then
      out := out.push c
      continue
    let d::ds := cs | throw "invalid escape sequence"
    rest := ds
    match d with
    | 'n' => out := out.push '\n'
    | 'r' => out := out.push '\r'
    | 't' => out := out.push '\t'
    | '\\' | '"' => out := out.push d
    | 'u' =>
      let digits := ds.tail.takeWhile (· != '}')
      out := out.push (Char.ofNat (hexNat digits))
      rest := ds.drop (digits.length+2)
    | _ => throw ("invalid escape sequence: \\" ++ String.singleton d)
  return out

def split (ts : Tokens) (sep : String) : List Tokens :=
  let (acc,rev) := ts.foldl (fun (acc,rev) t =>
    if t == sep then (rev.reverse :: acc, []) else (acc,t :: rev)) (([] : List Tokens), ([] : Tokens))
  (rev.reverse :: acc).reverse

def parts (ts : Tokens) := (split ts ",").filter (!·.isEmpty)

def priority : String → Nat
  | "or" => 1
  | "and" => 2
  | "==" | "!=" | "<" | ">" | "<=" | ">=" | "in" => 3
  | "+" | "-" => 4
  | "*" | "/" => 5
  | _ => 6

def operator (ts : Tokens) : Option (Tokens × String × Tokens) := Id.run do
  let mut prec := 6
  let mut found := none
  let mut prev := ""
  for t in ts, i in [:ts.length] do
    let p := priority t
    if p < 6 && p ≤ prec && i > 0 && priority prev == 6 then
      prec := p
      found := some (if t == "in" && prev == "not" then (ts.take (i-1),"not in",ts.drop (i+1))
                     else (ts.take i,t,ts.drop (i+1)))
    prev := t
  return found

end Ty.Lex
