import Tmd.Types
namespace Tmd.Syntax
open Tmd.Types

structure Tok where
  sym : String
  val : String
  pos : Nat
  len : Nat
  deriving Inhabited

def message (src msg : String) (pos len : Nat) (why : String := "unexpected token") (hint : String := "") :=
  let line := (src.splitOn "\n").head?.getD ""
  let atByte := min line.utf8ByteSize ((src.take pos).toString.utf8ByteSize)
  let width := max 1 (min (line.length - pos) len)
  "error: " ++ msg ++ "\n" ++ (if src.isEmpty then "" else "  --> query\n  |\n1 | " ++ line ++
    "\n    " ++ rep atByte ' ' ++ rep width '^' ++ "  " ++ why ++ "\n") ++
    (if hint.isEmpty then "" else "  = help: " ++ hint ++ "\n") ++ "\n"

def unquote (src : String) (delim : Char) (start : Nat) :
    List Char → Nat → List Char → Except String (String × Nat × List Char)
  | [], pos, _ => .error (message src "Unterminated string literal" start (pos-start) "string not closed")
  | '\\' :: c :: rest, pos, rev =>
    let c'? := match c with
      | '\\' | '"' | '\'' => some c | 't' => some '\t' | 'n' => some '\n' | 'r' => some '\r' | _ => none
    match c'? with
    | some v => unquote src delim start rest (pos+2) (v::rev)
    | none => .error (message src ("Invalid escape sequence '\\" ++ String.singleton c ++ "'") (pos+1) 1 "invalid escape")
  | c :: rest, pos, rev =>
    if c == delim then .ok (String.ofList rev.reverse, pos+1, rest)
    else unquote src delim start rest (pos+1) (c::rev)

def letter (c : Char) : Bool :=
  c.isAlpha || c == '_' || let n := c.toNat
    (0xc0 ≤ n && n ≤ 0x2af && n != 0xd7 && n != 0xf7) || (0x370 ≤ n && n ≤ 0x52f) ||
    (0x5d0 ≤ n && n ≤ 0x5ea) || (0x620 ≤ n && n ≤ 0x64a) ||
    (0x3040 ≤ n && n ≤ 0x30ff) || (0x3400 ≤ n && n ≤ 0x9fff) ||
    (0xac00 ≤ n && n ≤ 0xd7a3) || (0x1d400 ≤ n && n ≤ 0x1d7ff)

def lexAux (src : String) : Nat → List Char → Nat → List Tok → Except String (List Tok)
  | 0, _, _, acc | _+1, [], _, acc => .ok acc.reverse
  | n+1, c::cs, p, acc => do
    if c.isWhitespace then lexAux src n cs (p+1) acc else
    if c == '"' || c == '\'' then
      let (v,q,rest) ← unquote src c p cs (p+1) []
      lexAux src n rest q (⟨"string",v,p,q-p⟩::acc)
    else if letter c then
      let tail := cs.takeWhile (fun x => letter x || x.isDigit)
      let s := String.ofList (c::tail)
      let kind := if ["true","false","null","if","then","else","end","not","and","or"].contains s then s else "identifier"
      lexAux src n (cs.drop tail.length) (p+tail.length+1) (⟨kind,s,p,tail.length+1⟩::acc)
    else if c.isDigit || (c == '-' && cs.head?.any Char.isDigit) then
      let lead := cs.takeWhile (fun x => x.isDigit || x == '.')
      let suffix := cs.drop lead.length
      let tail := match suffix with
        | expCh :: sign :: ds => if expCh == 'e' || expCh == 'E' then
            if sign == '-' || sign == '+' then lead ++ [expCh,sign] ++ ds.takeWhile Char.isDigit
            else lead ++ [expCh] ++ (sign::ds).takeWhile Char.isDigit
          else lead
        | [expCh] => if expCh == 'e' || expCh == 'E' then lead ++ [expCh] else lead
        | [] => lead
      let num := String.ofList (c::tail)
      lexAux src n (cs.drop tail.length) (p+tail.length+1) (⟨"number",num,p,tail.length+1⟩::acc)
    else
      let pair := String.ofList (c::cs.take 1)
      let single := String.singleton c
      if [">>","!=","==","<=",">=","//"].contains pair then
        lexAux src n (cs.drop 1) (p+2) (⟨pair,pair,p,2⟩::acc)
      else if ".()[]{},:|<>?-+*/%".toList.contains c then
        lexAux src n cs (p+1) (⟨single,single,p,1⟩::acc)
      else
        let hint := match c with
          | '!' => "Use 'not' for negation or '!=' for inequality"
          | '=' => "Use '==' for equality comparison" | _ => ""
        .error (message src ("Unexpected character '" ++ single ++ "'") p 1 "unexpected character" hint)

def lex (s : String) := lexAux s (s.length+1) s.toList 0 []

inductive Expr
  | ident
  | sel (s : String)
  | literal (v : V)
  | number (s : String)
  | fn (name raw : String) (args : List Expr)
  | bin (op : String) (l r : Expr)
  | neg (e : Expr)
  | arr (e : Option Expr)
  | obj (entries : List (String × Expr))
  | cond (c yes no : Expr)
  deriving Inhabited

abbrev P := Nat → List Tok → Except String (Expr × List Tok)

def peek (ts : List Tok) := ts.head?.map Tok.sym |>.getD ""

def expected (src want : String) (ts : List Tok) :=
  let (found,pos,len) := match ts.head? with
    | none => ("end of input",src.length,1)
    | some t => (if ["identifier","string","number"].contains t.sym then t.sym else "'"++t.sym++"'",t.pos,t.len)
  message src ("Expected "++want++", found "++found) pos len

def requireTok (src k : String) (ts : List Tok) : Except String (List Tok) :=
  if peek ts == k then .ok (ts.drop 1) else .error (expected src ("'"++k++"'") ts)

def argsLoop (src : String) (parse : P) : Nat → List Tok → Except String (List Expr × List Tok)
  | 0, ts => .error (expected src "')'" ts)
  | n+1, ts => do
    let (v,ts) ← parse 2 ts
    if peek ts == "," then
      let (vs,ts) ← argsLoop src parse n (ts.drop 1)
      return (v::vs,ts)
    return ([v], ← requireTok src ")" ts)

def fieldsLoop (src : String) (parse : P) : Nat → List Tok → Except String (List (String × Expr) × List Tok)
  | 0, ts => .error (expected src "'}'" ts)
  | n+1, ts => do
    let some key := ts.head? | throw (expected src "one of identifier, string" ts)
    if !(["string","identifier"].contains key.sym) then throw (expected src "one of identifier, string" ts)
    let more ← requireTok src ":" (ts.drop 1)
    let (v,ts) ← parse 2 more
    if peek ts == "," then
      let (vs,ts) ← fieldsLoop src parse n (ts.drop 1)
      return ((key.val,v)::vs,ts)
    return ([(key.val,v)], ← requireTok src "}" ts)

def prec (s : String) := match s with
  | "," => 1 | "|" => 2 | "//" => 3 | "or" => 4 | "and" => 5
  | "==" | "!=" | "<" | ">" | "<=" | ">=" => 6
  | "+" | "-" => 7 | "*" | "/" | "%" => 8 | ">>" => 9 | _ => 0

def sliced (src : String) (p q : Nat) : String :=
  String.ofList ((src.toList.drop p).take (q-p))

def closeKeyword (src k msg : String) (ts : List Tok) : Except String (List Tok) :=
  if peek ts == k then .ok (ts.drop 1)
  else .error (message src msg (ts.head?.map Tok.pos |>.getD src.length) (ts.head?.map Tok.len |>.getD 1) ("expected '"++k++"'"))

def atom (src : String) (parse : P) (ts : List Tok) : Except String (Expr × List Tok) := do
  let t::rest := ts | throw (expected src "expression" [])
  match t.sym with
  | "." =>
    if let k::more := rest then
      if k.sym == "identifier" then return (.sel ("."++k.val), more)
      if !(["|",",",")","]",">",">>"].contains k.sym) then throw (expected src "identifier" rest)
    return (.ident,rest)
  | "number" => return (.number t.val,rest)
  | "string" => return (.literal (.str t.val),rest)
  | "true" => return (.literal (.bool true),rest)
  | "false" => return (.literal (.bool false),rest)
  | "null" => return (.literal V.null,rest)
  | "(" =>
    let (v,more) ← parse 1 rest
    return (v,← requireTok src ")" more)
  | "[" =>
    if peek rest == "]" then return (.arr none,rest.drop 1)
    let (v,more) ← parse 1 rest
    return (.arr (some v), ← requireTok src "]" more)
  | "{" =>
    if peek rest == "}" then return (.obj [],rest.drop 1)
    let (fields,more) ← fieldsLoop src parse (rest.length+1) rest
    return (.obj fields,more)
  | "if" =>
    let (c,ts) ← parse 1 rest
    let ts ← closeKeyword src "then" "Expected 'then' after condition" ts
    let (yes,ts) ← parse 1 ts
    let (no,ts) ← if peek ts == "else" then parse 1 (ts.drop 1) else pure (.literal V.null,ts)
    let ts ← closeKeyword src "end" "Expected 'end' to close conditional" ts
    return (.cond c yes no,ts)
  | "-" =>
    let (e,ts) ← parse 9 rest
    return (.bin "negate" (.literal V.null) e,ts)
  | "not" =>
    let (e,ts) ← parse 9 rest
    return (.neg e,ts)
  | "identifier" =>
    if peek rest == "(" then
      let (args,ts) ← if peek (rest.drop 1) == ")" then pure ([],rest.drop 2)
        else argsLoop src parse (rest.length+1) (rest.drop 1)
      let q := ts.head?.map Tok.pos |>.getD src.length
      return (.fn t.val (strip (sliced src t.pos q)) args,ts)
    return (.fn t.val t.val [],rest)
  | _ => throw (expected src "expression" ts)

def filterTail (src : String) (ts : List Tok) : Except String (List Tok) := do
  let k := peek ts
  if k == "]" then return ts.drop 1
  if ["identifier","string","number",":"].contains k then
    let rest := if k == ":" then ts else ts.drop 1
    if (k == ":" || k == "number") && peek rest == ":" then
      let more := rest.drop 1
      return ← requireTok src "]" (if peek more == "number" then more.drop 1 else more)
    return ← requireTok src "]" rest
  throw (message src "Invalid filter: expected filter pattern or index"
    (ts.head?.map Tok.pos |>.getD src.length) (ts.head?.map Tok.len |>.getD 1) "invalid filter")

def selectorTerm (s : String) := [".h",".h1",".h2",".h3",".h4",".h5",".h6",".heading",".headings",".header",".headers",".code",".codeblock",".codeblocks",".pre",".link",".links",".anchor",".a",".image",".images",".img",".blockquote",".blockquotes",".quotes",".quote",".bq",".table",".tables",".list",".lists",".ol",".ul",".p",".para",".paragraph",".paragraphs"].contains ((s.splitOn "[").head?.getD "")

def canFilter (lhs : Expr) : Bool :=
  match lhs with
  | .sel s => selectorTerm s && !(s.splitOn "[" |>.drop 1).any (fun arg =>
      let cs := (strip arg).toList
      cs.head?.any (fun c => c == ':' || c == '-' || c == ']' || c.isDigit))
  | _ => false

def extend (src : String) (parse : P) (minP : Nat) : Nat → Expr → List Tok → Except String (Expr × List Tok)
  | 0, lhs, ts => .ok (lhs,ts)
  | n+1, lhs, ts => do
    let t::rest := ts | return (lhs,[])
    if t.sym == "[" then
      let next ← filterTail src rest
      let q := ((ts.take (ts.length-next.length)).getLast?.map (fun t => t.pos+t.len)).getD src.length
      if ["identifier","string"].contains (peek rest) && !canFilter lhs then
        throw (message src "Invalid filter: expected index, got filter" t.pos (q-t.pos) "invalid filter")
      let lhs := match lhs with
        | .sel s => Expr.sel (s ++ strip (sliced src t.pos q))
        | other => other
      return ← extend src parse minP n lhs next
    if t.sym == "." then
      if peek rest != "identifier" then throw (expected src "identifier" rest)
      let k := rest.head!.val
      return ← extend src parse minP n (.bin "." lhs (.sel ("."++k))) (rest.drop 1)
    let traversal := [">",">>"].contains t.sym && peek rest == "."
    let p := if traversal then 9 else prec t.sym
    if p < minP || p == 0 then return (lhs,ts)
    let (rhs,next) ← parse (p+1) rest
    let e := match lhs,rhs with
      | .sel a, .sel b => if traversal then Expr.sel (a++" "++t.sym++" "++b)
        else Expr.bin t.sym lhs rhs
      | .ident, .sel b => if traversal then Expr.sel (". "++t.sym++" "++b) else Expr.bin t.sym lhs rhs
      | _, _ => if traversal then Expr.bin "traverse" lhs rhs else Expr.bin t.sym lhs rhs
    extend src parse minP n e next

def parseAux (src : String) : Nat → P
  | 0, _, ts => .error (expected src "expression" ts)
  | n+1, minP, ts => do
    let (lhs,ts) ← atom src (parseAux src n) ts
    extend src (parseAux src n) minP (ts.length+1) lhs ts

def parse (src : String) : Except String Expr := do
  let ts ← lex src
  let (e,rest) ← parseAux src (ts.length+2) 1 ts
  if rest.isEmpty then return e else throw (expected src "end of query" rest)

end Tmd.Syntax

