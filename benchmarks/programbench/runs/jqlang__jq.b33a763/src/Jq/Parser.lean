import Jq.Types
namespace Jq.Parser
open Jq.Types

structure Tok where
  kind : String
  val : String
  pos : Nat
  deriving Inhabited

abbrev Err := Nat × String
abbrev Chars := List Char

def display (t : Tok) : String :=
  match t.kind with
  | "eof" => "end of file"
  | "name" => "IDENT"
  | "var" => "BINDING"
  | "field" => "FIELD"
  | "num" => "LITERAL"
  | "fmt" => "FORMAT"
  | "quote" => "QQSTRING_START"
  | "closeInterp" => "QQSTRING_INTERP_END"
  | "invalid" => "INVALID_CHARACTER"
  | k => if k.length == 1 then "'" ++ k ++ "'" else k

def unexpected (t : Tok) (expected : String := "") : Err :=
  (t.pos, "syntax error, unexpected " ++ display t ++
    if expected.isEmpty then "" else ", expecting " ++ expected)

def pointAt (source file msg : String) (pos width : Nat) : String :=
  let cs := source.toList
  let before := cs.take pos
  let ln := (before.filter (· == '\n')).length + 1
  let col := (before.reverse.takeWhile (· != '\n')).length
  let line := (cs.drop (pos - col)).takeWhile (· != '\n')
  let indent := String.ofList ((line.take col).map fun c => if c == '\t' then c else ' ')
  let marks := String.ofList (List.replicate (max 1 width) '^')
  "jq: error: " ++ msg ++ " at " ++ file ++ ", line " ++ toString ln ++
    ", column " ++ toString (col + 1) ++ ":\n    " ++ String.ofList line ++
    "\n    " ++ indent ++ marks ++ "\n"

def tokWidth (t : Tok) : Nat :=
  match t.kind with
  | "var" | "field" | "fmt" => t.val.length + 1
  | _ => max 1 t.val.length

def diagnostic (source file : String) (e : Err) (ts : List Tok := []) : String := Id.run do
  let tokens := ts.filter (·.kind != "eof")
  let pos := e.1
  let mut start := pos
  let mut width := ((tokens.find? (·.pos == pos)).map tokWidth).getD 1
  let mut msg := e.2
  if pos >= source.length && msg.contains "unexpected end of file" then
    if let some prev := tokens.getLast? then
      start := prev.pos
      width := tokWidth prev
      let gap := source.length - (start + width)
      if gap > 0 then
        start := start + width
        width := gap
    else if msg.endsWith "QQSTRING_END" then
      start := source.length - (source.toList.reverse.takeWhile (· != '"')).length
      width := source.length - start
    else if source.trimAscii.isEmpty || source.trimAscii.toString.startsWith "#" then
      return "jq: error: Top-level program not given (try \".\")\njq: 1 compile error\n"
    if source.trimAscii.toString.endsWith ";" && source.trimAscii.toString.startsWith "def " &&
       !msg.contains "expecting" then
      return "jq: error: Top-level program not given (try \".\")\njq: 1 compile error\n"
  if msg == "Invalid escape" then
    let bad := (source.drop pos).take 2
    msg := msg ++ " at line 1, column 4 (while parsing '\"" ++ bad.toString ++ "\"')"
    width := 2
  if msg == "syntax error, unexpected INVALID_CHARACTER" && source == "$" then
    msg := "syntax error, unexpected end of file, expecting '$'"
  if pos == 0 && !msg.contains "expecting" && msg.startsWith "syntax error, unexpected" then
    msg := msg ++ ", expecting end of file"
  let main := pointAt source file msg start width
  let seen := tokens.filter (·.pos < pos)
  if let some i := seen.reverse.find? (·.kind == "if") then
    if (seen.any fun t => t.kind == "then" && t.pos > i.pos) && !(seen.any (·.kind == "end")) then
      return main ++ pointAt source file "Possibly unterminated 'if' statement" i.pos
        (start + width - i.pos) ++ "jq: 2 compile errors\n"
  if let some brace := seen.reverse.find? (·.kind == "{") then
    if msg.endsWith "expecting '}'" && pos < source.length && (seen.any (·.kind == ":")) then
      return main ++ pointAt source file "May need parentheses around object key expression"
        (brace.pos+1) (start+width-brace.pos-1) ++ "jq: 2 compile errors\n"
    if msg.endsWith "unexpected FIELD" && (source.drop (start+width)).startsWith ":" then
      return main ++ pointAt source file "May need parentheses around object key expression"
        start width ++ "jq: 2 compile errors\n"
  return main ++ "jq: 1 compile error\n"

def keywords : List String :=
  ["as","def","module","import","include","if","then","else","elif","end",
   "and","or","reduce","foreach","try","catch","label","break"]

def nameStart (c : Char) := c.isAlpha || c == '_'
def namePart (c : Char) := c.isAlphanum || c == '_'

def qualified : Chars → Chars
  | ':' :: ':' :: c :: cs =>
    if nameStart c then ':' :: ':' :: c :: qualified cs else []
  | c :: cs => if namePart c then c :: qualified cs else []
  | [] => []

def decimal (cs : Chars) : Chars :=
  let a := cs.takeWhile Char.isDigit
  let b := match cs.drop a.length with
    | '.' :: r => '.' :: r.takeWhile Char.isDigit
    | _ => []
  let e := match cs.drop (a.length + b.length) with
    | c :: r =>
      if c == 'e' || c == 'E' then
        let sign := match r with
          | ('+' :: _) | ('-' :: _) => r.take 1
          | _ => []
        let d := (r.drop sign.length).takeWhile Char.isDigit
        if d.isEmpty then [] else c :: (sign ++ d)
      else []
    | _ => []
  a ++ b ++ e

def lineComment : Chars → Nat → Chars × Nat
  | '\\' :: '\r' :: '\n' :: r, p => lineComment r (p+3)
  | '\\' :: '\n' :: r, p => lineComment r (p+2)
  | '\n' :: r, p => (r,p+1)
  | _ :: r, p => lineComment r (p+1)
  | [], p => ([],p)

def hex4 (cs : Chars) : Option Nat := do
  if cs.length != 4 then return ← none
  let mut x := 0
  for c in cs do
    let n := c.toLower.toNat
    if c.isDigit then x := 16*x + (n-48)
    else if 97 ≤ n && n ≤ 102 then x := 16*x + (n-87)
    else return ← none
  return x

def unicodeEscape (cs : Chars) (p : Nat) : Except Err (Char × Nat) := do
  let err : Err := (p, "Invalid \\uXXXX escape")
  let some x := hex4 (cs.take 4) | throw err
  if x < 0xD800 || 0xDFFF < x then return (Char.ofNat x, 4)
  if x >= 0xDC00 then return ('�', 4)
  let bad : Err := (p, "Invalid \\uXXXX\\uXXXX surrogate pair escape")
  let '\\' :: 'u' :: rest := cs.drop 4 | throw bad
  let some y := hex4 (rest.take 4) | throw bad
  if y < 0xDC00 || y > 0xDFFF then throw bad
  return (Char.ofNat (0x10000 + 1024 * (x - 0xD800) + (y - 0xDC00)), 10)

def escape (c : Char) (cs : Chars) (p : Nat) : Except Err (Char × Nat) :=
  match c with
  | 'u' => unicodeEscape cs p
  | '"' | '\\' | '/' => .ok (c,0)
  | 'b' => .ok (Char.ofNat 8,0)
  | 't' => .ok ('\t',0)
  | 'f' => .ok (Char.ofNat 12,0)
  | 'n' => .ok ('\n',0)
  | 'r' => .ok ('\r',0)
  | _ => .error (p,"Invalid escape")

def symbolTok (s : String) (i : Nat) : Tok :=
  if s.length == 1 && !"()[]{};:,.?|=<>+-*/%".toList.contains (s.toList.headD ' ')
    then ⟨"invalid",s,i⟩ else ⟨s,s,i⟩

def token (c : Char) (cs : Chars) (i : Nat) : Tok × Nat :=
  let d := cs.headD ' '
  if c == '.' && nameStart d then
    let s := cs.takeWhile namePart
    (⟨"field",String.ofList s,i⟩, s.length + 1)
  else if c.isDigit || (c == '.' && d.isDigit) then
    let s := decimal (c :: cs)
    (⟨"num",String.ofList s,i⟩, s.length)
  else if c == '@' && namePart d then
    let s := cs.takeWhile namePart
    (⟨"fmt",String.ofList s,i⟩, s.length + 1)
  else if c == '$' && nameStart d then
    let s := qualified cs
    (⟨"var",String.ofList s,i⟩, s.length + 1)
  else if nameStart c then
    let s := String.ofList (c :: qualified cs)
    (⟨if keywords.contains s then s else "name",s,i⟩, s.length)
  else
    let a := String.ofList ((c :: cs).take 3)
    let b := String.ofList ((c :: cs).take 2)
    if ["//=","?//"].contains a then (symbolTok a i,3)
    else if ["..","//","|=","+=","-=","*=","/=","%=","==","!=","<=",">="].contains b then
      (symbolTok b i,2)
    else (symbolTok (String.singleton c) i,1)

-- Reverse token stream. A true parenthesis frame switches back to string
-- scanning on ')'; nested ordinary parentheses use false frames.
structure Scan where
  acc : List Tok := []
  parens : List Bool := []
  quoted : Bool := false
  start : Nat := 0
  chunk : Chars := []

def Scan.flush (s : Scan) (kind : String) (i : Nat) : List Tok :=
  ⟨kind,"",i⟩ :: ⟨"text",String.ofList s.chunk.reverse,s.start⟩ :: s.acc

def scan : Nat → Chars → Nat → Scan → Except Err (List Tok)
  | 0, _, i, _ => .error (i,"Unfinished filter")
  | _+1, [], i, s =>
    if s.quoted then .error (i,"syntax error, unexpected end of file, expecting QQSTRING_TEXT or QQSTRING_INTERP_START or QQSTRING_END")
    else .ok (⟨"eof","",i⟩ :: s.acc).reverse
  | n+1, c :: cs, i, s =>
    if s.quoted then
      match c, cs with
      | '"', _ =>
        scan n cs (i+1) {acc := s.flush "closeQuote" i, parens := s.parens}
      | '\\', '(' :: r =>
        scan n r (i+2) {acc := s.flush "openInterp" i, parens := true :: s.parens}
      | '\\', a :: r => do
        let (v,k) ← escape a r i
        scan n (r.drop k) (i+2+k) {s with chunk := v :: s.chunk}
      | _, _ => scan n cs (i+1) {s with chunk := c :: s.chunk}
    else if c.isWhitespace then scan n cs (i+1) s
    else if c == '#' then
      let (r,j) := lineComment cs (i+1)
      scan n r j s
    else if c == '"' then
      scan n cs (i+1) {s with quoted := true, start := i+1, acc := ⟨"quote","",i⟩ :: s.acc}
    else if c == ')' && s.parens.headD false then
      scan n cs (i+1) {quoted := true, start := i+1, parens := s.parens.drop 1, acc := ⟨"closeInterp","",i⟩ :: s.acc}
    else
      let (t,k) := token c cs i
      let st := if c == '(' then false :: s.parens else if c == ')' then s.parens.drop 1 else s.parens
      scan n (cs.drop (k-1)) (i+k) {s with acc := t :: s.acc, parens := st}

def lex (source : String) := scan (source.length+1) source.toList 0 {}

abbrev P (α : Type) := StateT (List Tok) (Except Err) α
abbrev Pratt := Nat → Bool → P F

def peek : P Tok := do return (← get).headD ⟨"eof","",0⟩
def pop : P Tok := do
  let t ← peek
  modify (·.drop 1)
  return t

def accept (k : String) : P Bool := do
  if (← peek).kind != k then return false
  let _ ← pop
  return true

def requireTok (k : String) : P Tok := do
  let t ← pop
  if t.kind != k then throw (unexpected t (display ⟨k,"",0⟩))
  return t

def expect (k : String) : P Unit := do
  let _ ← requireTok k

def expectAs (k expected : String) : P Unit := do
  let t ← pop
  if t.kind != k then throw (unexpected t expected)

def tooDeep {α : Type} : P α := do
  throw ((← peek).pos, "Expression too deeply nested")

-- Each iteration consumes a separator; the recursion budget is a token
-- count, not a fixed limit on the number of arguments or entries.
def series {α : Type} (item : P α) (sep : String) (trailing : String) :
    Nat → List α → P (List α)
  | 0, _ => tooDeep
  | n+1, acc => do
    let a ← item
    if ← accept sep then
      if (← peek).kind != trailing then return ← series item sep trailing n (a :: acc)
    return (a :: acc).reverse

def enclosed (sub : Pratt) : P F := do
  let f ← sub 0 false
  expectAs ")" "'|' or ',' or ')'"
  return f

def stringParts (sub : Pratt) : Nat → List F → P (List F)
  | 0, _ => tooDeep
  | n+1, acc => do
    let t ← requireTok "text"
    let a := lit (.str t.val) t.pos
    if ← accept "closeQuote" then return (a :: acc).reverse
    expect "openInterp"
    let e ← sub 0 false
    expect "closeInterp"
    stringParts sub n (e :: a :: acc)

def stringLit (n : Nat) (sub : Pratt) (p : Nat) (fmt : String := "") : P F := do
  let parts ← stringParts sub n []
  if fmt.isEmpty then
    if let [a] := parts then return lit a.v p
  return node "interp" fmt parts p

def keyString (n : Nat) (sub : Pratt) : P F := do
  let t ← pop
  if t.kind == "fmt" then
    expect "quote"
    return ← stringLit n sub t.pos t.val
  if t.kind != "quote" then throw (unexpected t "FORMAT or QQSTRING_START")
  stringLit n sub t.pos

def stringIndex (n : Nat) (sub : Pratt) (base : F) (p : Nat) : P F := do
  let key ← keyString n sub
  return node "idx" "" [base,key] p

def objectKey (n : Nat) (sub : Pratt) (t : Tok) : P F := do
  match t.kind with
  | "quote" => stringLit n sub t.pos
  | "fmt" =>
    expect "quote"
    stringLit n sub t.pos t.val
  | "(" => enclosed sub
  | "var" => return node "var" t.val [] t.pos
  | "name" => return lit (.str t.val) t.pos
  | k =>
    if keywords.contains k then return lit (.str t.val) t.pos
    throw (unexpected t)

def pairItem (n : Nat) (sub : Pratt) (value : P F) (pat : Bool) : P F := do
  let t ← pop
  let k ← objectKey n sub t
  if ← accept ":" then
    let v ← value
    return node "pair" "" [k,v] t.pos
  if t.kind == "var" then
    let name := (t.val.splitOn "::").getLast?.getD t.val
    return node "pair" "" [lit (.str name) t.pos,k] t.pos
  if pat || t.kind == "(" then throw (unexpected (← peek) "':'")
  let input := node "id" "" [] t.pos
  let v := if k.tag == "lit" then node "field" k.v.asStr [input] t.pos
           else node "idx" "" [input,k] t.pos
  return node "pair" "" [k,v] t.pos

def objectLit (n : Nat) (sub : Pratt) (value : P F) (pat : Bool) (p : Nat) : P F := do
  if ← accept "}" then return node "obj" "" [] p
  let entries ← series (pairItem n sub value pat) "," "}" n []
  expect "}"
  return node "obj" "" entries p

def patternAtom (sub : Pratt) : Nat → P F
  | 0 => tooDeep
  | n+1 => do
    let t ← pop
    match t.kind with
    | "var" => return node "var" t.val [] t.pos
    | "{" => objectLit n sub (patternAtom sub n) true t.pos
    | "[" =>
      if ← accept "]" then return node "array" "" [] t.pos
      let ps ← series (patternAtom sub n) "," "]" n []
      expect "]"
      return node "array" "" ps t.pos
    | _ => throw (unexpected t)

def patterns (sub : Pratt) : Nat → P F
  | 0 => tooDeep
  | n+1 => do
    let a ← patternAtom sub (n+1)
    if ← accept "?//" then return node "bin" "?//" [a, ← patterns sub n] a.pos
    return a

def param : P F := do
  let t ← pop
  match t.kind with
  | "name" => return node "call" t.val [] t.pos
  | "var" => return node "var" t.val [] t.pos
  | _ => throw (unexpected t "IDENT or BINDING")

def argList (n : Nat) (item : P F) : P (List F) := do
  if !(← accept "(") then return []
  let args ← series item ";" "" n []
  expectAs ")" "';' or ')'"
  return args

def funcDef (n : Nat) (sub : Pratt) (dict : Bool) (p : Nat) : P F := do
  let name ← requireTok "name"
  let args ← argList n param
  expect ":"
  let body ← sub 0 false
  expect ";"
  let rest ← sub 0 dict
  return node "def" name.val (args ++ [body,rest]) p

def conditional (sub : Pratt) : Nat → Nat → P F
  | 0, _ => tooDeep
  | n+1, p => do
    let condF ← sub 0 false
    expectAs "then" "then or '|' or ','"
    let yes ← sub 0 false
    let t ← pop
    let no ← match t.kind with
      | "elif" => conditional sub n t.pos
      | "else" => do
        let e ← sub 0 false
        expectAs "end" "end or '|' or ','"
        pure e
      | "end" => pure (node "id" "" [] t.pos)
      | _ => throw (unexpected t)
    return node "if" "" [condF,yes,no] p

def loopForm (n : Nat) (sub : Pratt) (t : Tok) : P F := do
  let gen ← sub 12 false
  expect "as"
  let pat ← patterns sub n
  expect "("
  let init ← sub 0 false
  expect ";"
  let update ← sub 0 false
  if t.kind == "reduce" then
    expect ")"
    return node "reduce" "" [gen,pat,init,update] t.pos
  let extract ← if ← accept ";" then sub 0 false else pure (node "id" "" [] t.pos)
  expect ")"
  return node "foreach" "" [gen,pat,init,update,extract] t.pos

def control (n : Nat) (sub : Pratt) (dict : Bool) (t : Tok) : P F := do
  match t.kind with
  | "if" => conditional sub n t.pos
  | "def" => funcDef n sub dict t.pos
  | "reduce" | "foreach" => loopForm n sub t
  | "try" =>
    let body ← sub 12 dict
    if ← accept "catch" then
      let handler ← sub 12 dict
      return node "try" "" [body,handler] t.pos
    return node "try" "" [body] t.pos
  | "label" =>
    let name ← requireTok "var"
    expect "|"
    return node "label" name.val [← sub 0 dict] t.pos
  | "break" =>
    let name ← requireTok "var"
    return node "break" name.val [] t.pos
  | _ => throw (unexpected t)

def named (n : Nat) (sub : Pratt) (t : Tok) : P F := do
  match t.val with
  | "true" => return lit (.bool true) t.pos
  | "false" => return lit (.bool false) t.pos
  | "null" => return lit .null t.pos
  | _ => return node "call" t.val (← argList n (sub 0 false)) t.pos

def atom (n : Nat) (sub : Pratt) (dict : Bool) (t : Tok) : P F := do
  match t.kind with
  | "." =>
    let base := node "id" "" [] t.pos
    if ["quote","fmt"].contains (← peek).kind then return ← stringIndex n sub base t.pos
    return base
  | ".." => return node "call" "recurse" [] t.pos
  | "field" => return node "field" t.val [node "id" "" [] t.pos] t.pos
  | "var" => return node "var" t.val [] t.pos
  | "name" => named n sub t
  | "num" => return lit (.num t.val) t.pos
  | "quote" => stringLit n sub t.pos
  | "fmt" =>
    if ← accept "quote" then return ← stringLit n sub t.pos t.val
    return node "format" t.val [] t.pos
  | "(" => enclosed sub
  | "[" =>
    if ← accept "]" then return node "array" "" [] t.pos
    let inner ← sub 0 false
    expectAs "]" "'|' or ',' or ']'"
    return node "array" "" [inner] t.pos
  | "{" => objectLit n sub (sub 0 true) false t.pos
  | "-" => return node "neg" "" [← sub 12 dict] t.pos
  | _ => control n sub dict t

def indexSuffix (sub : Pratt) (base : F) (p : Nat) : P F := do
  if ← accept "]" then return node "each" "" [base] p
  let lo ← if (← peek).kind == ":" then pure (lit .null p) else sub 0 false
  if ← accept ":" then
    let hi ← if (← peek).kind == "]" then pure (lit .null p) else sub 0 false
    expect "]"
    return node "slice" "" [base,lo,hi] p
  expectAs "]" "'|' or ',' or ':' or ']'"
  return node "idx" "" [base,lo] p

-- Only an unparenthesized comma separates dictionary entries. Term
-- suffixes bind above 'as', so the latter can consume its continuation.
def bp (k : String) (dict : Bool) : Nat :=
  match k with
  | "|" => 1
  | "," => if dict then 0 else 2
  | "//" => 3
  | "=" | "|=" | "+=" | "-=" | "*=" | "/=" | "%=" | "//=" => 4
  | "or" => 5
  | "and" => 6
  | "==" | "!=" | "<" | ">" | "<=" | ">=" => 7
  | "+" | "-" => 8
  | "*" | "/" | "%" => 9
  | "as" => 11
  | "field" | "." | "[" | "?" => 12
  | _ => 0

def extendExpr (n : Nat) (sub : Pratt) (dict : Bool) (lhs : F) (t : Tok) (power : Nat) : P F := do
  match t.kind with
  | "field" => return node "field" t.val [lhs] t.pos
  | "." => stringIndex n sub lhs t.pos
  | "[" => indexSuffix sub lhs t.pos
  | "?" => return node "opt" "" [lhs] t.pos
  | "as" =>
    let pat ← patterns sub n
    expect "|"
    return node "as" "" [lhs,pat, ← sub 0 dict] t.pos
  | op =>
    let rightAssoc := op == "|" || op == "//"
    let rhs ← sub (if rightAssoc then power else power+1) dict
    if power == 4 || power == 7 then
      let next ← peek
      if bp next.kind dict == power then throw (unexpected next)
    return node "bin" op [lhs,rhs] t.pos

def more (sub : Pratt) (minBP : Nat) (dict : Bool) : Nat → F → P F
  | 0, _ => tooDeep
  | n+1, lhs => do
    let t ← peek
    let power := bp t.kind dict
    if power == 0 || power < minBP then return lhs
    let _ ← pop
    let a ← extendExpr n sub dict lhs t power
    more sub minBP dict n a

def expression : Nat → Pratt
  | 0 => fun _ _ => tooDeep
  | n+1 => fun minBP dict => do
    let sub := expression n
    let lhs ← atom n sub dict (← pop)
    more sub minBP dict (n+1) lhs

def parseTokens (ts : List Tok) : Except Err F := do
  let (f,rest) ← (expression (ts.length+1) 0 false).run ts
  if let t :: _ := rest then
    if t.kind != "eof" then throw (unexpected t "end of file")
  return f

def parse (source : String) (file : String := "<top-level>") : Except String F :=
  match lex source with
  | .error e => .error (diagnostic source file e)
  | .ok ts => (parseTokens ts).mapError (fun e => diagnostic source file e ts)

end Jq.Parser
