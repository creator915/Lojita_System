import Eva.Types
namespace Eva.Parser
open Eva.Types

private inductive Tok where
  | atom (value : String)
  | buffered
  | sym (symbol : String)
  | lpar (fn : Option String)
  | rpar
  | comma

-- Independent accumulators matter on malformed input: a pending dot, for
-- example, can acquire its first digit on the far side of a parenthesis.
private structure Lexer where
  digits : List Char := []
  name : List Char := []
  toks : List Tok := []
  hasChars : Bool := false

private def isConst (s : String) : Bool := s == "pi" || s == "e"

private def decimal? (rev : List Char) : Option String :=
  if rev.count '.' > 1 || !(rev.any Char.isDigit) then none
  else some (String.ofList rev.reverse)

private def flushNumber (st : Lexer) (multiply : Bool) : Lexer :=
  match decimal? st.digits with
  | none => st
  | some n =>
    let ts := Tok.atom n :: st.toks
    {st with digits := [], toks := if multiply then .sym "*" :: ts else ts}

private def flush (st : Lexer) : Lexer :=
  let st := flushNumber st false
  let w := String.ofList st.name.reverse
  if isConst w then {st with name := [], toks := .atom w :: st.toks} else st

private def takeLetter (st : Lexer) (c : Char) : Lexer :=
  let st := flushNumber st true
  {st with name := c :: st.name, hasChars := true}

private def takeDigitOrPoint (st : Lexer) (c : Char) : Except String Lexer :=
  if st.name.isEmpty then .ok {st with digits := c :: st.digits, hasChars := true}
  else
    let w := String.ofList st.name.reverse
    let next := w.push c
    if isConst w then
      .ok {digits := c :: st.digits, name := [], toks := .sym "*" :: .atom w :: st.toks, hasChars := true}
    else if functions.any (fun f => f.startsWith next) then
      .ok {st with name := c :: st.name, hasChars := true}
    else if functions.contains w then
      .error ("Syntax Error: Function '" ++ w ++ "' expected parentheses")
    else
      .error ("Syntax Error: Unexpected character '" ++ next ++ "'")

private def openGroup (st : Lexer) : Except String Lexer :=
  if !st.name.isEmpty then
    let fn := String.ofList st.name.reverse
    if functions.contains fn then
      .ok {st with name := [], toks := .lpar (some fn) :: st.toks, hasChars := false}
    else .error ("Syntax Error: Unknown function '" ++ fn ++ "'")
  else
    let st := flushNumber st true
    let ts := match st.toks with
      | .rpar :: _ => .sym "*" :: st.toks
      | ts => ts
    .ok {st with toks := .lpar none :: ts, hasChars := false}

private def takeLastAnswer (st : Lexer) : Except String Lexer :=
  if !st.name.isEmpty then
    let w := String.ofList st.name.reverse
    if functions.contains w then .error ("Syntax Error: Function '" ++ w ++ "' expected parentheses")
    else .error ("Syntax Error: Unexpected character '" ++ w ++ "'")
  else
    let st := flushNumber st true
    .ok {st with toks := .atom "_" :: st.toks, hasChars := false}

private def delim (st : Lexer) (t : Tok) : Lexer :=
  let st := flush st
  let ts := match t with
    | .sym s => if (s == "+" || s == "-") && st.hasChars && (!st.name.isEmpty || !st.digits.isEmpty)
                then .buffered :: st.toks else st.toks
    | _ => st.toks
  {st with toks := t :: ts, hasChars := false}

private def lexChar (hasPrev : Bool) (st : Lexer) (c : Char) : Except String Lexer :=
  if c.isDigit || c == '.' then takeDigitOrPoint st c
  else if c.isAlpha then .ok (takeLetter st c)
  else match c with
    | '(' => openGroup st
    | '_' => if hasPrev then takeLastAnswer st else .error "Syntax Error: No previous answer!"
    | ')' => .ok (delim st .rpar)
    | ',' => .ok (delim st .comma)
    | '+' | '-' | '*' | '/' | '%' | '^' | '!' =>
      .ok (delim st (.sym (String.singleton c)))
    | _ => .error ("Syntax Error: Unexpected token: '" ++ String.singleton c ++ "'")

-- Trim whitespace on the boundary, but only literal spaces disappear inside.
private def edgeSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
    n == 0x205f || n == 0x3000

-- Consume ** in the scanner itself; no recursive postprocessing stack or
-- second token stream is needed for the alternate power spelling.
private def scan (hasPrev : Bool) (st : Lexer) : List Char → Except String Lexer
  | '*' :: '*' :: cs => do scan hasPrev (← lexChar hasPrev st '^') cs
  | c :: cs => do scan hasPrev (← lexChar hasPrev st c) cs
  | [] => .ok st

def compact (s : String) : List Char :=
  let front := s.toList.dropWhile edgeSpace
  (front.reverse.dropWhile edgeSpace).reverse.filter (· != ' ')

private def tokenize (hasPrev : Bool) (cs : List Char) : Except String (List Tok) := do
  if cs.isEmpty then return [.atom "0"]
  let opens := cs.count '('
  let closes := cs.count ')'
  if closes > opens then throw "Syntax Error: Mismatched parentheses!"
  let st ← scan hasPrev {} (cs ++ List.replicate (opens - closes) ')')
  return (flush st).toks.reverse


-- The operator stack retains a pending function name after its closing ')'.
-- Thus a later operand can still arrive before a call is reduced.
private inductive Slot where
  | operator (name : String)
  | mark (fn : Option String) (sawComma : Bool)

private inductive SignContext where
  | prefixOK
  | freshAtom
  | completed

private structure Yard where
  stack : List Slot := []
  out : List Instr := []
  sign : SignContext := .prefixOK
  lastComma : Bool := false

private def priority : String → Nat
  | "+" | "-" => 1
  | "*" | "/" | "%" => 2
  | "^" => 3
  | "!" => 4
  | "signMul" => 5
  | _ => 6

-- Prefix signs supply a factor. A factorial supplies its own dummy right
-- operand. Keeping these in the output queue preserves their interaction with
-- incomplete calls and adjacent operands, not just well-formed expressions.
private def emit (op : String) (out : List Instr) : List Instr :=
  .op (if op == "signMul" then "*" else op) :: out

private def popOps (take : String → Bool) (stack : List Slot) (out : List Instr) :
    List Slot × List Instr :=
  match stack with
  | .operator op :: rest =>
    if take op then popOps take rest (emit op out) else (stack, out)
  | _ => (stack, out)

private def operatorStep (y : Yard) (s : String) : Yard := Id.run do
  let ps := s == "+" || s == "-"
  if ps then
    if let .prefixOK := y.sign then
      if let (.operator "signMul" :: _, .atom a :: rest) := (y.stack,y.out) then
        let factor := if (a == "-1") != (s == "-") then "-1" else "1"
        return {y with out := .atom factor :: rest}
      let factor := if s == "-" then "-1" else "1"
      return {y with stack := .operator "signMul" :: y.stack, out := .atom factor :: y.out}
  let p := priority s
  let (stack, out) := popOps
    (fun op => priority op > p || (priority op == p && s != "^")) y.stack y.out
  let sign := if s == "!" then SignContext.completed
              else if ps then (match y.sign with | .completed => .completed | _ => .prefixOK)
              else .prefixOK
  return {stack := .operator s :: stack, out := if s == "!" then .atom "1" :: out else out, sign := sign}

private def boundaryStep (y : Yard) (closing : Bool) : Except String Yard :=
  let (stack, out) := popOps (fun _ => true) y.stack y.out
  let mismatch := "Syntax Error: Mismatched parentheses!"
  match stack with
  | .mark fn sawComma :: rest =>
    if closing && sawComma && fn.isNone && !rest.isEmpty then .error mismatch
    else if closing then
      let stack := match fn with | some name => .operator name :: rest | none => rest
      .ok {stack := stack, out := out, sign := .completed}
    else if y.lastComma then .error "Syntax Error: Empty argument"
    else
      let sg := match y.sign with | .prefixOK => SignContext.prefixOK | _ => .completed
      .ok {stack := .mark fn true :: rest, out := out, sign := sg, lastComma := true}
  | _ => .error mismatch

private def yardStep (y : Yard) : Tok → Except String Yard
  | .atom s => .ok {y with out := .atom s :: y.out, lastComma := false,
                           sign := if s == "_" then .completed else .freshAtom}
  | .buffered => .ok {y with sign := .completed}
  | .sym s => .ok (operatorStep {y with lastComma := false} s)
  | .lpar fn => .ok {y with stack := .mark fn false :: y.stack, sign := .prefixOK, lastComma := false}
  | .comma => boundaryStep y false
  | .rpar => boundaryStep y true

private def finishYard (y : Yard) : List Instr :=
  let rev := y.stack.foldl (fun out t => match t with
    | .operator op => emit op out
    | .mark (some fn) _ => .op fn :: out
    | .mark none _ => out) y.out
  rev.reverse

def parseCompact (cs : List Char) (hasPrev : Bool := true) : Except String (List Instr) := do
  let ts ← tokenize hasPrev cs
  return finishYard (← ts.foldlM yardStep {})

def parse (s : String) : Except String (List Instr) := parseCompact (compact s)

end Eva.Parser
