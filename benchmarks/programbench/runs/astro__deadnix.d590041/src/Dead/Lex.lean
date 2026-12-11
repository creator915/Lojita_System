import Dead.Types
namespace Dead.Lex

open Dead.Types (Tok)

-- All cursors below are byte indices at Unicode scalar boundaries. An ASCII
-- delimiter advances by its byte length; an arbitrary scalar by utf8Size.
private def peek (s : String) (i : Nat) : Char :=
  if i < s.utf8ByteSize then (String.Pos.Raw.mk i).get s else '\x00'

private def spelling (s : String) (i j : Nat) : String :=
  (String.Pos.Raw.mk i).extract s ⟨j⟩

private def pairAt (s : String) (i : Nat) (a b : Char) : Bool :=
  peek s i == a && peek s (i + 1) == b

private def spanWhile (s : String) (i : Nat) (p : Char → Bool) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, j => j
    | left + 1, j =>
      if j ≥ s.utf8ByteSize then j else
      let c := peek s j
      if p c then loop left (j + c.utf8Size) else j
  loop (s.utf8ByteSize - i) i

private def idStart (c : Char) : Bool := c.isAlpha || c == '_'

private def idChar (c : Char) : Bool :=
  idStart c || c.isDigit || c == '-' || c == '\''

private def pathChar (c : Char) : Bool :=
  idStart c || c.isDigit || c == '.' || c == '+' || c == '-'

private def uriChar (c : Char) : Bool :=
  pathChar c || (match c with
  | '%' | '/' | '?' | ':' | '@' | '&' | '=' | '$' | ',' | '!' | '~' | '*' | '\'' => true
  | _ => false)

private def keyword : String → Bool
  | "let" | "in" | "if" | "then" | "else" | "with" | "assert" | "rec" | "inherit" | "or" => true
  | _ => false

private def twoOp : Char → Char → Bool
  | '=', '=' | '!', '=' | '<', '=' | '>', '=' | '&', '&' | '|', '|' => true
  | '-', '>' | '/', '/' | '+', '+' | '|', '>' | '<', '|' => true
  | _, _ => false

private def oneSym : Char → Bool
  | '(' | ')' | '[' | ']' | ',' | ';' | ':' | '@' | '?' | '.' | '=' => true
  | '<' | '>' | '+' | '-' | '*' | '/' | '!' => true
  | _ => false

private def interpolation (s : String) (i : Nat) : Bool := pairAt s i '$' '{'

-- Cache maximal runs of path-component characters: a.b.c is three names,
-- but a.b.c/d is one path. Don't rescan the suffix at every dot. URI scheme
-- characters form the same alphabet except for underscore.
private structure HeadRun where
  stop : Nat := 0
  schemeFrom : Nat := 0

private def headRun (s : String) (i : Nat) (prev : HeadRun) : HeadRun :=
  if i < prev.stop then prev else
  let rec loop : Nat → Nat → Nat → HeadRun
    | 0, j, k => ⟨j, k⟩
    | left + 1, j, k =>
      let c := peek s j
      if pathChar c then loop left (j+1) (if c == '_' then j+1 else k)
      else ⟨j, k⟩
  loop (s.utf8ByteSize - i) i i

private def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

-- At the beginning of a path, whitespace or end of input after a slash
-- means division, and /* and // retain their separate tokenization.
private def startsSlash (s : String) (i : Nat) : Bool :=
  let d := peek s (i+1)
  peek s i == '/' && i+1 < s.utf8ByteSize && !whitespace d && d != '/' && d != '*'

private def pathEnd (s : String) (i : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, j => j
    | left + 1, j =>
      let c := peek s j
      if pathChar c || c == '/' then loop left (j+1) else j
  loop (s.utf8ByteSize - i) i

-- Search-path brackets are part of the token, unlike '<' and '>' operators.
private def searchEnd (s : String) (i : Nat) : Option Nat :=
  let j := spanWhile s (i+1) (fun c => pathChar c || c == '/')
  if peek s j == '>' then some (j+1) else none

private def numberEnd (s : String) (i : Nat) : Nat :=
  let dot := spanWhile s i Char.isDigit
  if peek s dot != '.' then dot else
  let j := spanWhile s (dot+1) Char.isDigit
  let e := peek s j
  if e != 'e' && e != 'E' then j else
  let sign := peek s (j+1)
  let k := if sign == '+' || sign == '-' then j+2 else j+1
  spanWhile s k Char.isDigit

private def blockEnd (s : String) (i : Nat) : Option Nat :=
  let rec loop : Nat → Nat → Option Nat
    | 0, _ => none
    | left + 1, j =>
      if j ≥ s.utf8ByteSize then none
      else if pairAt s j '*' '/' then some (j+2)
      else loop left (j + (peek s j).utf8Size)
  loop (s.utf8ByteSize - i) i

private inductive Quote where
  | double | indent

private def Quote.width : Quote → Nat | .double => 1 | .indent => 2

private def widthAt (s : String) (i : Nat) : Nat :=
  if i < s.utf8ByteSize then (peek s i).utf8Size else 0

-- Size of a raw string-content atom, or zero for the first byte of a
-- delimiter. Handle escapes before scanning past them, without unescaping.
private def atomWidth (s : String) (q : Quote) (i : Nat) : Nat :=
  let c := peek s i
  if c == '$' then
    let d := peek s (i+1)
    if d == '{' then 0 else if d == '$' then 2 else 1
  else match q with
  | .double =>
    if c == '"' then 0
    else if c == '\\' then 1 + widthAt s (i+1)
    else c.utf8Size
  | .indent =>
    if pairAt s i '\'' '\'' then
      let d := peek s (i+2)
      if d == '\'' || d == '$' then 3
      else if d == '\\' then 3 + widthAt s (i+3)
      else 0
    else c.utf8Size

private def partEnd (s : String) (i : Nat) (q : Quote) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, j => j
    | left + 1, j =>
      if j ≥ s.utf8ByteSize then j else
      let w := atomWidth s q j
      if w == 0 then j else loop left (j+w)
  loop (s.utf8ByteSize - i) i

-- 'expr' frames balance real braces as well as interpolation braces.
-- Returning from one reveals precisely the suspended expression, string or
-- path; no search for a matching brace in raw source is needed.
private inductive Frame where
  | expr | quoted (q : Quote) | path

private structure Cursor where
  i : Nat := 0
  stack : List Frame := []
  run : HeadRun := {}
  toks : Array Tok := #[]

private def pushTok (c : Cursor) (stop : Nat) (kind val : String) : Cursor :=
  { c with i := stop, toks := c.toks.push { val, start := c.i, stop, kind } }

private def emit (s : String) (c : Cursor) (stop : Nat) (kind : String) : Cursor :=
  pushTok c stop kind (spelling s c.i stop)

private def startExpr (s : String) (c : Cursor) (w : Nat) : Cursor :=
  emit s { c with stack := .expr :: c.stack } (c.i+w) "sym"

private def startQuote (s : String) (c : Cursor) (q : Quote) : Cursor :=
  emit s { c with stack := .quoted q :: c.stack } (c.i+q.width) "strStart"

-- 'rest' is the stack outside the path. Install a path frame only if it
-- needs to be resumed after an interpolation.
private def pathChunk (s : String) (c : Cursor) (j : Nat) (rest : List Frame) : Cursor :=
  let next := interpolation s j
  let kind := if !next && peek s (j-1) == '/' then "bad" else "path"
  emit s { c with stack := if next then .path :: rest else rest } j kind

private def plainToken (s : String) (c : Cursor) : Cursor :=
  let i := c.i
  let a := peek s i
  if idStart a then
    let j := spanWhile s (i+1) idChar
    let raw := spelling s i j
    pushTok c j (if keyword raw then "kw" else "ident") raw
  else if a.isDigit || (a == '.' && (peek s (i+1)).isDigit) then
    let j := numberEnd s i
    let last := peek s (j-1)
    emit s c j (if last == 'e' || last == 'E' || last == '-' || last == '+' then "bad" else "num")
  else if a == '{' then startExpr s c 1
  else if a == '}' then
    let rest := match c.stack with | .expr :: xs => xs | xs => xs
    emit s { c with stack := rest } (i+1) "sym"
  else if interpolation s i then startExpr s c 2
  else if pairAt s i '.' '.' && peek s (i+2) == '.' then emit s c (i+3) "sym"
  else if twoOp a (peek s (i+a.utf8Size)) then emit s c (i+2) "sym"
  else emit s c (i+a.utf8Size) (if oneSym a then "sym" else "bad")

private def exprStep (s : String) (c : Cursor) : Cursor :=
  let i := c.i
  let a := peek s i
  if whitespace a then { c with i := spanWhile s i whitespace }
  else if a == '#' then { c with i := spanWhile s (i+1) (· != '\n') }
  else if pairAt s i '/' '*' then
    match blockEnd s (i+2) with
    | some j => { c with i := j }
    | none => emit s c s.utf8ByteSize "bad"
  else if a == '"' then startQuote s c .double
  else if pairAt s i '\'' '\'' then startQuote s c .indent
  else if a == '<' then
    match searchEnd s i with
    | some j => emit s c j "path"
    | none => plainToken s c
  else if pathChar a then
    let r := headRun s i c.run
    let c := { c with run := r }
    if startsSlash s r.stop then pathChunk s c (pathEnd s (r.stop+1)) c.stack
    else if a.isAlpha && r.schemeFrom ≤ i && peek s r.stop == ':' &&
        uriChar (peek s (r.stop+1)) then
      emit s c (spanWhile s (r.stop+1) uriChar) "uri"
    else plainToken s c
  else if startsSlash s i then pathChunk s c (pathEnd s (i+1)) c.stack
  else if a == '~' then
    if peek s (i+1) == '/' then pathChunk s c (pathEnd s (i+2)) c.stack
    else emit s c (i+1+widthAt s (i+1)) "bad"
  else plainToken s c

private def step (s : String) (c : Cursor) : Cursor :=
  match c.stack with
  | .quoted q :: rest =>
    let j := partEnd s c.i q
    if c.i < j then emit s c j (if j == s.utf8ByteSize then "bad" else "strPart")
    else if interpolation s c.i then startExpr s c 2
    else emit s { c with stack := rest } (c.i+q.width) "strEnd"
  | .path :: rest =>
    if interpolation s c.i then startExpr s c 2
    else
      let j := pathEnd s c.i
      if c.i < j then pathChunk s c j rest
      else exprStep s { c with stack := rest }
  | _ => exprStep s c

/-- Significant Nix tokens in source order. Spans are half-open byte ranges,
    including on string/path fragments; interpolation delimiters are tokens
    in their own right. No EOF token is synthesized. -/
def lex (src : String) : Array Tok :=
  -- Every step consumes at least one source byte (including the step that
  -- leaves path mode at a delimiter), hence this structural bound suffices.
  let rec loop : Nat → Cursor → Array Tok
    | 0, c => c.toks
    | left + 1, c =>
      if c.i < src.utf8ByteSize then loop left (step src c) else c.toks
  loop src.utf8ByteSize {}

end Dead.Lex
