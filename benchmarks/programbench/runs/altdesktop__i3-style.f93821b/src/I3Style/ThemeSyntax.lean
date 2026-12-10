import Std.Data.TreeMap.Basic
namespace I3Style.ThemeSyntax

inductive Value where
  | scalar (s : String)
  | literal (s : String)
  | seq (xs : List Value)
  | obj (ps : List (String × Value))
  deriving Inhabited

def Value.text? : Value → Option String
  | .scalar s | .literal s => some s
  | _ => none

abbrev Env := List (String × Value)
abbrev Result (α : Type) := Except String α

def findKey {α : Type} (ps : List (String × α)) (k : String) : Option α :=
  (ps.find? fun p => p.1 == k).map Prod.snd

inductive Tok where
  | word (s : String)
  | lit (s : String)
  | sym (c : Char)
  deriving BEq, Inhabited

def Tok.str : Tok → String
  | .word s | .lit s => s
  | .sym c => String.singleton c

def space : Tok → Bool
  | .sym c => c.isWhitespace
  | _ => false

def trim (ts : List Tok) : List Tok :=
  ((ts.dropWhile space).reverse.dropWhile space).reverse

def joined (ts : List Tok) : String := String.join (ts.map Tok.str)

private def hex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')

-- Accept an unquoted i3 hex color as well as standard quoted YAML colors.
-- A hash in token position that does not introduce a color starts a comment.
private def colorTail (cs : List Char) : Bool :=
  let n := (cs.takeWhile hex).length
  [3, 4, 6, 8].contains n &&
    match cs.drop n with
    | [] => true
    | c :: _ => c.isWhitespace || [',',']','}'].contains c

private def flush (buf : List Char) (acc : List Tok) : List Tok :=
  if buf.isEmpty then acc else .word (String.ofList buf.reverse) :: acc

inductive Mode where | plain | single | doubleQ

private def unescape : Char → Option Char
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | '0' => some (Char.ofNat 0)
  | 'a' => some (Char.ofNat 7)
  | 'v' => some (Char.ofNat 11)
  | 'e' => some (Char.ofNat 27)
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | ' ' => some ' '
  | _ => none

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else 10 + c.toLower.toNat - 'a'.toNat

private def codepoint (ds : List Char) : Result Char := do
  unless ds.all hex do throw "invalid unicode escape"
  let n := ds.foldl (fun a c => 16 * a + hexVal c) 0
  if n > 0x10ffff || (n >= 0xd800 && n <= 0xdfff) then throw "invalid unicode scalar"
  return Char.ofNat n

private def quoteStart (acc : List Tok) : Bool :=
  match acc.dropWhile space with
  | [] => true
  | .sym c :: _ => [':','[','{',','].contains c
  | .word k :: _ => k == "-" || k.startsWith "&"
  | _ => false

private def scan : List Char → Mode → List Char → List Tok → Result (List Tok)
  | [], .plain, buf, acc => .ok (flush buf acc).reverse
  | [], _, _, _ => .error "unterminated quoted string"
  | '\'' :: '\'' :: cs, .single, buf, acc => scan cs .single ('\'' :: buf) acc
  | '\'' :: cs, .single, buf, acc | '"' :: cs, .doubleQ, buf, acc =>
    scan cs .plain [] (.lit (String.ofList buf.reverse) :: acc)
  | '\\' :: 'x' :: a :: b :: cs, .doubleQ, buf, acc => do
    unless hex a && hex b do throw "invalid hex escape"
    scan cs .doubleQ (Char.ofNat (16 * hexVal a + hexVal b) :: buf) acc
  | '\\' :: 'u' :: a :: b :: d :: e :: cs, .doubleQ, buf, acc => do
    scan cs .doubleQ ((← codepoint [a,b,d,e]) :: buf) acc
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: g :: h :: i :: cs, .doubleQ, buf, acc => do
    scan cs .doubleQ ((← codepoint [a,b,c,d,e,g,h,i]) :: buf) acc
  | '\\' :: c :: cs, .doubleQ, buf, acc => do
    let some d := unescape c | throw "unknown quoted-string escape"
    scan cs .doubleQ (d :: buf) acc
  | c :: cs, .plain, buf, acc =>
    if c == '"' && buf.isEmpty && quoteStart acc then scan cs .doubleQ [] acc
    else if c == '\'' && buf.isEmpty && quoteStart acc then scan cs .single [] acc
    else if c == '#' && buf.isEmpty && !colorTail cs then .ok acc.reverse
    else if c.isWhitespace || ['[',']','{','}',',',':'].contains c then
      scan cs .plain [] (.sym c :: flush buf acc)
    else scan cs .plain (c :: buf) acc
  | c :: cs, m, buf, acc => scan cs m (c :: buf) acc

def tokens (s : String) : Result (List Tok) := scan s.toList .plain [] []

def depthStep (n : Nat) : Tok → Nat
  | .sym '[' | .sym '{' => n + 1
  | .sym ']' | .sym '}' => n - 1
  | _ => n

private def commas (ts : List Tok) : Result (List (List Tok)) := do
  let (stack, last, fields) ← ts.foldlM (init := (([] : List Char), [], [])) fun (stk, part, acc) t => do
    match t with
    | .sym ',' => if stk.isEmpty then pure ([], [], (trim part.reverse) :: acc)
                  else pure (stk, t :: part, acc)
    | .sym '[' => pure (']' :: stk, t :: part, acc)
    | .sym '{' => pure ('}' :: stk, t :: part, acc)
    | .sym ']' | .sym '}' =>
      let endChar :: more := stk | throw "unexpected closing delimiter"
      unless t == .sym endChar do throw "mismatched closing delimiter"
      pure (more, t :: part, acc)
    | _ => pure (stk, t :: part, acc)
  unless stack.isEmpty do throw "unclosed nested flow collection"
  let endPart := trim last.reverse
  let all := (if endPart.isEmpty then fields else endPart :: fields).reverse
  if all.any List.isEmpty then throw "empty flow collection item"
  return all

def pair? (ts : List Tok) : Option (String × List Tok) := do
  let (ks, vs) := ts.span (· != .sym ':')
  let _ :: vs := vs | none
  let key := joined (trim ks)
  if key.isEmpty then none else some (key, trim vs)

def anchor (ts : List Tok) : Option String × List Tok :=
  match ts with
  | .word w :: more =>
    if w.startsWith "&" && w != "&" then (some (w.drop 1).toString, trim more)
    else (none, ts)
  | _ => (none, ts)

def bindAnchor (mark : Option String) (v : Value) (env : Env) : Env :=
  match mark with
  | some k => (k, v) :: env
  | none => env

private def mergedPairs : Value → Result Env
  | .obj ps => .ok ps
  | .seq vs => do
    let parts ← vs.mapM fun
      | .obj ps => pure ps
      | _ => throw "expected mappings after <<"
    return parts.flatten
  | _ => .error "expected mapping after <<"

-- Explicit keys override merged defaults, independent of textual order.
def objectValue (ps : Env) : Result Value := do
  if !(ps.any fun p => p.1 == "<<") then return .obj ps
  let explicit := ps.filter fun p => p.1 != "<<"
  let mut keys := explicit.map Prod.fst
  let mut rev := []
  for (k, v) in ps do
    if k == "<<" then
      for (a, x) in ← mergedPairs v do
        unless keys.contains a do
          keys := a :: keys
          rev := (a, x) :: rev
    else rev := (k, v) :: rev
  return .obj rev.reverse

private def body (ts : List Tok) (endChar : Char) : Result (List Tok) := do
  let t :: rest := ts.reverse | throw "unclosed flow collection"
  unless t == .sym endChar do throw "mismatched flow collection delimiter"
  return rest.reverse

-- Fuel is linear in the token count; only nested flow collections decrease it.
private def inlineAux : Nat → List Tok → Env → Result (Value × Env)
  | 0, _, _ => .error "invalid flow nesting"
  | f + 1, ts, env => do
    let (mark, val) := anchor (trim ts)
    let (v, next) ← match val with
      | .sym '[' :: xs => do
        let fields ← commas (← body xs ']')
        let (rev, e) ← fields.foldlM (init := ([], env)) fun (acc, e) field => do
          let (v, e') ← inlineAux f field e
          pure (v :: acc, e')
        pure (.seq rev.reverse, e)
      | .sym '{' :: xs => do
        let fields ← commas (← body xs '}')
        let (rev, e) ← fields.foldlM (init := ([], env)) fun (acc, e) field => do
          let some (key, value) := pair? field | throw "expected key: value in flow mapping"
          let (v, e') ← inlineAux f value e
          pure ((key, v) :: acc, e')
        pure (← objectValue rev.reverse, e)
      | [.lit s] => pure (.literal s, env)
      | [.word w] => do
        if w.startsWith "*" then
          let some v := findKey env (w.drop 1).toString | throw ("unknown YAML alias " ++ w)
          pure (v, env)
        else pure (.scalar w, env)
      | _ => do
        let parts ← val.mapM fun t => do
          if let .word w := t then
            if w.startsWith "*" then
              let some v := findKey env (w.drop 1).toString | throw ("unknown YAML alias " ++ w)
              let some x := v.text? | throw ("expected a scalar for " ++ w)
              return x
          return t.str
        pure (.scalar (String.join parts), env)
    return (v, bindAnchor mark v next)

def inlineValue (ts : List Tok) (env : Env) : Result (Value × Env) :=
  inlineAux (ts.length + 1) ts env

end I3Style.ThemeSyntax
