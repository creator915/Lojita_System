import Xq.XNav
namespace Xq.XParse

open Xq.XNav

inductive Lex where
  | word (s : String) | num (s : String) | lit (s : String) | sym (s : String)
  deriving BEq, Repr

def syntaxError := "expression must evaluate to a node-set"
def bad {α : Type} : Except String α := .error syntaxError

def nameHead (c : Char) := c.isAlpha || c == '_' || c.toNat ≥ 128
def nameBody (c : Char) := nameHead c || c.isDigit || c == '-' || c == '.'

-- The scan budget is one per consumed character, not a query-size limit.
def scan : Nat → List Char → List Lex → Except String (List Lex)
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => bad
  | f+1, c :: cs, acc => Id.run do
    if c.isWhitespace then return scan f cs acc
    if c == '\'' || c == '"' then
      let (v, rest) := cs.span (· != c)
      let _ :: more := rest | return bad
      return scan f more (.lit (.ofList v) :: acc)
    if c.isDigit then
      let (whole, tail) := cs.span Char.isDigit
      let (ds, rest) := match tail with
        | '.' :: xs => let (ds, r) := xs.span Char.isDigit; (c :: whole ++ '.' :: ds, r)
        | xs => (c :: whole, xs)
      return scan f rest (.num (.ofList ds) :: acc)
    if c == '.' && cs.head?.any Char.isDigit then
      let (frac, more) := cs.span Char.isDigit
      return scan f more (.num (.ofList (c :: frac)) :: acc)
    if nameHead c then
      let (ds, more) := cs.span nameBody
      return scan f more (.word (.ofList (c :: ds)) :: acc)
    if let d :: tail := cs then
      let two := String.ofList [c,d]
      if ["//", "..", "::", "!=", "<=", ">="].contains two then
        return scan f tail (.sym two :: acc)
    if "/.*@:[](),|=<>+-$".contains c then return scan f cs (.sym (.singleton c) :: acc)
    return bad

inductive Expr where
  | root | ctx | num (s : String) | str (s : String)
  | step (base : Expr) (axis : Axis) (test : Test) (preds : List Expr)
  | filter (base pred : Expr)
  | call (name : String) (args : List Expr)
  | neg (x : Expr)
  | bin (op : String) (x y : Expr)

abbrev Parsed (α : Type) := α × List Lex

def binPower : String → Nat
  | "or" => 1 | "and" => 2 | "=" | "!=" => 3 | "<" | ">" | "<=" | ">=" => 4
  | "+" | "-" => 5 | "*" | "div" | "mod" => 6 | "|" => 8 | _ => 0

def asOp : List Lex → Option (String × Nat × List Lex)
  | .sym s :: ts | .word s :: ts =>
    let p := binPower s
    if p > 0 then some (s, p, ts) else none
  | _ => none

def nodeType (s : String) : Bool :=
  ["node", "text", "comment", "processing-instruction"].contains s

def readTest : List Lex → Except String (Parsed Test)
  | .word "processing-instruction" :: .sym "(" :: .lit s :: .sym ")" :: ts => .ok (.pi (some s), ts)
  | .word n :: .sym "(" :: .sym ")" :: ts =>
    match n with
    | "node" => .ok (.node, ts)
    | "text" => .ok (.text, ts)
    | "comment" => .ok (.comment, ts)
    | "processing-instruction" => .ok (.pi none, ts)
    | _ => bad
  | .word p :: .sym ":" :: .word n :: ts => .ok (.name (p ++ ":" ++ n), ts)
  | .word p :: .sym ":" :: .sym "*" :: ts => .ok (.name (p ++ ":*"), ts)
  | .word n :: ts => .ok (.name n, ts)
  | .sym "*" :: ts => .ok (.name "*", ts)
  | _ => bad

def startsStep : List Lex → Bool
  | .word _ :: _ => true
  | .sym s :: _ => ["@", "*", ".", ".."].contains s
  | _ => false

def axisTest (ts : List Lex) : Except String (Parsed (Axis × Test)) := do
  match ts with
  | .sym "." :: r => return ((.self, .node), r)
  | .sym ".." :: r => return ((.parent, .node), r)
  | .sym "@" :: r =>
    let (t, r') ← readTest r
    return ((.attr, t), r')
  | .word a :: .sym "::" :: r =>
    let some axis := axisName a | throw ("unknown axe type: " ++ a)
    let (t, r') ← readTest r
    return ((axis, t), r')
  | r =>
    let (t, r') ← readTest r
    return ((.child, t), r')

def slashBase (op : String) (base : Expr) : Expr :=
  if op == "//" then .step base .descSelf .node [] else base

-- Separate the predicates attached to each axis from filters on a parenthesized
-- expression: //x[1] evaluates [1] per context; (//x)[1] evaluates it once.
mutual
def expr : Nat → Nat → List Lex → Except String (Parsed Expr)
  | 0, _, _ => bad
  | f+1, minBP, ts => do
    let (x, rest) ← primary f ts
    more f minBP x rest

def primary : Nat → List Lex → Except String (Parsed Expr)
  | 0, _ => bad
  | f+1, ts => do
    match ts with
    | .sym "(" :: rest =>
      let (x, .sym ")" :: tail) ← expr f 1 rest | bad
      return (x, tail)
    | .sym "-" :: rest =>
      let (x, tail) ← expr f 7 rest
      return (.neg x, tail)
    | .num n :: rest => return (.num n, rest)
    | .lit s :: rest => return (.str s, rest)
    | .sym "/" :: rest => if startsStep rest then step f .root rest else return (.root, rest)
    | .sym "//" :: rest => step f (slashBase "//" .root) rest
    | .word fn :: .sym "(" :: rest =>
      if nodeType fn then step f .ctx ts else
        let (args, rest') ← arguments f [] rest
        return (.call fn args, rest')
    | _ => step f .ctx ts

def step : Nat → Expr → List Lex → Except String (Parsed Expr)
  | 0, _, _ => bad
  | f+1, base, ts => do
    let ((a, t), rest) ← axisTest ts
    let (ps, rest') ← predicates f [] rest
    return (.step base a t ps, rest')

def predicates : Nat → List Expr → List Lex → Except String (Parsed (List Expr))
  | 0, _, _ => bad
  | f+1, acc, .sym "[" :: rest => do
    let (p, .sym "]" :: tail) ← expr f 1 rest | bad
    predicates f (p :: acc) tail
  | _+1, acc, rest => .ok (acc.reverse, rest)

def arguments : Nat → List Expr → List Lex → Except String (Parsed (List Expr))
  | 0, _, _ => bad
  | _+1, [], .sym ")" :: rest => .ok ([], rest)
  | f+1, acc, ts => do
    let (x, rest) ← expr f 1 ts
    match rest with
    | .sym ")" :: tail => return ((x :: acc).reverse, tail)
    | .sym "," :: tail => arguments f (x :: acc) tail
    | _ => bad

def more : Nat → Nat → Expr → List Lex → Except String (Parsed Expr)
  | 0, _, _, _ => bad
  | f+1, minBP, x, ts => do
    match ts with
    | .sym "[" :: rest =>
      let (p, .sym "]" :: tail) ← expr f 1 rest | bad
      more f minBP (.filter x p) tail
    | .sym "/" :: rest =>
      let (y, tail) ← step f x rest
      more f minBP y tail
    | .sym "//" :: rest =>
      let (y, tail) ← step f (slashBase "//" x) rest
      more f minBP y tail
    | _ =>
      let some (op, p, rest) := asOp ts | return (x, ts)
      if p < minBP then return (x, ts)
      let (y, tail) ← expr f (p+1) rest
      more f minBP (.bin op x y) tail
end

def starPrefix : List Lex → Bool
  | .sym "*" :: .sym ":" :: _ => true
  | _ :: ts => starPrefix ts
  | [] => false

-- A variable name has to start with an NCName, even if that variable will
-- later fail to resolve. Quoted strings are already indivisible lexemes.
def badVarName : List Lex → Bool
  | .sym "$" :: .word _ :: ts => badVarName ts
  | .sym "$" :: _ => true
  | _ :: ts => badVarName ts
  | [] => false

def bareVariable : List Lex → Bool
  | [.sym "$", .word _] | [.sym "$", .word _, .sym ":", .word _] => true
  | _ => false

def parse (s : String) : Except String Expr := do
  let cs := s.toList
  let ts ← scan cs.length cs []
  if starPrefix ts then throw (s ++ " has an invalid token.")
  if badVarName ts then throw (s ++ " has an invalid token")
  let unbound := "undeclared variable in XPath expression: " ++ s
  if bareVariable ts then throw unbound
  let (x, []) ← expr (5 * ts.length + 8) 1 ts | bad
  if let .step _ .ns _ [] := x then throw unbound
  return x

end Xq.XParse
