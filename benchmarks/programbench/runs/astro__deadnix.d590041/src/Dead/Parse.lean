import Dead.Types
import Dead.ParseBase
import Dead.ParseForms
namespace Dead.Parse

open Dead.Types Dead.ParseBase Dead.ParseForms

def literalKey (k : String) : Bool := k == "#int" || k == "#float" || k == "#uri"

/-- Application accepts simple/selection arguments, not another arbitrary
    expression. The same restriction separates elements of a Nix list. -/
def startsSimple : P Bool := do
  let k ← peek
  return k == "#id" || literalKey k || k == "#str" || k == "#path" || k == "(" ||
    k == "rec" || k == "{" || k == "["

def atom (expr elem : P Node) : P Node := do
  let k ← peek
  if ← isLambda then return ← lambda expr
  if k == "#id" then return leaf .var (← pop)
  if literalKey k then return leaf .group (← pop)
  if k == "#str" then return ← quoted expr
  if k == "#path" then return ← pathLiteral expr
  if k == "(" then
    let t ← pop
    let e ← expr
    if (← peek) == "#eof" then eofError else let _ ← pop
    return ← finish .group t [e]
  if k == "[" then
    let t ← pop
    let xs ← collect (do let a ← peek; return a != "]" && a != "#eof") elem
    closeDelim "]"
    return ← finish .group t xs
  if k == "{" || k == "rec" then
    let t ← pop
    if k != "{" then need "{"
    let es ← entries expr "}"
    -- The legacy `let { ... }` form is a recursive set with no written
    -- `in` or body expression. Do not invent a body token/range.
    return ← finish (if k == "{" then .attrs else .recAttrs) t es
  badAtom atomKeys

def selectExpr (expr : P Node) : Nat → P Node
  | 0 => badAtom atomKeys
  | n+1 => do
    let base ← atom expr (selectExpr expr n)
    if !(← ifToken ".") then
      if (← peek) == "or" then
        let o := leaf .var (← pop)
        return ← finish .group base.tok [base,o]
      return base
    let path ← attrPath expr
    let cs := base :: path
    if ← ifToken "or" then
      let d ← selectExpr expr n
      return ← finish .group base.tok (cs ++ [d])
    finish .group base.tok cs

def applyMore (sel : P Node) : Nat → Node → P Node
  | 0, f => pure f
  | n+1, f => do
    if !(← startsSimple) then return f
    let arg ← sel
    let app ← finish .group f.tok [f, arg]
    applyMore sel n app

def application (expr : P Node) : P Node := do
  let b ← remaining
  let sel := selectExpr expr (b+1)
  let f ← sel
  applyMore sel b f

/-- Larger powers bind tighter. Selection and application have already been
    recognized when the infix loop starts. Zero means "not an operator". -/
def power : String → Nat
  | "<|" | "|>" => 1
  | "->" => 2
  | "||" => 3
  | "&&" => 4
  | "==" | "!=" => 5
  | "<" | "<=" | ">" | ">=" => 6
  | "//" => 7
  | "+" | "-" => 9
  | "*" | "/" => 10
  | "++" => 11
  | "?" => 12
  | _ => 0

def rightAssoc (op : String) : Bool := op == "->" || op == "//" || op == "++" || op == "<|"

def nonAssoc (p : Nat) : Bool := p == 5 || p == 6

def infixes (expr : P Node) (rhs : Nat → P Node) (lo : Nat) : Nat → Nat → Node → P Node
  | 0, _, left => pure left
  | n+1, hi, left => do
    let op ← peek
    let p := power op
    if p < lo || hi < p then return left
    let _ ← pop
    let cs ← if op == "?" then attrPath expr else do
      let r ← rhs (if rightAssoc op then p else p+1)
      pure [r]
    let node ← finish .group left.tok (left :: cs)
    let nextHi := if rightAssoc op || nonAssoc p then p-1 else p
    infixes expr rhs lo n nextHi node

def operators (expr : P Node) : Nat → Nat → P Node
  | 0, _ => badAtom atomKeys
  | n+1, lo => do
    let k ← peek
    let first ← if k == "!" || k == "-" then do
      let t ← pop
      let e ← operators expr n (if k == "!" then 8 else 13)
      finish .group t [e]
    else application expr
    infixes expr (operators expr n) lo (← remaining) 12 first

/-- Full expressions introduce control forms and binders. The nested parser
    calls all follow a consumed keyword, binder, delimiter, or operator; the
    structural recursion budgets are derived from the input length. -/
def expression : Nat → P Node
  | 0 => badAtom atomKeys
  | n+1 => do
    let k ← peek
    if ← isLambda then return ← lambda (expression n)
    if k == "let" && (← peek 1) == "{" then
      let t ← pop
      let _ ← pop
      let bs ← entries (expression n) "}"
      return ← finish .recAttrs t bs
    if k == "let" then
      let t ← pop
      let bs ← entries (expression n) "in"
      let body ← expression n
      return ← finish .letIn t (bs ++ [body])
    if k == "with" || k == "assert" then
      let t ← pop
      let cond ← expression n
      need ";"
      let body ← expression n
      return ← finish .group t [cond, body]
    if k == "if" then
      let t ← pop
      let cond ← expression n
      need "then"
      let yes ← expression n
      need "else"
      let no ← expression n
      return ← finish .group t [cond, yes, no]
    operators (expression n) ((← remaining)+1) 1

def parseTokens (toks : Array Tok) : Parsed :=
  let initial := cursor toks
  let (tree, s) := expression (toks.size + 1) initial
  let errors := match toks[s.pos]? with
    | none => s.revErrors.reverse
    | some t => (("unexpected token at " ++ spanText t.start initial.eofTok.stop) :: s.revErrors).reverse
  {tree, toks, errors}

end Dead.Parse

