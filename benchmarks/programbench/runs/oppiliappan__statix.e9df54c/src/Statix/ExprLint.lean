import Statix.Types
namespace Statix.ExprLint

open Statix.Types

private def isBoolId (n : Node) : Bool :=
  n.tag == "id" && (n.val == "true" || n.val == "false")

/-- Render the single comparison step. The side chosen as the literal
    determines the wording even when *both* sides are boolean literals. -/
private def comparison (s : String) (sp : Span) (op : String) (a b : Node) : Option Report := do
  guard (a.present && b.present)
  let (lit, arg) ← if isBoolId a then some (a, b)
                   else if isBoolId b then some (b, a)
                   else none
  let argStr := arg.txt s
  let neg := (op == "==") == (lit.val == "false")
  let fix := if !neg then argStr
             else if ["id", "paren", "apply", "has"].contains arg.tag then "!" ++ argStr
             else "!(" ++ argStr ++ ")"
  return warn 1 "Unnecessary comparison with boolean"
    ("Comparing `" ++ argStr ++ "` with boolean literal `" ++ lit.val ++ "`") sp (some fix)

private def eta (s : String) (sp : Span) (param body : Node) : Option Report := do
  guard (param.tag == "id" && body.tag == "apply")
  let [f, x] := body.kids | none
  guard (f.tag == "id" && x.tag == "id" && x.val == param.val && f.val != x.val)
  let fn := f.txt s
  return warn 7 "This function expression is eta reducible"
    ("Found eta-reduction: `" ++ fn ++ "`") sp (some fn)

private def redundantParen (s : String) (p : Node) (msg : String) : Option Report := do
  guard (p.tag == "paren")
  let [child] := p.kids | none
  guard child.present
  return warn 8 "These parentheses can be omitted" msg p.sp (some (child.txt s))

/-- A binding and a let report on their RHS and body respectively, before
    the preorder walk enters the children. Do not report twice at a paren. -/
private def primitiveParen (s : String) (n child : Node) (anc : List Node) : Option Report := do
  if let some parent := anc.head? then
    guard (parent.tag != "binding" && parent.tag != "let")
  guard (["paren", "id", "str", "set", "list"].contains child.tag ||
    (child.tag == "select" && child.kids.length == 2))
  redundantParen s n "Useless parentheses around primitive expression"

private def deprecated (s : String) (sp : Span) (callee : Node) : Option Report := do
  -- In long left-associated applications, most callee subtrees cannot
  -- possibly spell either name. Avoid slicing the file for those.
  guard ((callee.tag == "id" && callee.val == "toPath") ||
    (callee.tag == "select" && callee.sp.hi - callee.sp.lo == "builtins.toPath".length))
  let f := callee.txt s
  guard (f == "toPath" || f == "builtins.toPath")
  return warn 17 "Found usage of deprecated builtin toPath"
    ("`" ++ f ++ "` is deprecated, see `:doc builtins.toPath` within the REPL for more") sp

private def simplifyNot (s : String) (sp : Span) (p : Node) : Option Report := do
  guard (p.tag == "paren")
  let [bin] := p.kids | none
  guard (bin.tag == "bin" && bin.val == "==")
  let [a, b] := bin.kids | none
  guard (a.present && b.present)
  return warn 18 "This boolean expression can be simplified"
    "Try `!=` instead of `!(... == ...)`" sp (some (a.txt s ++ " != " ++ b.txt s))

private def hasDefault (s : String) (sp : Span) (cond yes no : Node) : Option Report := do
  guard (cond.tag == "has" && yes.tag == "select" && no.present)
  let [base, attrs] := cond.kids | none
  let sel := base.txt s ++ "." ++ attrs.txt s
  guard (sel == yes.txt s)
  let fallback := no.txt s
  let rhs := if ["id", "str", "select", "paren", "set", "list"].contains no.tag
             then fallback else "(" ++ fallback ++ ")"
  let fix := sel ++ " or " ++ rhs
  return warn 19 "This `if` expression can be simplified with `or`"
    ("Consider using `" ++ fix ++ "` instead of this `if` expression") sp (some fix)

private def concat (s : String) (sp : Span) (a b : Node) : Option Report := do
  guard (a.present && b.present)
  let keep ← if a.tag == "list" && a.kids.isEmpty then some b
             else if b.tag == "list" && b.kids.isEmpty then some a
             else none
  return warn 23 "Unnecessary concatenation with empty list"
    "Concatenation with the empty list, `[]`, is a no-op" sp (some (keep.txt s))

/-- Inspect one node only. The caller owns source-order traversal and passes
    enclosing nodes nearest first. All text in diagnostics/edits is taken
    from the original scalar spans, including trivia internal to operands. -/
def inspect (s : String) (n : Node) (anc : List Node) : List Report :=
  let r : Option Report := match n.tag, n.kids with
    | "bin", [a, b] =>
      if n.val == "==" || n.val == "!=" then comparison s n.sp n.val a b
      else if n.val == "++" then concat s n.sp a b
      else none
    | "lambda", [param, body] => eta s n.sp param body
    | "binding", [_, rhs] => redundantParen s rhs "Useless parentheses around value in binding"
    | "let", kids => kids.getLast?.bind fun body =>
      redundantParen s body "Useless parentheses around body of `let` expression"
    | "paren", [child] => primitiveParen s n child anc
    | "uri", _ => some (warn 12 "Found unquoted URI expression"
      "Consider quoting this URI expression" n.sp (some ("\"" ++ n.txt s ++ "\"")))
    | "apply", [f, _] => deprecated s n.sp f
    | "unary", [p] => if n.val == "!" then simplifyNot s n.sp p else none
    | "if", [c, t, e] => hasDefault s n.sp c t e
    | _, _ => none
  r.toList

end Statix.ExprLint


