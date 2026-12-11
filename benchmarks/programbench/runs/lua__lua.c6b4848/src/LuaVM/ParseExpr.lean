import LuaVM.ParseCore
import LuaVM.Lexer
import LuaVM.Types
namespace LuaVM.ParseExpr
open LuaVM.Types LuaVM.Lexer LuaVM.ParseCore

private structure Formals where
  names : List String := []
  variadic : Bool := false
  packName : Option String := none

private def readFormals : Nat → List String → P Formals
  | 0, _ => nearErr "invalid parameter list progress"
  | n+1, acc => do
    if ← eat "..." then
      let packName ← match (← look).kind with
        | .name s => do skip; pure (some s)
        | _ => pure none
      return {names := acc.reverse, variadic := true, packName}
    let .name s := (← look).kind | nearErr "<name> or '...' expected"
    skip
    let acc' := s :: acc
    if ← eat "," then readFormals n acc' else return {names := acc'.reverse}

-- This slot is deliberately not a Lua identifier. Source locals can shadow the
-- visible vararg alias, but not the table consulted by a vararg expression.
private def varargSlot := "!vararg.table"

-- Do not lose the line of an anonymous function nested in a multiline expression.
def functionValue (r : Readers) (line : Nat) (methodDecl : Bool := false) : P Node := do
  let parLine := (← look).line
  need "("
  let f ← if ← isAt ")" then pure ({} : Formals) else readFormals (← budget) []
  closeAt ")" "(" parLine
  let params := if methodDecl then "self" :: f.names else f.names
  let mode : VarargMode := if f.packName.isSome then .named else if f.variadic then .raw else .fixed
  let b ← inFunction mode do
    for x in params do bindName {name := x}
    if let some x := f.packName then bindName {name := x, attr := "const"}
    let body ← r.blockBody
    closeAt "end" "function" line
    match f.packName, body with
    | none, _ => pure body
    | some x, .block ss =>
      -- Only pack sees the raw call-frame varargs. Both bindings then refer
      -- to one table, including its explicit count (nil entries are valid).
      let pack := Node.call (.var "!vararg.pack") [.dots]
      let hold := Node.atLine line (.localBind [varargSlot] [pack])
      let alias := Node.atLine line (.localBind [x] [.var varargSlot])
      pure (.block (hold :: alias :: ss))
    | some _, _ => nearErr "expected function body block"
  return .atLine line (.func params f.variadic b)

private abbrev Field := Option Node × Node

private def tableField (r : Readers) : P Field := do
  let line := (← look).line
  if ← eat "[" then
    let key ← r.exp
    closeAt "]" "[" line
    need "="
    return (some key, ← r.exp)
  if let .name s := (← look).kind then
    if (← look 1).kind == .sym "=" then
      skip
      skip
      return (some (.str s), ← r.exp)
  return (none, ← r.exp)

private def tableLoop (r : Readers) (line : Nat) : Nat → List Field → P Node
  | 0, _ => nearErr "invalid table progress"
  | n+1, acc => do
    if ← eat "}" then return .table acc.reverse
    let field ← tableField r
    let sep ← if ← eat "," then pure true else eat ";"
    if sep then tableLoop r line n (field :: acc)
    else
      closeAt "}" "{" line
      return .table ((field :: acc).reverse)

def tableValue (r : Readers) : P Node := do
  let line := (← look).line
  need "{"
  tableLoop r line (← budget) []

private def beginsArgs : Kind → Bool
  | .sym "(" | .sym "{" | .str _ => true
  | _ => false

private def arguments (r : Readers) : P (List Node) := do
  let t ← look
  match t.kind with
  | .sym "(" =>
    skip
    if ← eat ")" then return []
    let xs ← r.exps
    closeAt ")" "(" t.line
    return xs
  | .sym "{" => return [← tableValue r]
  | .str s => skip; return [.str s]
  | _ => nearErr "function arguments expected"

structure Suffixed where
  node : Node
  bareName : Option String := none

private def suffixLoop (r : Readers) : Nat → Suffixed → P Suffixed
  | 0, _ => nearErr "invalid suffix progress"
  | n+1, x => do
    let t ← look
    match t.kind with
    | .sym "." =>
      skip
      let s ← nameToken
      suffixLoop r n {node := .index x.node (.str s)}
    | .sym "[" =>
      skip
      let k ← r.exp
      closeAt "]" "[" t.line
      suffixLoop r n {node := .index x.node k}
    | .sym ":" =>
      skip
      let s ← nameToken
      suffixLoop r n {node := .method x.node s (← arguments r)}
    | other =>
      if beginsArgs other then suffixLoop r n {node := .call x.node (← arguments r)}
      else return x

def suffixed (r : Readers) : P Suffixed := do
  let t ← look
  let first ← match t.kind with
    | .sym "(" => do
      skip
      let e ← r.exp
      closeAt ")" "(" t.line
      pure ({node := .one e} : Suffixed)
    | .name s => do
      skip
      pure {node := (← nameExpr s t.line), bareName := some s}
    | _ => nearErr "unexpected symbol"
  suffixLoop r (← budget) first

private def simpleExp (r : Readers) : P Node := do
  let t ← look
  match t.kind with
  | .num s => skip; return .num s
  | .str s => skip; return .str s
  | .sym "nil" => skip; return .nilLit
  | .sym "true" => skip; return .boolLit true
  | .sym "false" => skip; return .boolLit false
  | .sym "..." =>
    match (← get).ctx.varargs with
    | .fixed => nearErr "cannot use '...' outside a vararg function"
    | .raw => skip; pure .dots
    | .named => skip; pure (.call (.var "!vararg.unpack") [.var varargSlot])
  | .sym "function" => skip; functionValue r t.line
  | .sym "{" => tableValue r
  | _ => return (← suffixed r).node

-- Left-associative operators recurse at p+1; right-associative ones at p.
-- Unary precedence (11) lies strictly between multiplication and power.
private def power : String → Nat × Bool
  | "or" => (1,false)
  | "and" => (2,false)
  | "<" | ">" | "<=" | ">=" | "~=" | "==" => (3,false)
  | "|" => (4,false)
  | "~" => (5,false)
  | "&" => (6,false)
  | "<<" | ">>" => (7,false)
  | ".." => (8,true)
  | "+" | "-" => (9,false)
  | "*" | "/" | "//" | "%" => (10,false)
  | "^" => (12,true)
  | _ => (0,false)

private def binaryLoop (r : Readers) (limit : Nat) : Nat → Node → P Node
  | 0, _ => nearErr "invalid operator progress"
  | n+1, lhs => do
    let .sym op := (← look).kind | return lhs
    let (p,right) := power op
    if p == 0 || p < limit then return lhs
    skip
    let rhs ← r.expr (if right then p else p+1)
    binaryLoop r limit n (.binary op lhs rhs)

def expression (r : Readers) (limit : Nat) : P Node := do
  let lhs ← match (← look).kind with
    | .sym op => do
      if ["not","#","-","~"].contains op then
        skip
        pure (Node.unary op (← r.expr 11))
      else simpleExp r
    | _ => simpleExp r
  binaryLoop r limit (← budget) lhs

end LuaVM.ParseExpr
