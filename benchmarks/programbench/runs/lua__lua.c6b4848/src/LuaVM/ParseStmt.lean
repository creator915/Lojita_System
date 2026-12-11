import LuaVM.ParseExpr
import LuaVM.ParseCore
import LuaVM.Lexer
import LuaVM.Types
namespace LuaVM.ParseStmt
open LuaVM.Types LuaVM.Lexer LuaVM.ParseCore LuaVM.ParseExpr

private def asTarget (x : Suffixed) : P Node := do
  if let some s := x.bareName then writable s
  match x.node with
  | .var _ | .index _ _ => return x.node
  | _ => nearErr "syntax error"

private def assignmentOrCall (r : Readers) : P Node := do
  let x ← suffixed r
  if (← isAt "=") || (← isAt ",") then
    let lhs ← asTarget x
    let xs ← commaTail (do asTarget (← suffixed r)) (← budget) [lhs]
    need "="
    return .assign xs (← r.exps)
  match x.node with
  | .call _ _ | .method _ _ _ => return x.node
  | _ => nearErr "syntax error"

private def funPath : Nat → Node → P (Node × Bool)
  | 0, _ => nearErr "invalid function name progress"
  | n+1, x => do
    if ← eat "." then funPath n (.index x (.str (← nameToken)))
    else if ← eat ":" then return (.index x (.str (← nameToken)), true)
    else return (x,false)

private def functionStmt (r : Readers) (line : Nat) : P Node := do
  let nameLine := (← look).line
  let s ← nameToken
  let root ← nameExpr s nameLine
  if !(← isAt ".") && !(← isAt ":") then writable s
  let (lhs, methodDecl) ← funPath (← budget) root
  return .assign [lhs] [← functionValue r line methodDecl]

private def readAttr : P String := do
  if !(← eat "<") then return ""
  let a ← nameToken
  need ">"
  if a != "const" && a != "close" then nearErr ("unknown attribute '" ++ a ++ "'")
  return a

private def declName (sharedAttr : String) (isGlobal : Bool) : P Binding := do
  let s ← nameToken
  let a ← readAttr
  let attr := if a == "" then sharedAttr else a
  if isGlobal && attr == "close" then nearErr "global variable cannot be to-be-closed"
  return {name := s, attr, isGlobal}

private def envKey (s : String) : Node := .index (.var "_ENV") (.str s)

private def declaration (r : Readers) (isGlobal : Bool) : P Node := do
  let fline := (← look).line
  if ← eat "function" then
    let name ← nameToken
    bindName {name, isGlobal}
    let f ← functionValue r fline
    if isGlobal then return .assign [envKey name] [f]
    return .localFun name f
  let sharedAttr ← readAttr
  if isGlobal then
    if ← eat "*" then
      if sharedAttr == "close" then nearErr "global variable cannot be to-be-closed"
      bindName {name := "*", attr := sharedAttr, isGlobal := true}
      return .block []
  let bs ← commaList (declName sharedAttr isGlobal)
  if (bs.filter fun b => b.attr == "close").length > 1 then nearErr "multiple to-be-closed variables in local list"
  let rhs ← if ← eat "=" then r.exps else pure []
  for b in bs do bindName b
  if isGlobal then
    if rhs.isEmpty then return .block []
    return .assign (bs.map fun b => envKey b.name) rhs
  -- Only the evaluator's declaration slot is tagged; source references and
  -- readonly/scope diagnostics continue to use the unmodified binding name.
  let slots := bs.map fun b => if b.attr == "close" then "!close:" ++ b.name else b.name
  return .localBind slots rhs

private def globalDeclAhead : Kind → Bool
  | .name _ | .sym "function" | .sym "*" | .sym "<" => true
  | _ => false

private def ifClauses (r : Readers) (start : Nat) : Nat → List (Node × Node) → P Node
  | 0, _ => nearErr "invalid branch progress"
  | n+1, acc => do
    let test ← r.exp
    need "then"
    let yes ← inScope r.blockBody
    let acc' := (test,yes) :: acc
    if ← eat "elseif" then ifClauses r start n acc'
    else
      let no ← if ← eat "else" then inScope r.blockBody else pure (.block [])
      closeAt "end" "if" start
      return .ite acc'.reverse no

private def forBody (r : Readers) (start : Nat) (name : String) (names : List String) : P Node := do
  need "do"
  let body ← inScope (do
    bindName {name, attr := "const"}
    for s in names do bindName {name := s}
    r.blockBody) true
  closeAt "end" "for" start
  return body

private def forStmt (r : Readers) (start : Nat) : P Node := do
  let s ← nameToken
  if ← eat "=" then
    let lo ← r.exp
    need ","
    let hi ← r.exp
    let step ← if ← eat "," then r.exp else pure (.num "1")
    return .forNum s lo hi step (← forBody r start s [])
  let names ← commaTail nameToken (← budget) [s]
  need "in"
  let xs ← r.exps
  return .forIn names xs (← forBody r start s (names.drop 1))

private def statement (r : Readers) (t : Token) : P Node := do
  match t.kind with
  | .sym "do" =>
    skip
    let b ← inScope r.blockBody
    closeAt "end" "do" t.line
    return b
  | .sym "while" =>
    skip
    let e ← r.exp
    need "do"
    let b ← inScope r.blockBody true
    closeAt "end" "while" t.line
    return .whileDo e b
  | .sym "repeat" =>
    skip
    inScope (do
      let b ← r.blockBody
      closeAt "until" "repeat" t.line
      return Node.repeatDo b (← r.exp)) true false
  | .sym "if" =>
    skip
    ifClauses r t.line (← budget) []
  | .sym "for" =>
    skip
    forStmt r t.line
  | .sym "function" =>
    skip
    functionStmt r t.line
  | .sym "local" =>
    skip
    declaration r false
  | .name "global" =>
    if globalDeclAhead (← look 1).kind then skip; declaration r true
    else assignmentOrCall r
  | .sym "break" =>
    if (← get).ctx.loops == 0 then errAt t.line "break outside loop"
    skip
    return .breakDo
  | .sym "::" =>
    skip
    let s ← nameToken
    need "::"
    addLabel s t.line
    return .label s
  | .sym "goto" =>
    skip
    let s ← nameToken
    addJump s t.line
    return .jump s
  | _ => assignmentOrCall r

-- Stop after return: the caller must see its actual block terminator (or EOF),
-- not another statement. Semicolons elsewhere are empty statements.
private def statements (r : Readers) : Nat → List Node → P Node
  | 0, _ => nearErr "invalid statement progress"
  | n+1, acc => do
    let t ← look
    if endsBlock t.kind then return .block acc.reverse
    if ← eat ";" then return ← statements r n acc
    unless t.kind == .sym "::" do nonLabel
    if ← eat "return" then
      let k := (← look).kind
      let xs ← if endsBlock k || k == .sym ";" then pure [] else r.exps
      let _ ← eat ";"
      return .block ((.atLine t.line (.ret xs) :: acc).reverse)
    let s ← statement r t
    statements r n (.atLine t.line s :: acc)

def block (r : Readers) : P Node := do statements r (← budget) []

end LuaVM.ParseStmt
