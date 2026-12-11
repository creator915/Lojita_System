import Ag.Types
import Ag.ExprDate
import Ag.ExprOps
import Ag.ExprFns
import Ag.ExprLex
namespace Ag.Expr

open Ag.Types Ag.ExprDate Ag.ExprOps Ag.ExprFns Ag.ExprLex

private structure Input where
  text : String
  clock : String
  tokens : Array Token

private def mark (p : Input) (i : Nat) (s : String) : Bool :=
  (p.tokens[i]?).any (fun t => t.kind == .sym && t.val == s)

private def isName (t : Token) : Bool :=
  t.kind == .word && !((t.val.toList.head?).any Char.isDigit)

private def key? (p : Input) (i : Nat) : Option (String × Nat) := do
  let t ← p.tokens[i]?
  if t.kind == .quoted && mark p (i+1) "]" then return (t.val, i+2)
  failure

private def bracketIndex? (p : Input) (i : Nat) : Option (Int × Nat) := do
  let neg := mark p i "-"
  let k := if neg then i+1 else i
  let t ← p.tokens[k]?
  if t.kind != .word || !mark p (k+1) "]" then failure
  let n ← t.val.toNat?
  return (if neg then -(Int.ofNat n) else (Int.ofNat n), k+2)

private abbrev Result := Except Diag (Eval × Nat)

private def path (p : Input) : Nat → Eval → Nat → Result
  | 0, _, _ => .error badSyntax
  | n+1, base, i => do
    if mark p i "." then
      if mark p (i+1) "[" then
        let some (s,k) := key? p (i+2) | throw badSyntax
        path p n (atKey base s) k
      else
        let some t := p.tokens[i+1]? | throw badSyntax
        if !isName t then throw badSyntax
        path p n (atKey base t.val) (i+2)
    else if mark p i "[" then
      if let some (j,k) := bracketIndex? p (i+1) then path p n (atIndex base j) k else throw badSyntax
    else return (base,i)

private def precedence (t : Token) : Nat :=
  if t.kind == .quoted then 0 else
  match t.val with
  | "or" | "||" => 1
  | "and" | "&&" => 2
  | "==" | "!=" | "<>" | "<" | ">" | "<=" | ">=" => 3
  | "+" | "-" => 4
  | "*" | "/" => 5
  | _ => 0

private def beforeClose (p : Input) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | n+1, i, depth =>
    if i ≥ p.tokens.size then i else
    if mark p i ")" && depth == 0 then i else
      beforeClose p n (i+1) (if mark p i "(" then depth+1 else if mark p i ")" then depth-1 else depth)

private def unhandled (p : Input) (i : Nat) : Diag :=
  let k := beforeClose p (p.tokens.size-i+1) i 0
  let a := (p.tokens[i]?).map Token.lo |>.getD p.text.length
  let b := (p.tokens[k-1]?).map Token.hi |>.getD p.text.length
  let frag := str ((p.text.toList.drop a).take (max 1 (b-a)))
  {msg := "unhandled input", frag := frag}

private def localize {α : Type} (p : Input) (i : Nat) (act : Except Diag α) : Except Diag α :=
  match act with
  | .error e => if e.msg == "unrecognized syntax" && e.frag == "" then .error (unhandled p i) else .error e
  | .ok x => .ok x

private abbrev OperandParser := Nat → Nat → Result

private def infixes (p : Input) (sub : OperandParser) : Nat → Eval → Nat → Nat → Result
  | 0, _, _, _ => .error badSyntax
  | n+1, lhs, i, bp => do
    let some t := p.tokens[i]? | return (lhs,i)
    let prec := precedence t
    if prec < bp then return (lhs,i)
    -- Parse the right operand at a higher precedence, then loop left-associatively.
    let (rhs,k) ← sub (i+1) (prec+1)
    infixes p sub n (opEval t.val lhs rhs) k bp

private def arguments (p : Input) (sub : OperandParser) :
    Nat → Nat → Nat → List Eval → Except Diag (List Eval × Nat)
  | 0, _, _, _ => .error badSyntax
  | n+1, i, blame, acc => do
    let (e,k) ← localize p blame (sub i 1)
    if mark p k ")" then return ((e::acc).reverse, k+1)
    if mark p k "," then arguments p sub n (k+1) k (e::acc) else throw (unhandled p k)

private def word (p : Input) (sub : OperandParser) (t : Token) (i : Nat) : Result := do
  if let some k := t.val.toNat? then
    if let some unit := p.tokens[i+1]? then
      if unit.kind == .word then
        if let some ns := unitNs? unit.val then return (literal (.dur (Int.ofNat k * ns)), i+2)
    return (literal (.int k), i+1)
  if !isName t then
    if let some ns := duration? t.val then return (literal (.dur ns), i+1)
    throw badSyntax
  if mark p (i+1) "(" then
    if mark p (i+2) ")" then
      if t.val == "now" then
        let k := clockCalls ((p.text.take t.lo).toString)
        return (fun row => .ok (.date ((row.samples[row.clockBase + k]?).elim p.clock
          (fun ns => formatISO (Int.ofNat ns)))), i+3)
      return (← makeCall p.clock t.val [], i+3)
    let (args,k) ← arguments p sub (p.tokens.size-i+1) (i+2) (i+2) []
    return (← makeCall p.clock t.val args, k)
  match t.val with
  | "true" => return (literal (.bool true), i+1)
  | "false" => return (literal (.bool false), i+1)
  | "null" => return (literal .null, i+1)
  | _ => path p (p.tokens.size+1) (field t.val) (i+1)

private def atom (p : Input) (sub : OperandParser) (i : Nat) : Result := do
  let some t := p.tokens[i]? | throw badSyntax
  if t.kind == .quoted then return (literal (.str t.val), i+1)
  if t.kind == .word then word p sub t i
  else if t.val == "(" then
    let (e,k) ← localize p (i+1) (sub (i+1) 1)
    if !mark p k ")" then throw (unhandled p k)
    return (e,k+1)
  else if t.val == "!" then
    let (e,k) ← sub (i+1) 6
    return (negate e, k)
  else if t.val == "[" then
    let some (s,k) := key? p (i+1) | throw badSyntax
    path p (p.tokens.size+1) (field s) k
  else throw badSyntax

private def parseBP (p : Input) : Nat → Nat → Nat → Result
  | 0, _, _ => .error badSyntax
  | n+1, i, bp => do
    let sub := fun j prec => parseBP p n j prec
    let (lhs,k) ← atom p sub i
    infixes p sub (p.tokens.size-k+1) lhs k bp

-- Pure callers can inject the same statement clock for every row.
def compileAt (nowISO : String) : ExprCompiler := fun source => do
  let p : Input := ⟨source, nowISO, ← lex source⟩
  if mark p 0 "-" then throw {msg := "expecting an expression"}
  let (e,k) ← parseBP p (p.tokens.size+1) 0 1
  if k != p.tokens.size then throw badSyntax
  return e

def compile : ExprCompiler := compileAt "1970-01-01T00:00:00+00:00"

end Ag.Expr
