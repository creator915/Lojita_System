import LuaVM.Lexer
import LuaVM.Types
namespace LuaVM.ParseCore
open LuaVM.Lexer LuaVM.Types

structure Binding where
  name : String
  attr : String := ""
  isGlobal : Bool := false

structure Jump where
  name : String
  line : Nat
  depth : Nat

structure Label extends Jump where
  serial : Nat
  locals : List Binding

-- A label is visible throughout its own block (but not across functions).
-- Unresolved jumps leave a block at its entry depth, never with inner locals.
structure Scope where
  saved : List Binding
  base : Nat
  labels : List Label := []
  jumps : List Jump := []
  serial : Nat := 0

inductive VarargMode where
  | fixed
  | raw
  | named

structure Context where
  locals : List Binding := []
  depth : Nat := 0
  scopes : List Scope := []
  loops : Nat := 0
  varargs : VarargMode := .raw  -- chunks receive raw varargs

structure Cursor where
  source : String
  tokens : Array Token
  pos : Nat := 0
  ctx : Context := {}

abbrev P := EStateM String Cursor

def look (offset : Nat := 0) : P Token := do
  let s ← get
  let t := s.tokens[s.pos+offset]?.getD {}
  if let .bad msg := t.kind then throw msg
  return t

def skip : P Unit := modify fun s => {s with pos := s.pos+1}

-- Every successful iteration of a grammar loop consumes at least one token.
def budget : P Nat := do
  let s ← get
  return s.tokens.size - s.pos + 1

def isAt (word : String) : P Bool := do return (← look).kind == .sym word

def eat (word : String) : P Bool := do
  if ← isAt word then skip; return true
  return false

def errAt {α : Type} (line : Nat) (message : String) : P α := do
  throw (diagnostic (← get).source line message)

def nearErr {α : Type} (message : String) : P α := do
  let t ← look
  errAt t.line (message ++ " near " ++ t.kind.nearText)

def need (word : String) : P Unit := do
  unless ← eat word do nearErr ("'" ++ word ++ "' expected")

def closeAt (right left : String) (start : Nat) : P Unit := do
  unless ← eat right do
    let extra := if (← look).line != start then
      " (to close '" ++ left ++ "' at line " ++ toString start ++ ")" else ""
    nearErr ("'" ++ right ++ "' expected" ++ extra)

def nameToken : P String := do
  let .name s := (← look).kind | nearErr "<name> expected"
  skip
  return s

def changeCtx (f : Context → Context) : P Unit :=
  modify fun s => {s with ctx := f s.ctx}

def bindName (b : Binding) : P Unit :=
  changeCtx fun c => {c with locals := b :: c.locals, depth := c.depth + (if b.isGlobal then 0 else 1)}

-- The current binding list already includes captures and is restored at every
-- scope exit. Derive the declaration policy from it, so it cannot leak out of
-- a block or switch on prematurely while reading a declaration's RHS.
private def effectiveBinding (bs : List Binding) (name : String) : Option Binding :=
  let exact := bs.find? fun b => b.name == name
  if name == "_ENV" then exact  -- implicit _ENV is an upvalue, not a wildcard global
  else exact.orElse fun _ => bs.find? fun b => b.isGlobal && b.name == "*"

def nameExpr (name : String) (line : Nat) : P Node := do
  let bs := (← get).ctx.locals
  match effectiveBinding bs name with
  | some b =>
    if b.isGlobal && b.name != "*" then return .index (.var "_ENV") (.str name)
    return .var name
  | none =>
    if name != "_ENV" && bs.any (·.isGlobal) then
      errAt line ("variable '" ++ name ++ "' not declared")
    else return .var name

def writable (name : String) : P Unit := do
  let effective := effectiveBinding (← get).ctx.locals name
  if effective.any (fun b => b.attr != "") then
    errAt (← look).line ("attempt to assign to const variable '" ++ name ++ "'")

private def enterScope : P Unit := changeCtx fun c =>
  {c with scopes := {saved := c.locals, base := c.depth} :: c.scopes}

def nonLabel : P Unit := changeCtx fun c => match c.scopes with
  | [] => c
  | sc :: cs => {c with scopes := {sc with serial := sc.serial+1} :: cs}

def addLabel (name : String) (line : Nat) : P Unit := do
  let c := (← get).ctx
  let sc :: cs := c.scopes | errAt line "label outside block"
  if let some l := sc.labels.find? (fun l => l.name == name) then
    errAt line ("label '" ++ name ++ "' already defined on line " ++ toString l.line)
  let l : Label := {name, line, depth := c.depth, serial := sc.serial, locals := c.locals}
  changeCtx fun k => {k with scopes := {sc with labels := l :: sc.labels} :: cs}

def addJump (name : String) (line : Nat) : P Unit := do
  let c := (← get).ctx
  let sc :: cs := c.scopes | errAt line "goto outside block"
  changeCtx fun k => {k with scopes := {sc with jumps := ⟨name,line,c.depth⟩ :: sc.jumps} :: cs}

private def resolve (source : String) (sc : Scope) (trailing : Bool) :
    List Jump → List Jump → Except String (List Jump)
  | [], acc => .ok acc
  | j :: js, acc =>
    match sc.labels.find? (fun l => l.name == j.name) with
    | none => resolve source sc trailing js ({j with depth := min sc.base j.depth} :: acc)
    | some l =>
      let target := if trailing && l.serial == sc.serial then sc.base else l.depth
      if target ≤ j.depth then resolve source sc trailing js acc
      else
        let localName := (((l.locals.filter fun b => !b.isGlobal)[l.depth - j.depth - 1]?).map Binding.name).getD "?"
        .error (diagnostic source l.line ("<goto " ++ j.name ++ "> at line " ++ toString j.line ++
          " jumps into the scope of local '" ++ localName ++ "'"))

private def exitScope (trailing : Bool) : P Unit := do
  let s ← get
  let sc :: cs := s.ctx.scopes | nearErr "unmatched scope"
  let js ← match resolve s.source sc trailing sc.jumps.reverse [] with
    | .ok v => pure v | .error msg => throw msg
  let parents ← match cs with
    | p :: ps => pure ({p with jumps := js ++ p.jumps} :: ps)
    | [] => do
      if let j :: _ := js.reverse then
        errAt j.line ("no visible label '" ++ j.name ++ "' for <goto> at line " ++ toString j.line)
      pure []
  changeCtx fun c => {c with locals := sc.saved, depth := sc.base, scopes := parents}

def inScope {α : Type} (act : P α) (looping : Bool := false) (trailing : Bool := true) : P α := do
  enterScope
  if looping then changeCtx fun c => {c with loops := c.loops+1}
  let v ← act
  exitScope trailing
  if looping then changeCtx fun c => {c with loops := c.loops-1}
  return v

def inFunction {α : Type} (mode : VarargMode) (act : P α) : P α := do
  let outer := (← get).ctx
  changeCtx fun c => {c with scopes := [], loops := 0, varargs := mode}
  let x ← inScope act
  changeCtx fun _ => outer
  return x

def commaTail {α : Type} (item : P α) : Nat → List α → P (List α)
  | 0, _ => nearErr "invalid list progress"
  | n+1, acc => do
    if ← eat "," then commaTail item n ((← item) :: acc)
    else return acc.reverse

def commaList {α : Type} (item : P α) : P (List α) := do
  let x ← item
  commaTail item (← budget) [x]

def endsBlock : Kind → Bool
  | .eof | .sym "end" | .sym "until" | .sym "else" | .sym "elseif" => true
  | _ => false

-- The only recursive calls shared by the expression and statement grammars.
structure Readers where
  expr : Nat → P Node
  blockBody : P Node

def Readers.exp (r : Readers) := r.expr 1
def Readers.exps (r : Readers) := commaList r.exp

end LuaVM.ParseCore
