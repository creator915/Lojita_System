import Fblog.LuaLex
import Fblog.LuaPat
namespace Fblog.LuaSyntax
open Fblog.LuaLex
open Fblog.LuaPat (Bytes bytes)

mutual
inductive E where
  | nil (l : Nat)
  | bool (l : Nat) (v : Bool)
  | num (l : Nat) (s : String)
  | str (l : Nat) (s : Bytes)
  | var (l : Nat) (s : String)
  | dots (l : Nat)
  | group (l : Nat) (v : E)
  | idx (l : Nat) (t k : E)
  | call (l : Nat) (f : E) (args : List E)
  | method (l : Nat) (recv : E) (name : String) (args : List E)
  | unary (l : Nat) (op : String) (a : E)
  | bin (l : Nat) (op : String) (a b : E)
  | table (l : Nat) (fs : List (Option E × E))
  | fn (l : Nat) (params : List String) (vararg : Bool) (ss : List S)
inductive S where
  | ret (l : Nat) (vs : List E)
  | act (v : E)
  | set (l : Nat) (ks vs : List E)
  | localVars (ns : List String) (vs : List E)
  | localFn (name : String) (f : E)
  | cond (branches : List (E × List S)) (onElse : List S)
  | block (ss : List S)
  | loop (p : E) (ss : List S)
  | repeatLoop (ss : List S) (p : E)
  | forNum (l : Nat) (n : String) (a b : E) (step : Option E) (ss : List S)
  | forIn (l : Nat) (ns : List String) (vs : List E) (ss : List S)
  | brk (l : Nat)
end
def E.line : E → Nat
  | .nil l | .bool l _ | .num l _ | .str l _ | .var l _ | .dots l | .group l _ | .idx l _ _ |
    .call l _ _ | .method l _ _ _ | .unary l _ _ | .bin l _ _ _ | .table l _ | .fn l _ _ _ => l
def E.assignable : E → Bool | .var .. | .idx .. => true | _ => false
def E.callLike : E → Bool | .call .. | .method .. => true | _ => false

abbrev P := StateT (List Tok) (Except SynErr)
def peek : P Tok := return (← get).headD ⟨.eof,"<eof>",1,#[]⟩
def peek2 : P Tok := return ((← get).drop 1).headD ⟨.eof,"<eof>",1,#[]⟩
def pop : P Tok := do
  let t ← peek
  modify fun ts => ts.drop 1
  return t
def eat (s : String) : P Bool := do
  if (← peek).text == s then let _ ← pop; return true else return false
def synFail {α : Type} (msg : String) : P α := do
  let t ← peek
  throw ⟨t.line,msg ++ " near " ++ near t⟩
def expect (s : String) : P Unit := do
  if !(← eat s) then synFail ("'" ++ s ++ "' expected")
def close (s opener : String) (l : Nat) : P Unit := do
  if !(← eat s) then
    let t ← peek
    let note := if t.line != l then " (to close '" ++ opener ++ "' at line " ++ toString l ++ ")" else ""
    synFail ("'" ++ s ++ "' expected" ++ note)
def name : P String := do
  if (← peek).kind != .name then return ← synFail "<name> expected"
  return (← pop).text
def namesTail : Nat → List String → P (List String)
  | 0, _ => synFail "too many names"
  | k+1, acc => do
    if ← eat "," then namesTail k ((← name)::acc) else return acc.reverse
def params : Nat → List String → P (List String × Bool)
  | 0, _ => synFail "too many parameters"
  | k+1, acc => do
    if ← eat "..." then return (acc.reverse,true)
    if (← peek).kind != .name then return ← synFail "<name> or '...' expected"
    let n ← name
    if ← eat "," then params k (n::acc) else return ((n::acc).reverse,false)

def bp (op : String) : Nat :=
  match op with
  | "or" => 1 | "and" => 2
  | "==" | "~=" | "<" | "<=" | ">" | ">=" => 3
  | "|" => 4 | "~" => 5 | "&" => 6 | "<<" | ">>" => 7 | ".." => 8
  | "+" | "-" => 9 | "*" | "/" | "//" | "%" => 10 | "^" => 12
  | _ => 0
def blockEnd (t : Tok) := t.kind == .eof || ["end","elseif","else","until"].contains t.text

def qualifiedName : Nat → E → P (E × Bool)
  | 0, _ => synFail "function name too complex"
  | k+1, e => do
    let t ← peek
    if ← eat "." then qualifiedName k (.idx t.line e (.str t.line (bytes (← name))))
    else if ← eat ":" then return (.idx t.line e (.str t.line (bytes (← name))), true)
    else return (e,false)

structure Readers where
  expr : Nat → P E
  moreBin : Nat → E → P E
  atom : P E
  primary : P E
  suffixes : E → P E
  callArgs : P (List E)
  exprs : P (List E)
  fields : Nat → List (Option E × E) → P (List (Option E × E))
  fnBody : Nat → Bool → P E
  block : List S → P (List S)
  ifBranches : Nat → List (E × List S) → P S
  assigns : Nat → List E → E → P S
  statement : P S

def exprF (r : Readers) (mn : Nat) : P E := do
    let t ← peek
    let lhs ← if ["-","#","not","~"].contains t.text then do
      let _ ← pop
      pure (E.unary t.line t.text (← r.expr 11))
      else r.atom
    r.moreBin mn lhs

def moreBinF (r : Readers) (mn : Nat) (lhs : E) : P E := do
    let t ← peek
    let prec := bp t.text
    if prec < mn then return lhs
    let _ ← pop
    let rhs ← r.expr (if t.text == "^" || t.text == ".." then prec else prec+1)
    r.moreBin mn (.bin t.line t.text lhs rhs)

def atomF (r : Readers) : P E := do
    let t ← peek
    match t.kind with
    | .lit => let _ ← pop; return .str t.line t.data
    | .num => let _ ← pop; return .num t.line t.text
    | _ =>
      if ← eat "true" then return .bool t.line true
      if ← eat "false" then return .bool t.line false
      if ← eat "nil" then return .nil t.line
      if ← eat "..." then return .dots t.line
      if ← eat "function" then return ← r.fnBody t.line false
      if ← eat "{" then return .table t.line (← r.fields t.line [])
      r.primary

def primaryF (r : Readers) : P E := do
    let t ← peek
    if t.kind == .name then
      let _ ← pop
      return ← r.suffixes (.var t.line t.text)
    if ← eat "(" then
      let x ← r.expr 1
      close ")" "(" t.line
      return ← r.suffixes (.group t.line x)
    synFail "unexpected symbol"

def suffixesF (r : Readers) (e : E) : P E := do
    let t ← peek
    if ← eat "." then
      let n ← name
      return ← r.suffixes (.idx t.line e (.str t.line (bytes n)))
    if ← eat "[" then
      let key ← r.expr 1
      expect "]"
      return ← r.suffixes (.idx t.line e key)
    if ← eat ":" then
      let n ← name
      let args ← r.callArgs
      return ← r.suffixes (.method t.line e n args)
    if t.text == "(" || t.text == "{" || t.kind == .lit then
      let args ← r.callArgs
      return ← r.suffixes (.call t.line e args)
    return e

def callArgsF (r : Readers) : P (List E) := do
    let t ← peek
    if ← eat "(" then
      if ← eat ")" then return []
      let es ← r.exprs
      close ")" "(" t.line
      return es
    if ← eat "{" then return [.table t.line (← r.fields t.line [])]
    if t.kind == .lit then let _ ← pop; return [.str t.line t.data]
    synFail "function arguments expected"

def exprsF (r : Readers) : P (List E) := do
    let a ← r.expr 1
    if ← eat "," then return a :: (← r.exprs)
    return [a]

def fieldsF (r : Readers) (l : Nat) (acc : List (Option E × E)) : P (List (Option E × E)) := do
    if ← eat "}" then return acc.reverse
    let t ← peek
    let key ← if ← eat "[" then do
      let key ← r.expr 1
      expect "]"
      expect "="
      pure (some key)
      else if t.kind == .name && (← peek2).text == "=" then do
        let _ ← pop
        let _ ← pop
        pure (some (E.str t.line (bytes t.text)))
      else pure none
    let val ← r.expr 1
    if ← eat "," then return ← r.fields l ((key,val)::acc)
    if ← eat ";" then return ← r.fields l ((key,val)::acc)
    close "}" "{" l
    return ((key,val)::acc).reverse

def fnBodyF (r : Readers) (k : Nat) (l : Nat) (withSelf : Bool) : P E := do
    expect "("
    let (ns,va) ← if (← peek).text == ")" then pure ([],false) else params k []
    expect ")"
    let body ← r.block []
    close "end" "function" l
    return .fn l ((if withSelf then ["self"] else []) ++ ns) va body

def blockF (r : Readers) (acc : List S) : P (List S) := do
    let t ← peek
    if blockEnd t then return acc.reverse
    if ← eat ";" then return ← r.block acc
    if ← eat "return" then
      let t' ← peek
      let vs ← if blockEnd t' || t'.text == ";" then pure [] else r.exprs
      let _ ← eat ";"
      return (S.ret t.line vs :: acc).reverse
    let s ← r.statement
    r.block (s::acc)

def ifBranchesF (r : Readers) (l : Nat) (acc : List (E × List S)) : P S := do
    let p ← r.expr 1
    expect "then"
    let body ← r.block []
    let bs := (p,body)::acc
    if ← eat "elseif" then return ← r.ifBranches l bs
    let els ← if ← eat "else" then r.block [] else pure []
    close "end" "if" l
    return .cond bs.reverse els

def assignsF (r : Readers) (l : Nat) (acc : List E) (v : E) : P S := do
    if !v.assignable then return ← synFail "syntax error"
    if ← eat "," then return ← r.assigns l (v::acc) (← r.primary)
    expect "="
    return .set l (v::acc).reverse (← r.exprs)

def statementF (r : Readers) (k : Nat) : P S := do
    let t ← peek
    if ← eat "if" then return ← r.ifBranches t.line []
    if ← eat "do" then
      let ss ← r.block []
      close "end" "do" t.line
      return .block ss
    if ← eat "while" then
      let p ← r.expr 1
      expect "do"
      let ss ← r.block []
      close "end" "while" t.line
      return .loop p ss
    if ← eat "repeat" then
      let ss ← r.block []
      close "until" "repeat" t.line
      return .repeatLoop ss (← r.expr 1)
    if ← eat "break" then return .brk t.line
    if ← eat "local" then
      if ← eat "function" then
        let n ← name
        return .localFn n (← r.fnBody t.line false)
      let n ← name
      let ns ← namesTail k [n]
      let vs ← if ← eat "=" then r.exprs else pure []
      return .localVars ns vs
    if ← eat "function" then
      let n ← name
      let (e,withSelf) ← qualifiedName k (.var t.line n)
      return .set t.line [e] [← r.fnBody t.line withSelf]
    if ← eat "for" then
      let n ← name
      if ← eat "=" then
        let a ← r.expr 1
        expect ","
        let b ← r.expr 1
        let step ← if ← eat "," then do pure (some (← r.expr 1)) else pure none
        expect "do"
        let ss ← r.block []
        close "end" "for" t.line
        return .forNum t.line n a b step ss
      if (← peek).text != "," && (← peek).text != "in" then return ← synFail "'=' or 'in' expected"
      let ns ← namesTail k [n]
      expect "in"
      let vs ← r.exprs
      expect "do"
      let ss ← r.block []
      close "end" "for" t.line
      return .forIn t.line ns vs ss
    let v ← r.primary
    let s := (← peek).text
    if s == "=" || s == "," then return ← r.assigns t.line [] v
    if v.callLike then return .act v
    synFail "syntax error"

def readers : Nat → Readers
  | 0 => {
    expr := fun _ => synFail "expression too complex"
    moreBin := fun _ _ => synFail "expression too complex"
    atom := synFail "expression too complex"
    primary := synFail "expression too complex"
    suffixes := fun _ => synFail "expression too complex"
    callArgs := synFail "expression too complex"
    exprs := synFail "expression too complex"
    fields := fun _ _ => synFail "table too large"
    fnBody := fun _ _ => synFail "function too complex"
    block := fun _ => synFail "too many statements"
    ifBranches := fun _ _ => synFail "too many branches"
    assigns := fun _ _ _ => synFail "too many variables"
    statement := synFail "statement too complex"
  }
  | k+1 =>
    let r := readers k
    {
      expr := exprF r
      moreBin := moreBinF r
      atom := atomF r
      primary := primaryF r
      suffixes := suffixesF r
      callArgs := callArgsF r
      exprs := exprsF r
      fields := fieldsF r
      fnBody := fnBodyF r k
      block := blockF r
      ifBranches := ifBranchesF r
      assigns := assignsF r
      statement := statementF r k
    }

def parseTokens (ts : List Tok) : Except SynErr (List S) := do
  let (ss,left) ← ((readers (ts.length*8+40)).block []).run ts
  if let t::_ := left then
    if t.kind != .eof then throw ⟨t.line,"<eof> expected near " ++ near t⟩
  return ss

def parse (code : String) : Except SynErr (List S) := lex code >>= parseTokens

end Fblog.LuaSyntax
