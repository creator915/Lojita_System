import LuaVM.Types
import LuaVM.Trace
import LuaVM.EvalBase
import LuaVM.EvalClose
import LuaVM.EvalOps
import LuaVM.EvalExpr
namespace LuaVM.EvalStmt
open LuaVM.Types LuaVM.EvalBase LuaVM.EvalOps LuaVM.EvalExpr

def isSkip (n : Node) : Bool :=
  match bareNode n with
  | .label _ | .block [] => true
  | _ => false

def declCount (n : Node) : Nat :=
  match bareNode n with
  | .localBind names _ => names.length
  | .localFun _ _ => 1
  | _ => 0

-- Resolve only the labels of this lexical block. Escaping jumps bubble up.
-- Declarations preceding a backward target keep their cells; later locals
-- go out of scope and acquire fresh cells when the declarations run again.
def target (name : String) (endOutside : Bool) (nodes : List Node) (depth : Nat) :
    Option (Nat × List Node) :=
  match nodes with
  | [] => none
  | n :: more =>
    match bareNode n with
    | .label key =>
      if key == name then
        some (if endOutside && more.all isSkip then 0 else depth, more)
      else target name endOutside more depth
    | _ => target name endOutside more (depth + declCount n)

def sequence (e : Engine) (floor : Nat) (nodes : List Node) (endOutside : Bool) : M Flow := do
  let start := (← get).locals.length
  let rec walk : Nat → List Node → M Flow
    | _, [] => pure .next
    | 0, _ :: _ => exhausted
    | k+1, n :: more => do
      match ← e.stmt floor n with
      | .next => walk k more
      | .jump name =>
        let some (depth, pc) := target name endOutside nodes 0 | return .jump name
        let want := start + depth
        let env := (← get).locals
        if want > env.length then return ← failLua ("<goto " ++ name ++ "> jumps into the scope of a local")
        LuaVM.EvalClose.dropLocals e.applyV env (env.length - want)
        walk k pc
      | r => return r
  walk tickLimit nodes

def bodyAt (e : Engine) (floor : Nat) (endOutside : Bool) : Node → M Flow
  | .atLine l n => atSourceLine l (bodyAt e floor endOutside n)
  | .block ss => sequence e floor ss endOutside
  | n => e.stmt floor n

def inner (e : Engine) (floor : Nat) (n : Node) : M Flow :=
  LuaVM.EvalClose.inScope e.applyV (bodyAt e floor true n)

def branch (e : Engine) (floor : Nat) (otherwise : Node) : List (Node × Node) → M Flow
  | [] => inner e floor otherwise
  | (test, body) :: more => do
    if (← scalar e floor test).truth then inner e floor body else branch e floor otherwise more

def iterate {S : Type} (start : S) (step : S → M (Sum Flow S)) : M Flow :=
  let rec go : Nat → S → M Flow
    | 0, _ => exhausted
    | k+1, s => do
      match ← step s with
      | .inl r => return r
      | .inr t => go k t
  go tickLimit start

def again {S : Type} (s : S) : Flow → Sum Flow S
  | .next => .inr s
  | .brk => .inl .next
  | r => .inl r

def whileLoop (e : Engine) (floor : Nat) (test body : Node) : M Flow :=
  iterate () fun _ => do
    if !(← scalar e floor test).truth then return .inl .next
    return again () (← inner e floor body)

def repeatLoop (e : Engine) (floor : Nat) (body test : Node) : M Flow :=
  iterate () fun _ => LuaVM.EvalClose.inScope e.applyV do
    match ← bodyAt e floor false body with
    | .next =>
      if (← scalar e floor test).truth then return .inl .next
      return .inr ()
    | r => return again () r

def forNumber (part : String) (v : Val) : M Val := do
  if let some n := numeric? v then return n
  failLua ("bad 'for' " ++ part ++ " (number expected, got " ++ (← typeName v) ++ ")")

def numericFor (e : Engine) (floor : Nat) (name : String) (lo hi step body : Node) : M Flow := do
  let av ← scalar e floor lo
  let bv ← scalar e floor hi
  let sv ← scalar e floor step
  let once := fun v => LuaVM.EvalClose.inScope e.applyV do
    bindLocal name v
    bodyAt e floor true body
  if let .int a := av then
    if let .int d := sv then
      if d == 0 then return ← failLua "'for' step is zero"
      let limit ← forNumber "limit" bv
      return ← iterate a fun i => do
        if i < -9223372036854775808 || i > 9223372036854775807 then return .inl .next
        let ok := if d > 0 then numLE (.int i) limit else numLE limit (.int i)
        if !ok then return .inl .next
        return again (i+d) (← once (.int i))
  let a := asFloat (← forNumber "initial value" av)
  let b := asFloat (← forNumber "limit" bv)
  let d := asFloat (← forNumber "step" sv)
  if d == 0 then return ← failLua "'for' step is zero"
  iterate a fun i => do
    let ok := if d > 0 then decide (i ≤ b) else decide (b ≤ i)
    if !ok then return .inl .next
    return again (i+d) (← once (.float i))

def genericFor (e : Engine) (floor : Nat) (names : List String) (xs : List Node) (body : Node) : M Flow := do
  let init ← exprList e floor xs
  let f := first init
  let state := init[1]?.getD .nil
  LuaVM.EvalClose.inScope e.applyV do
    LuaVM.EvalClose.bindClosing "(for state)" (init[3]?.getD .nil)
    iterate (init[2]?.getD .nil) fun ctrl => do
      let vs ← e.applyV f [state, ctrl] "for iterator 'for iterator'"
      let next := first vs
      if next.eqv .nil then return .inl .next
      let r ← LuaVM.EvalClose.inScope e.applyV do
        bindNames names vs
        bodyAt e floor true body
      return again next r

def stmtStep (e : Engine) (floor : Nat) : Node → M Flow
  | .atLine l n => atSourceLine l do
    LuaVM.Trace.pulse (fun f vs => e.applyV f vs "hook '?'") l
    e.stmt floor n
  | .block ss => LuaVM.EvalClose.inScope e.applyV (sequence e floor ss true)
  | .assign lhs rhs => do
    assign e floor lhs rhs
    return .next
  | .localBind names rhs => do
    LuaVM.EvalClose.bindDecls names (← exprList e floor rhs)
    return .next
  | .localFun name f => do
    let i := (← get).cells.size
    bindLocal name .nil
    storeCell i (← scalar e floor f)
    return .next
  | .ret [n] => returnOne e floor n
  | .ret ns => do return .returned (← exprList e floor ns)
  | .breakDo => pure .brk
  | .label _ => pure .next
  | .jump name => pure (.jump name)
  | .ite bs o => branch e floor o bs
  | .whileDo t b => whileLoop e floor t b
  | .repeatDo b t => repeatLoop e floor b t
  | .forNum n a b d body => numericFor e floor n a b d body
  | .forIn ns xs body => genericFor e floor ns xs body
  | n => do
    let _ ← e.expr floor n
    return .next

end LuaVM.EvalStmt
