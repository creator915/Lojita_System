import LuaVM.Types
import LuaVM.Number
import LuaVM.EvalBase
import LuaVM.EvalOps
namespace LuaVM.EvalExpr
open LuaVM.Types LuaVM.EvalBase

-- Only the final, unparenthesized expression supplies more than one value.
def exprList (e : Engine) (floor : Nat) (nodes : List Node) : M (List Val) :=
  let rec go (ns : List Node) (acc : List Val) : M (List Val) := do
    match ns with
    | [] => return acc.reverse
    | [n] => return acc.reverse ++ (← holding acc (e.expr floor n))
    | n :: more => go more ((← holding acc (scalar e floor n)) :: acc)
  go nodes []

structure PendingCall where
  fn : Val
  args : List Val
  hint : String

def prepCall (e : Engine) (floor : Nat) (fn : Node) (args : List Node) : M PendingCall := do
  let f ← scalar e floor fn
  let hint ← nodeHint floor fn
  return ⟨f, ← holding [f] (exprList e floor args), hint⟩

def prepMethod (e : Engine) (floor : Nat) (obj : Node) (name : String) (args : List Node) :
    M PendingCall := do
  let self ← scalar e floor obj
  let f ← getIndex e.applyV self (.str name) (← nodeHint floor obj)
  return ⟨f, self :: (← holding [self,f] (exprList e floor args)), "method '" ++ name ++ "'"⟩

def dispatch (e : Engine) (p : PendingCall) := e.applyV p.fn p.args p.hint

def returnCall (e : Engine) (p : PendingCall) : M Flow := do
  let (f,vs) ← callable p.fn p.args p.hint
  match f with
  | .fn i =>
    if (← get).tbc.isEmpty then return .tail i vs
    return .returned (← e.applyV f vs p.hint)
  | _ => return .returned (← e.applyV f vs p.hint)

def returnOne (e : Engine) (floor : Nat) : Node → M Flow
  | .atLine l n => atSourceLine l (returnOne e floor n)
  | .call fn args => do returnCall e (← prepCall e floor fn args)
  | .method obj name args => do returnCall e (← prepMethod e floor obj name args)
  | n => do return .returned (← e.expr floor n)

def enumerateVals (vs : List Val) : List (Val × Val) :=
  let rec go (xs : List Val) (i : Nat) (acc : List (Val × Val)) : List (Val × Val) :=
    match xs with
    | [] => acc.reverse
    | v :: more => go more (i+1) (if v.eqv .nil then acc else (.int i, v) :: acc)
  go vs 1 []

def writeSeq (t : Val) (vs : List Val) (i : Nat) : M Unit := do
  match vs with
  | [] => pure ()
  | v :: more => rawSet t (.int i) v; writeSeq t more (i+1)

def tableExpr (e : Engine) (floor : Nat) (fs : List (Option Node × Node)) : M Val := do
  let t ← allocTab
  if fs.all (·.1.isNone) then
    let vs ← exprList e floor (fs.map Prod.snd)
    setTab t { entries := enumerateVals vs, arrayLimit := vs.length }
  else
    -- Pending list fields are committed in batches. A record field evaluates
    -- its key and its value immediately; it never expands its last value.
    let rec put (fields : List (Option Node × Node)) (base : Nat) (rev : List Val) : M Unit := do
      match fields with
      | [] => writeSeq t rev.reverse base
      | (some k, v) :: more =>
        let key ← scalar e floor k
        putRaw t key (← holding (key::rev) (scalar e floor v))
        put more base rev
      | [(none, v)] => writeSeq t (rev.reverse ++ (← e.expr floor v)) base
      | (none, v) :: more =>
        let batch := (← holding rev (scalar e floor v)) :: rev
        if batch.length == 50 then
          writeSeq t batch.reverse base
          put more (base+50) []
        else put more base batch
    holding [t] (put fs 1 [])
  return t

def exprStep (e : Engine) (floor : Nat) : Node → M (List Val)
  | .atLine l x => atSourceLine l (e.expr floor x)
  | .nilLit => pure [.nil]
  | .boolLit b => pure [.bool b]
  | .num txt => do
    if txt.startsWith "!bits:" then
      if let some u := (txt.drop 6).toString.toNat? then return [Val.fromBits u.toUInt64]
    match LuaVM.Number.parse txt with
    | some v => return [v]
    | none => failLua ("malformed number near '" ++ txt ++ "'")
  | .str s => pure [.str s]
  | .var "!vararg.pack" => pure [.native "(chunk.pack)"]
  | .var "!vararg.unpack" => pure [.native "(chunk.unpackVar)"]
  | .var name => do
    if let some i := lookupCell (← get).locals name then return [← loadCell i]
    return [← getIndex e.applyV (← envValue) (.str name) (← varHint floor "_ENV")]
  | .dots => do return (← get).varargs
  | .one x => do return [← scalar e floor x]
  | .unary op x => do
    let a ← scalar e floor x
    return [← LuaVM.EvalOps.unary e.applyV op a (← nodeHint floor x)]
  | .binary op x y => do
    let a ← scalar e floor x
    if op == "and" then
      if a.truth then return [← scalar e floor y] else return [a]
    if op == "or" then
      if a.truth then return [a] else return [← scalar e floor y]
    let b ← holding [a] (scalar e floor y)
    return [← LuaVM.EvalOps.binary e.applyV op a b (← nodeHint floor x) (← nodeHint floor y)]
  | .index x k => do
    let t ← scalar e floor x
    let key ← holding [t] (scalar e floor k)
    return [← getIndex e.applyV t key (← nodeHint floor x)]
  | .call fn args => do dispatch e (← prepCall e floor fn args)
  | .method obj k args => do dispatch e (← prepMethod e floor obj k args)
  | .table fields => do return [← tableExpr e floor fields]
  | .func ps va body => do
    let s ← get
    return [← makeFn { params := ps, variadic := va, body, env := s.locals,
                       source := s.source, line := s.line }]
  | _ => failLua "unexpected statement in expression"

inductive Ref where
  | cell (i : Nat)
  | key (table index : Val) (hint : String)

def address (e : Engine) (floor : Nat) : Node → M Ref
  | .atLine l x => atSourceLine l (address e floor x)
  | .var n => do
    if let some i := lookupCell (← get).locals n then return .cell i
    return .key (← envValue) (.str n) (← varHint floor "_ENV")
  | .index obj k => do
    let t ← scalar e floor obj
    let v ← scalar e floor k
    return .key t v (← nodeHint floor obj)
  | _ => failLua "invalid assignment target"

def storeRef (call : Apply) (r : Ref) (v : Val) : M Unit :=
  match r with
  | .cell i => storeCell i v
  | .key t k hint => setIndex call t k v hint

def pairRefs (rs : List Ref) (vs : List Val) (acc : List (Ref × Val)) : List (Ref × Val) :=
  match rs with
  | [] => acc
  | r :: more => pairRefs more vs.tail ((r,first vs) :: acc)

def assign (e : Engine) (floor : Nat) (lhs rhs : List Node) : M Unit := do
  -- Freeze addresses (including the _ENV of globals) before evaluating RHS.
  let refs ← lhs.mapM (address e floor)
  let vals ← exprList e floor rhs
  (pairRefs refs vals []).forM fun (r,v) => storeRef e.applyV r v

end LuaVM.EvalExpr
