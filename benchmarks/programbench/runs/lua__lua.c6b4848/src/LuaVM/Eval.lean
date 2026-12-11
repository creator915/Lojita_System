import LuaVM.Types
import LuaVM.Trace
import LuaVM.EvalBase
import LuaVM.EvalExpr
import LuaVM.EvalStmt
namespace LuaVM.Eval
open LuaVM.Types LuaVM.EvalBase

def closureFrame (i : Nat) (c : Closure) (hint : String) : M String := do
  if c.chunk then return "in main chunk"
  let gs := (← getTab (.tab 0)).entries
  if let some (.str name, _) := gs.find? (fun p => p.2.eqv (.fn i)) then
    return "in function '" ++ name ++ "'"
  if !hint.isEmpty then return "in " ++ hint
  return "in function <" ++ c.source ++ ":" ++ toString c.line ++ ">"

def activate (i : Nat) (args : List Val) (hint : String) (frames : List String) : M (Nat × Node) := do
  let some c := (← get).funcs[i]? | return ← failLua "invalid function reference"
  let frame ← closureFrame i c hint
  let rest := if c.chunk || c.variadic then args.drop c.params.length else []
  modify fun s => {s with locals := c.env, tbc := [], source := c.source, line := c.line, frame, frames,
                          varargs := rest, callHint := ""}
  -- Loaded chunks can arrive without a pre-allocated _ENV cell. Allocate it
  -- once per closure, not once per call: writes to this upvalue can outlive
  -- the activation.
  if (lookupCell c.env "_ENV").isNone then
    ensureEnv
    modify fun s => {s with funcs := s.funcs.setIfInBounds i {c with env := s.locals}}
  let floor := (← get).cells.size
  bindNames c.params args
  return (floor,c.body)

def finish : Flow → M (List Val)
  | .next => pure []
  | .returned vs => pure vs
  | .brk => failLua "break outside loop"
  | .jump label => failLua ("no visible label '" ++ label ++ "' for <goto>")
  | .tail _ _ => failLua "unresolved tail call"

-- Tail calls replace the current activation instead of using expression
-- nesting fuel. Neither its local names nor its stack entry remain visible.
def closureLoop (e : Engine) (outer : List String) (tail : Bool)
    (i : Nat) (args : List Val) (hint : String) : M (List Val) :=
  let rec go : Nat → Bool → Nat → List Val → String → M (List Val)
    | 0, _, _, _, _ => exhausted
    | k+1, isTail, id, vs, name => do
      let stack := if isTail then "(...tail calls...)" :: outer else outer
      let (floor, body) ← activate id vs name stack
      let hook := fun f args => e.applyV f args "hook '?'"
      modify fun s => {s with hookLast := none}
      LuaVM.Trace.event hook (if isTail then "tail call" else "call")
      match ← LuaVM.EvalStmt.inner e floor body with
      | .tail next actual => go k true next actual ""
      | r => do
        LuaVM.Trace.event hook "return"
        finish r
  go tickLimit tail i args hint

def nativeFrame (name hint : String) :=
  if !hint.isEmpty then "[C]: in " ++ hint
  else "[C]: in function '" ++ name ++ "'"

-- A C-to-C callback has no Lua source position of its own. Insert its C
-- caller(s) before the Lua call site, unless a deeper callback already did.
def addCFrames (via site trace : List String) : List String :=
  let n := trace.length - site.length
  if via.isEmpty || trace.drop n != site then trace else
    let pre := trace.take n
    if pre.length > via.length && pre.drop (pre.length - via.length) == via then trace
    else pre ++ via ++ site

-- Resolution itself may fail (e.g. pcall(false)), before a callee frame
-- exists. The protecting C frames still belong to that traceback.
def resolving {α : Type} (via : List String) (act : M α) : M α := fun s =>
  if via.isEmpty then act s else
    match act s with
    | .error (.lua v tr) t => .error (.lua v (addCFrames via (whereAt s :: s.frames) tr)) t
    | r => r

def callNative (native : Native) (e : Engine) (name : String) (args : List Val)
    (hint : String) (via : List String) : M (List Val) := withRegisters do
  let s ← get
  let site := whereAt s :: s.frames
  modify fun t => {t with callHint := hint}
  let cstack := nativeFrame name hint :: via
  let callback := fun v vs => e.callWith v vs "" cstack
  let hook := fun f actual => e.applyV f actual "hook '?'"
  let action : M (List Val) := do
    let visible := !name.startsWith "(chunk." && !name.startsWith "(base.co."
    if visible then LuaVM.Trace.event hook "call"
    let r ← native callback name args
    if visible then LuaVM.Trace.event hook "return"
    return r
  fun t => match action t with
    | .error (.lua v tr) u =>
      let tr := if tr == site && !name.startsWith "(chunk." then nativeFrame name hint :: tr else tr
      .error (.lua v (addCFrames via site tr)) u
    | r => r

def callStep (native : Native) (e : Engine) (f : Val) (args : List Val)
    (hint : String) (via : List String) : M (List Val) := do
  let (v,vs) ← holding (f::args) (resolving via (callable f args hint))
  match v with
  | .native n => holding vs (callNative native e n vs hint via)
  | .fn i => withRegisters do
    let s ← get
    holding (v::vs) (closureLoop e (via ++ (whereAt s :: s.frames)) false i vs hint)
  | _ => badUse "call" v hint

def engine (native : Native) : Nat → Engine
  | 0 =>
    { expr := fun _ _ => failLua "stack overflow", stmt := fun _ _ => failLua "stack overflow",
      callWith := fun _ _ _ via => resolving via (failLua "stack overflow") }
  | depth+1 =>
    let lower := engine native depth
    { expr := LuaVM.EvalExpr.exprStep lower, stmt := LuaVM.EvalStmt.stmtStep lower,
      callWith := callStep native lower }

def maxDepth : Nat := 768

def invoke (native : Native) : Invoke :=
  let e := engine native maxDepth
  fun fn vs => e.applyV fn vs ""

def run (native : Native) (body : Node) : M (List Val) := withRegisters do
  let e := engine native maxDepth
  -- A new top chunk has its own locals, while its arguments, source and
  -- any explicitly supplied environment come from the caller.
  let env := (lookupCell (← get).locals "_ENV").toList.map fun i => ("_ENV",i)
  modify fun s => {s with locals := env, tbc := [], frame := "in main chunk", line := 1, callHint := ""}
  ensureEnv
  match ← LuaVM.EvalStmt.inner e (← get).cells.size body with
  | .tail i vs => closureLoop e (← get).frames true i vs ""
  | r => finish r

end LuaVM.Eval
