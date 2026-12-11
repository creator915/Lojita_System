import LuaVM.Types
import LuaVM.EvalBase
namespace LuaVM.EvalClose
open LuaVM.Types LuaVM.EvalBase

-- Active bindings are ordered newest first; indices into cells never change.
-- A scope records the next fresh cell index on entry. New bindings in that
-- scope form exactly the prefix above this watermark, even across calls.
def closeMethod (v : Val) : M Val := do
  if let .file _ := v then return .native "file.__close"
  event v "__close"

def bindClosing (name : String) (v : Val) : M Unit := do
  if v.truth then
    if (← closeMethod v).eqv .nil then
      return ← failLua ("variable '" ++ name ++ "' got a non-closable value")
  let i := (← get).cells.size
  bindLocal name v
  modify fun s => {s with tbc := (name,i) :: s.tbc}

def bindDecls : List String → List Val → M Unit
  | [], _ => pure ()
  | tagged :: ns, vs => do
    if tagged.startsWith "!close:" then
      bindClosing (tagged.drop 7).toString (first vs)
    else bindLocal tagged (first vs)
    bindDecls ns vs.tail

def closeCell (call : Apply) (i : Nat) (err : Val) : M Unit := do
  let v ← loadCell i
  if v.truth then
    -- The current metamethod is looked up at exit, not cached at declaration.
    let _ ← call (← closeMethod v) [v,err] (metaHint "__close")
    return ()

-- Keep the full fault (including traceback), but pass only its Lua object
-- to each closer. A failing closer replaces the pending error; older
-- closers still run. Pop each binding before invoking user code.
def drain {α : Type} (call : Apply) (bindings : List (String × Nat))
    (exit : Except Fault α) : M α :=
  match bindings with
  | [] => match exit with
    | .ok a => pure a
    | .error f => throw f
  | (_,i) :: more => fun s =>
    let err := match exit with | .error (.lua v _) => v | _ => .nil
    match closeCell call i err {s with tbc := s.tbc.tail} with
    | .ok _ t => drain call more exit t
    | .error f@(.lua _ _) t => drain call more (.error f) t
    | .error f t => .error f t

def exitSince {α : Type} (call : Apply) (floor : Nat) (exit : Except Fault α) : M α := do
  let bindings := (← get).tbc.takeWhile (fun p => p.2 >= floor)
  drain call bindings exit

def inScope {α : Type} (call : Apply) (act : M α) : M α := do
  let s ← get
  let env := s.locals
  let saved := s.tbc
  let floor := s.cells.size
  unwind (fun t => {t with locals := env, tbc := saved}) fun b =>
    match act b with
    | .ok a t => exitSince call floor (.ok a) t
    | .error f@(.lua _ _) t => exitSince call floor (.error f) t
    | .error f t => .error f t

-- A same-block goto may leave only *some* active declarations. The oldest
-- discarded local gives the watermark; an older homonym is a distinct cell.
def dropLocals (call : Apply) (env : Env) (n : Nat) : M Unit := do
  if n > 0 then
    if let some (_,floor) := env[n-1]? then
      let _ ← exitSince call floor (.ok ())
      modify fun s => {s with locals := env.drop n}

end LuaVM.EvalClose
