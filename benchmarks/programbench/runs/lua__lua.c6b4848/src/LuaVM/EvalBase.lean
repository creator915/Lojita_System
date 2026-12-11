import LuaVM.Types
import LuaVM.BaseCore
namespace LuaVM.EvalBase
open LuaVM.Types

abbrev Apply := Val → List Val → String → M (List Val)

inductive Flow where
  | next
  | returned (vs : List Val)
  | tail (id : Nat) (args : List Val)
  | brk
  | jump (name : String)

-- The floor is the first possible cell index of a local in this activation.
-- Cells below the floor that are reachable by name are captured upvalues.
structure Engine where
  expr : Nat → Node → M (List Val)
  stmt : Nat → Node → M Flow
  callWith : Val → List Val → String → List String → M (List Val)

def Engine.applyV (e : Engine) : Apply := fun v vs hint => e.callWith v vs hint []

def first (vs : List Val) : Val := vs.headD .nil

def scalar (e : Engine) (floor : Nat) (n : Node) : M Val := do
  return first (← e.expr floor n)

def tickLimit : Nat := 1000000

def exhausted {α : Type} : M α := failLua "execution limit exceeded"

-- Restore only control registers. Heap mutations, writes and output (also
-- those made before a protected call failed) belong to the continuing VM.
def unwind {α : Type} (restore : VM → VM) (act : M α) : M α := fun s =>
  match act s with
  | .ok v t => .ok v (restore t)
  | .error f t => .error f (restore t)

structure Registers where
  locals : Env
  tbc : List (String × Nat)
  varargs : List Val
  source : String
  line : Nat
  frame : String
  frames : List String
  hint : String

def registers (s : VM) : Registers :=
  ⟨s.locals, s.tbc, s.varargs, s.source, s.line, s.frame, s.frames, s.callHint⟩

def Registers.restore (r : Registers) (s : VM) : VM :=
  {s with locals := r.locals, tbc := r.tbc, varargs := r.varargs, source := r.source, line := r.line,
          frame := r.frame, frames := r.frames, callHint := r.hint}

def holding {α : Type} (vs : List Val) (act : M α) : M α := fun s =>
  unwind (fun t => {t with heldVals := s.heldVals}) act {s with heldVals := vs ++ s.heldVals}

def activationRoots (s : VM) := {s with heldCells := s.locals.map Prod.snd ++ s.heldCells, heldVals := s.varargs ++ s.heldVals}

def restoreOuter (s t : VM) := {((registers s).restore t) with heldVals := s.heldVals, heldCells := s.heldCells}

def withRegisters {α : Type} (act : M α) : M α := fun s =>
  unwind (restoreOuter s) act (activationRoots s)

theorem restoreOnReturn {α : Type} (act : M α) (s t : VM) (v : α)
    (h : act (activationRoots s) = .ok v t) : withRegisters act s = .ok v (restoreOuter s t) := by
  simp only [withRegisters, unwind, h]

theorem restoreOnFault {α : Type} (act : M α) (s t : VM) (f : Fault)
    (h : act (activationRoots s) = .error f t) : withRegisters act s = .error f (restoreOuter s t) := by
  simp only [withRegisters, unwind, h]

def withScope {α : Type} (act : M α) : M α := do
  let env := (← get).locals
  unwind (fun s => {s with locals := env}) act

def atSourceLine {α : Type} (line : Nat) (act : M α) : M α := do
  let old := (← get).line
  modify fun s => {s with line}
  unwind (fun s => {s with line := old}) act

def lookupCell (env : Env) (name : String) : Option Nat :=
  (env.find? fun b => b.1 == name).map Prod.snd

def loadCell (i : Nat) : M Val := do return (← get).cells[i]?.getD .nil

def storeCell (i : Nat) (v : Val) : M Unit :=
  modify fun s => {s with cells := s.cells.setIfInBounds i v}

def varHint (floor : Nat) (name : String) : M String := do
  let k := match lookupCell (← get).locals name with
    | none => "global"
    | some i => if i < floor then "upvalue" else "local"
  return k ++ " '" ++ name ++ "'"

def bareNode : Node → Node
  | .atLine _ n => bareNode n
  | n => n

def nodeHint (floor : Nat) : Node → M String
  | .atLine _ n | .one n => nodeHint floor n
  | .var "!vararg.pack" | .var "!vararg.unpack" => pure ""
  | .var name => varHint floor name
  | .index obj k => pure <| match bareNode obj, bareNode k with
    | .var "_ENV", .str s => "global '" ++ s ++ "'"
    | _, .str s => "field '" ++ s ++ "'"
    | _, _ => "field '?'"
  | _ => pure ""

def envValue : M Val := do
  match lookupCell (← get).locals "_ENV" with
  | none => return .tab 0
  | some i => loadCell i

def ensureEnv : M Unit := do
  if (lookupCell (← get).locals "_ENV").isNone then bindLocal "_ENV" (.tab 0)

def bindNames : List String → List Val → M Unit
  | [], _ => pure ()
  | n :: ns, [] => do bindLocal n .nil; bindNames ns []
  | n :: ns, v :: vs => do bindLocal n v; bindNames ns vs

def metaTable (v : Val) : M Val := LuaVM.BaseCore.actualMeta v

def event (v : Val) (name : String) : M Val := do rawGet (← metaTable v) (.str name)

def typeName (v : Val) : M String := do
  match v with
  | .tab _ | .file _ =>
    if let .str n ← event v "__name" then return n
    if let .file _ := v then return "FILE*"
    return v.kind
  | _ => return v.kind

def hintSuffix (hint : String) := if hint.isEmpty then "" else " (" ++ hint ++ ")"

def badUse {α : Type} (action : String) (v : Val) (hint : String) : M α := do
  failLua ("attempt to " ++ action ++ " a " ++ (← typeName v) ++ " value" ++ hintSuffix hint)

def isFunction : Val → Bool
  | .fn _ | .native _ => true
  | _ => false

-- Inserting a __call receiver is the same operation at an ordinary
-- call and at a tail call. Keep the name of the original call site.
def callable (f : Val) (args : List Val) (hint : String) : M (Val × List Val) :=
  let rec go : Nat → Val → List Val → M (Val × List Val)
    | 0, _, _ => failLua "'__call' chain too long; possible loop"
    | k+1, v, vs => do
      if isFunction v then return (v,vs)
      let mm ← event v "__call"
      if mm.eqv .nil then return ← badUse "call" v hint
      go k mm (v :: vs)
  go 256 f args

def metaHint (ev : String) := "metamethod '" ++ (ev.drop 2).toString ++ "'"

def fileMember : Val → Val
  | .str name =>
    if ["read", "write", "seek", "setvbuf", "flush", "lines", "close"].contains name
    then .native ("file." ++ name) else .nil
  | _ => .nil

-- __index and __newindex can be chains of proxies, not just functions.
def getIndex (call : Apply) (obj key : Val) (hint : String) : M Val :=
  let rec walk : Nat → Val → String → M Val
    | 0, _, _ => failLua "'__index' chain too long; possible loop"
    | fuel+1, t, h => do
      if let .tab _ := t then
        let v ← rawGet t key
        if !(v.eqv .nil) then return v
      let mm ← event t "__index"
      if mm.eqv .nil then
        if let .tab _ := t then return .nil
        if let .str _ := t then
          if (← get).stringMeta.eqv .nil then
            let lib ← getGlobal "string"
            if let .tab _ := lib then return ← rawGet lib key
        return ← badUse "index" t h
      if isFunction mm then return first (← call mm [t,key] (metaHint "__index"))
      walk fuel mm ""
  walk 256 obj hint

def putRaw (t k v : Val) : M Unit := do
  match k with
  | .nil => failLua "table index is nil"
  | .nan _ => failLua "table index is NaN"
  | .float f =>
    if f.isNaN then failLua "table index is NaN"
    else rawSet t (match exactInt? f with | some i => .int i | none => k) v
  | _ => rawSet t k v

def setIndex (call : Apply) (obj key v : Val) (hint : String) : M Unit :=
  let rec walk : Nat → Val → String → M Unit
    | 0, _, _ => failLua "'__newindex' chain too long; possible loop"
    | fuel+1, t, h => do
      if let .tab _ := t then
        if !((← rawGet t key).eqv .nil) then return ← putRaw t key v
      let mm ← event t "__newindex"
      if mm.eqv .nil then
        if let .tab _ := t then return ← putRaw t key v
        return ← badUse "index" t h
      if isFunction mm then
        let _ ← call mm [t,key,v] (metaHint "__newindex")
        return ()
      walk fuel mm ""
  walk 256 obj hint

end LuaVM.EvalBase
