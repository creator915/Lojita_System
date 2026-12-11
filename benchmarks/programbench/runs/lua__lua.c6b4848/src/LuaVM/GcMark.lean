import LuaVM.Types
import LuaVM.BaseCore
namespace LuaVM.GcMark

open LuaVM.Types

def raw (s : VM) (obj key : Val) : Val :=
  match obj with
  | .tab i => (((s.tables[i]?.getD {}).entries.find? fun p => p.1.eqv key).map Prod.snd).getD .nil
  | _ => .nil

structure WeakMode where
  keys : Bool := false
  vals : Bool := false

def mode (s : VM) (t : Table) : WeakMode :=
  match raw s t.metatab (.str "__mode") with
  | .str str =>
    let cs := str.toList.takeWhile (fun c => c.toNat != 0)
    ⟨cs.contains 'k', cs.contains 'v'⟩
  | _ => {}

-- No recursion through heap pointers on Lean's stack. A discovered identity
-- is marked on enqueue, so each table, closure, or wrapped thread is scanned
-- at most once. Strings and bare native functions are atomic Lua values.
structure Marks where
  tables : Array Bool
  funcs : Array Bool
  files : Array Bool
  wrappers : Array Bool
  work : List Val := []
  weakTabs : List (Nat × WeakMode) := []
  blocked : List (Val × Val) := []
  complete : Bool := true

def emptyMarks (s : VM) : Marks := {
  tables := Array.replicate s.tables.size false
  funcs := Array.replicate s.funcs.size false
  files := Array.replicate s.handles.size false
  wrappers := Array.replicate s.tables.size false
}

def wrapperId? (name : String) : Option Nat :=
  if name.startsWith "@base.wrap:" then (name.drop 11).toString.toNat? else none

-- An out-of-model identity is retained rather than guessing that it is dead.
def live (m : Marks) : Val → Bool
  | .tab i => m.tables[i]?.getD true
  | .thread 0 => true
  | .thread i => m.tables[i]?.getD true
  | .fn i => m.funcs[i]?.getD true
  | .file i => m.files[i]?.getD true
  | .native n => match wrapperId? n with | some i => m.wrappers[i]?.getD true | none => true
  | _ => true

def shade (m : Marks) (v : Val) : Marks :=
  if live m v then m else
    match v with
    | .tab i | .thread i => {m with tables := m.tables.setIfInBounds i true, work := .tab i :: m.work}
    | .fn i => {m with funcs := m.funcs.setIfInBounds i true, work := v::m.work}
    | .file i => {m with files := m.files.setIfInBounds i true, work := v::m.work}
    | .native n => match wrapperId? n with
      | some i => {m with wrappers := m.wrappers.setIfInBounds i true, work := v::m.work}
      | none => m
    | _ => m

def shadeCell (s : VM) (m : Marks) (i : Nat) : Marks :=
  shade m (s.cells[i]?.getD .nil)

def scanEntries (w : WeakMode) (m : Marks) (entries : List (Val × Val)) : Marks :=
  entries.foldl (fun acc (k,v) =>
    if !w.keys then
      let a := shade acc k
      if w.vals then a else shade a v
    else if w.vals || live acc v then acc
    else if live acc k then shade acc v
    else {acc with blocked := (k,v) :: acc.blocked}) m

def scan (s : VM) (priv : Val) (m : Marks) : Val → Marks
  | .tab i =>
    let t := s.tables[i]?.getD {}
    let base := shade m t.metatab
    if t.metatab.eqv LuaVM.BaseCore.nextHistoryMarker then base else
      let w := mode s t
      let b := if w.keys || w.vals then {base with weakTabs := (i,w)::base.weakTabs} else base
      scanEntries w b t.entries
  | .fn i =>
    match s.funcs[i]? with
    | some f => f.env.foldl (fun a p => shadeCell s a p.2) m
    | none => m
  | .native n =>
    match wrapperId? n with
    | some i => match raw s priv (.str ("wrap:cell:" ++ toString i)) with
      | .int cell => shadeCell s m cell.toNat
      | _ => shade m (.thread i)
    | none => m
  | _ => m

def budget (s : VM) : Nat := 2*s.tables.size + s.funcs.size + s.handles.size + 1

def drain (s : VM) (priv : Val) : Nat → Marks → Marks
  | 0, m => {m with complete := m.complete && m.work.isEmpty}
  | fuel+1, m => match m.work with
    | [] => m
    | v::vs => drain s priv fuel (scan s priv {m with work := vs} v)

-- Ephemeron values become strong only after their keys have independent
-- support. Reconsider *unresolved* pairs until no new identity was shaded.
def converge (s : VM) (priv : Val) : Nat → Marks → Marks
  | 0, m => {m with complete := false}
  | fuel+1, m =>
    let a := drain s priv (budget s) m
    if !a.complete then a else
      let b := a.blocked.foldl (fun acc (k,v) =>
        if live acc v then acc
        else if live acc k then shade acc v
        else {acc with blocked := (k,v)::acc.blocked}) {a with blocked := []}
      if b.work.isEmpty then b else converge s priv fuel b

def roots (s : VM) (priv : Val) : Marks := Id.run do
  let mut m := emptyMarks s
  for v in [Val.tab 0, priv, s.packageTable, s.loadedTable, s.preloadTable,
      s.stringMeta, s.input, s.output] do
    m := shade m v
  for p in s.locals do m := shadeCell s m p.2
  for i in s.heldCells do m := shadeCell s m i
  for v in s.heldVals do m := shade m v
  for v in s.varargs do m := shade m v
  -- Synthetic, unforgeable metatable tags denote host-owned helper state.
  -- Do not infer privacy from a Lua-visible field name or from ordinary keys.
  for i in [:s.tables.size] do
    if let .native _ := (s.tables[i]?.getD {}).metatab then m := shade m (.tab i)
  return m

def firstMark (s : VM) (priv : Val) : Marks :=
  converge s priv (budget s + 1) (roots s priv)

-- Only reachable weak tables are edited. Never recycle an identity or touch
-- cells, closures, file handles, strong entries, or unexamined tables.
def sweep (m : Marks) (clearKeys : Bool) (tables : Array Table) : Array Table :=
  m.weakTabs.foldl (fun ts (i,w) =>
    if !w.vals && !clearKeys then ts else
      let t := ts[i]?.getD {}
      let entries := t.entries.filter fun (k,v) =>
        (!clearKeys || !w.keys || live m k) && (!w.vals || live m v)
      ts.setIfInBounds i {t with entries}) tables

end LuaVM.GcMark
