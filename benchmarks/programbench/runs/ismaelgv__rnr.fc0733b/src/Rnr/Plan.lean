import Rnr.Types
import Rnr.Util
import Std.Data.HashSet
import Std.Data.HashMap
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Rnr.Plan

open LojitaCtx.Posix LojitaCtx.Oracle Rnr.Types Rnr.Util

-- Rust Path equality removes redundant delimiters and interior "." components,
-- but leading "." and every ".." are significant. Raw spellings go to the dump.
def comps (p : String) : List String :=
  let xs := (p.splitOn "/").filter (fun s => s != "" && s != ".")
  if p.startsWith "/" then "/" :: xs
  else if p == "." || p.startsWith "./" then "." :: xs else xs

def key (p : String) : String := match comps p with
  | "/" :: xs => "/" ++ String.intercalate "/" xs
  | xs => String.intercalate "/" xs

def splitName (p : String) : Option (String × String) := do
  let rev := (p.splitOn "/").reverse.dropWhile (fun w => w == "." || w == "")
  let name :: r := rev | none
  if name == ".." then none else
    let par := (r.dropWhile (fun w => w == "." || w == "")).reverse
    let parent := if !par.isEmpty then String.intercalate "/" par
      else if p.startsWith "/" then "/" else if p.startsWith "./" then "." else ""
    return (parent, name)

def joined (dir file : String) : String :=
  if file.startsWith "/" || dir.isEmpty then file else
  if dir == "/" then dir ++ file else dir ++ "/" ++ file

structure Move where
  op : Op
  src : String
  dst : String
  depth : Nat
  rank : List (Nat × String)
  deriving Inhabited

def toMove (f : String → String) (p : String) : Option Move := do
  let (parent, name) ← splitName p
  let other := f name
  if other == name then none else
    let q := joined parent other
    let pk := key p
    let qk := key q
    if pk == qk then none else
      let cp := comps p
      let order := cp.map fun w => (if w == "/" then 0 else if w == "." then 1 else if w == ".." then 2 else 3, w)
      return ⟨⟨p, q⟩, pk, qk, cp.length, order⟩

def rankLE : List (Nat × String) → List (Nat × String) → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs =>
    if a.1 != b.1 then a.1 < b.1 else if a.2 != b.2 then a.2 < b.2 else rankLE as bs

def compareSource (a b : Move) : Bool := rankLE a.rank b.rank

def uniqueSources (ms : List Move) : List Move := Id.run do
  let mut last : Option String := none
  let mut acc := []
  for m in ms.mergeSort compareSource do
    if last != some m.src then
      acc := m :: acc
      last := some m.src
  return acc.reverse

def collision (color : Bool) (ms : List Move) : Option String := Id.run do
  let mut first : Std.HashMap String Op := {}
  let mut pairs := ""
  for m in ms do
    if let some old := first[m.dst]? then
      let pair := "\n" ++ old.source ++ "->" ++ old.target ++ "\n" ++ m.op.source ++ "->" ++ m.op.target ++ "\n"
      pairs := pairs ++ ink color "31" pair
    else
      first := first.insert m.dst m.op
  return if pairs.isEmpty then none else some (errorText color "Files will have the same name\n" pairs)

def srcKeys (ms : List Move) : Std.HashSet String :=
  ms.foldl (fun s m => s.insert m.src) {}

def occupied (color : Bool) (keys : Std.HashSet String) : List Move → FreeSys CoreCaps (Option String)
  | [] => pure none
  | m :: rest => do
    if !keys.contains m.dst && (← pathExists m.op.target false) then
      return some (errorText color "Conflict with existing path " (m.op.source ++ " -> " ++ m.op.target))
    occupied color keys rest

-- Topological order: vacate a destination before moving another entry into it;
-- give deeper sources priority so moving a directory never hides its children.
def scheduleAux (color : Bool) : Nat → List Move → List Op → Except String (List Op)
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error (errorText color "Cannot solve sorting problem." "")
  | n + 1, ms, acc =>
    let keys := srcKeys ms
    match ms.find? (fun m => !keys.contains m.dst) with
    | none => .error (errorText color "Cannot solve sorting problem." "")
    | some first =>
      let (ready, waiting) := ms.partition fun m => m.depth == first.depth && !keys.contains m.dst
      scheduleAux color n waiting (ready.foldl (fun a m => m.op :: a) acc)

def schedule (color : Bool) (ms : List Move) : Except String (List Op) :=
  scheduleAux color ms.length (ms.mergeSort fun a b => a.depth >= b.depth) []

def build (color : Bool) (f : String → String) (paths : List String) : FreeSys CoreCaps (Except String (List Op)) := do
  let ms := uniqueSources (paths.filterMap (toMove f))
  if let some e := collision color ms then return .error e
  if let some e ← occupied color (srcKeys ms) ms then return .error e
  return schedule color ms

def swap (o : Op) : Op := ⟨o.target, o.source⟩

def undo (ops : List Op) : List Op := ops.reverse.map swap

theorem undo_involutive (ops : List Op) : undo (undo ops) = ops := by
  have hs : swap ∘ swap = id := funext fun ⟨_, _⟩ => rfl
  simp [undo, ← List.map_reverse, List.map_map, hs]

end Rnr.Plan
