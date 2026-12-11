import Std.Data.TreeMap.Basic
import LuaVM.Types
import LuaVM.MathTableArgs
namespace LuaVM.MathTableAccess

open LuaVM.Types LuaVM.MathTableArgs

def keyInt? : Val → Option Int
  | .int n => some n
  | .float x => exactInt? x
  | _ => none

abbrev Indices := Std.TreeMap Int Val

def indices (xs : List (Val × Val)) : Indices :=
  xs.foldl (fun m (k,v) =>
    match keyInt? k with
    | some n => if m.contains n then m else m.insert n v
    | none => m) {}

def prefixSize (tbl : Table) : Nat :=
  let m := indices tbl.entries
  let rec count : Nat → Nat → Nat
    | 0, n => n
    | left+1, n => if m.contains (Int.ofNat (n+1)) then count left (n+1) else n
  count tbl.entries.length 0

def actualTable : Val → Bool | .tab _ => true | _ => false
def actualFn : Val → Bool | .fn _ | .native _ => true | _ => false

-- Only the operations a particular library function will use need to
-- exist. Real tables always qualify, independent of their metatables.
def checkLike (c : Call) (i : Nat) (rd wr sized : Bool) : M Val := do
  let t := c.arg i
  if actualTable t then return t
  let mt ← metaOf t
  if !mt.eqv .nil then
    let has := fun k => do return !(← rawGet mt (.str k)).eqv .nil
    if (!rd || (← has "__index")) && (!wr || (← has "__newindex")) &&
       (!sized || (← has "__len")) then return t
  c.typeErr i "table"

def lookup (c : Call) (invoke : Invoke) (k : Val) : Nat → Val → M Val
  | 0, _ => c.err "'__index' chain too long; possible loop"
  | n+1, t => do
    if actualTable t then
      let v ← rawGet t k
      if !v.eqv .nil then return v
    let f ← metaField t "__index"
    if f.eqv .nil then
      if actualTable t then return .nil
      else c.err ("attempt to index a " ++ (← typeName t) ++ " value")
    else if actualFn f then firstResult invoke f [t,k]
    else lookup c invoke k n f

def readAt (c : Call) (invoke : Invoke) (t : Val) (i : Int) : M Val :=
  lookup c invoke (.int i) 2000 t

def assign (c : Call) (invoke : Invoke) (k v : Val) : Nat → Val → M Unit
  | 0, _ => c.err "'__newindex' chain too long; possible loop"
  | n+1, t => do
    if actualTable t then
      if !(← rawGet t k).eqv .nil then
        rawSet t k v
        return ()
    let f ← metaField t "__newindex"
    if f.eqv .nil then
      if actualTable t then rawSet t k v
      else c.err ("attempt to index a " ++ (← typeName t) ++ " value")
    else if actualFn f then
      let _ ← invoke f [t,k,v]
      return ()
    else assign c invoke k v n f

def writeAt (c : Call) (invoke : Invoke) (t : Val) (i : Int) (v : Val) : M Unit :=
  assign c invoke (.int i) v 2000 t

def lengthAt (c : Call) (invoke : Invoke) (t : Val) : M Int := do
  if let .str s := t then return Int.ofNat s.length
  let f ← metaField t "__len"
  if !f.eqv .nil then
    let r ← firstResult invoke f [t,t]
    if let some n := intVal? r then return n
    else c.err "object length is not an integer"
  else if actualTable t then return Int.ofNat (prefixSize (← getTab t))
  else c.err ("attempt to get length of a " ++ (← typeName t) ++ " value")

-- Used only by read-only scans which do not call user code between reads.
-- When misses can run a metamethod, reads must see each successive VM state.
def reader (c : Call) (invoke : Invoke) (t : Val) : M (Int → M Val) := do
  if actualTable t && (← metaField t "__index").eqv .nil then
    let m := indices (← getTab t).entries
    return fun i => pure ((m.get? i).getD .nil)
  return readAt c invoke t

def equalForMove (invoke : Invoke) (s d : Val) : M Bool := do
  if s.eqv d then return true
  if actualTable s && actualTable d then
    let f ← binaryMethod "__eq" s d
    if !f.eqv .nil then return (← firstResult invoke f [s,d]).truth
  return false

-- Sparse raw move. Work is bounded by stored keys, not by the gap between
-- two Lua integer indices. Snapshot before writing, preserve keys outside
-- the destination interval, and clear slots whose corresponding source is nil.
def relocated (src dst : Table) (from_ to_ count : Int) (back : Bool) : Table :=
  let incoming : Indices := src.entries.foldr (fun (k,v) m =>
    match keyInt? k with
    | some i =>
      if from_ <= i && i < from_ + count then
        let j := to_ + (i-from_)
        if v.eqv .nil then m.erase j else m.insert j v
      else m
    | none => m) {}
  let (kept, rest) := dst.entries.foldl (fun (out, m) p =>
    match keyInt? p.1 with
    | some j =>
      if to_ <= j && j < to_ + count then
        match m.get? j with
        | none => (out, m)
        | some v => ((Val.int j,v)::out, m.erase j)
      else (p::out, m)
    | none => (p::out, m)) (([] : List (Val × Val)), incoming)
  let ps := rest.toList
  let tail := (if back then ps.reverse else ps).map fun (i,v) => (Val.int i,v)
  {dst with entries := kept.reverse ++ tail}

def copyRange (c : Call) (invoke : Invoke) (s d : Val) (from_ to_ : Int)
    (count : Nat) (back : Bool) : M Unit := do
  if count == 0 then return ()
  if count > 8 && actualTable s && actualTable d then
    if (← metaField s "__index").eqv .nil && (← metaField d "__newindex").eqv .nil then
      let dst ← getTab d
      setTab d (relocated (← getTab s) dst from_ to_ (Int.ofNat count) back)
      return ()
  let step : Int := if back then -1 else 1
  let start : Int := if back then Int.ofNat (count-1) else 0
  let rec loop : Nat → Int → M Unit
    | 0, _ => pure ()
    | n+1, off => do
      let v ← readAt c invoke s (from_+off)
      writeAt c invoke d (to_+off) v
      loop n (off+step)
  loop count start

end LuaVM.MathTableAccess
