import LuaVM.Types
import LuaVM.MathTableArgs
import LuaVM.MathTableAccess
namespace LuaVM.MathTableSort

open LuaVM.Types LuaVM.MathTableArgs LuaVM.MathTableAccess

-- One in-place sort, parameterized by the observability of its slots.
-- Live slots keep each metamethod/comparison interleaved with VM writes.
structure Slots (m : Type → Type) where
  read : Nat → m Val
  write : Nat → Val → m Unit
  before : Val → Val → m Bool
  invalid : {α : Type} → m α

def rise {m : Type → Type} [Monad m] (s : Slots m) (pivot : Val) : Nat → Nat → m (Nat × Val)
  | 0, _ => s.invalid
  | n+1, i => do
    let x ← s.read i
    if ← s.before x pivot then rise s pivot n (i+1) else return (i,x)

def fall {m : Type → Type} [Monad m] (s : Slots m) (pivot : Val) (i : Nat) : Nat → Nat → m (Nat × Val)
  | 0, _ => s.invalid
  | n+1, j => do
    let y ← s.read j
    if ← s.before pivot y then
      if j < i then s.invalid else fall s pivot i n (j-1)
    else return (j,y)

def divide {m : Type → Type} [Monad m] (s : Slots m) (lo hi : Nat) (pivot : Val) : Nat → Nat → Nat → m Nat
  | 0, _, _ => s.invalid
  | n+1, i, j => do
    let (l,x) ← rise s pivot (hi-i) i
    let (r,y) ← fall s pivot l (j-lo+1) j
    if r < l then
      s.write (hi-1) x
      s.write l pivot
      return l
    s.write l y
    s.write r x
    divide s lo hi pivot n (l+1) (r-1)

def quick {m : Type → Type} [Monad m] (s : Slots m) : Nat → Nat → Nat → m Unit
  | 0, lo, hi => if lo < hi then s.invalid else pure ()
  | n+1, lo, hi => do
    if hi <= lo then return ()
    let a ← s.read lo
    let z ← s.read hi
    if ← s.before z a then
      s.write lo z
      s.write hi a
    if hi-lo == 1 then return ()
    let mid := (lo+hi)/2
    let v ← s.read mid
    let x ← s.read lo
    if ← s.before v x then
      s.write mid x
      s.write lo v
    else
      let y ← s.read hi
      if ← s.before y v then
        s.write mid y
        s.write hi v
    if hi-lo == 2 then return ()
    let pivot ← s.read mid
    let pval ← s.read (hi-1)
    s.write mid pval
    s.write (hi-1) pivot
    let p ← divide s lo hi pivot (hi-lo+1) (lo+1) (hi-2)
    if p-lo < hi-p then
      quick s n lo (p-1)
      quick s n (p+1) hi
    else
      quick s n (p+1) hi
      quick s n lo (p-1)

def live (c : Call) (invoke : Invoke) (t cmp : Val) : Slots M where
  read := fun i => readAt c invoke t (Int.ofNat i)
  write := fun i v => writeAt c invoke t (Int.ofNat i) v
  before := if cmp.eqv .nil then less c invoke
            else fun a b => do return (← firstResult invoke cmp [a,b]).truth
  invalid := c.err "invalid order function for sorting"

abbrev ArrM := EStateM Unit (Array Val)

def primitive : Slots ArrM where
  read := fun i => do return ((← get)[i-1]?).getD .nil
  write := fun i v => modify fun xs => xs.setIfInBounds (i-1) v
  before := fun x y => pure ((lessPrimitive x y).getD false)
  invalid := throw ()

def prefixArray (n : Nat) (tbl : Table) : Array Val :=
  tbl.entries.foldr (fun (k,v) xs =>
    match keyInt? k with
    | some i => if i > 0 then xs.setIfInBounds (i-1).toNat v else xs
    | none => xs) (Array.replicate n .nil)

def putPrefix (tbl : Table) (xs : Array Val) : Table :=
  {tbl with entries := tbl.entries.map fun p =>
    match keyInt? p.1 with
    | some i => if i > 0 then (p.1, xs[(i-1).toNat]?.getD p.2) else p
    | none => p}

def isNum : Val → Bool | .int _ | .float _ | .nan _ => true | _ => false
def isStr : Val → Bool | .str _ => true | _ => false

def run (c : Call) (invoke : Invoke) : M (List Val) := do
  let t ← checkLike c 1 true true true
  let len ← lengthAt c invoke t
  if len <= 1 then return []
  if len >= 2147483647 then c.badArg 1 "array too big" else
    let cmp := c.arg 2
    if !cmp.eqv .nil && !actualFn cmp then c.typeErr 2 "function" else
      let n := len.toNat
      if cmp.eqv .nil && actualTable t then
        let tbl ← getTab t
        if tbl.metatab.eqv .nil && n <= tbl.entries.length then
          let xs := prefixArray n tbl
          if xs.all isNum || xs.all isStr then
            match (quick primitive n 1 n).run xs with
            | .ok _ out =>
              setTab t (putPrefix tbl out)
              return []
            | .error _ out =>
              setTab t (putPrefix tbl out)
              return ← c.err "invalid order function for sorting"
      quick (live c invoke t cmp) n 1 n
      return []

end LuaVM.MathTableSort
