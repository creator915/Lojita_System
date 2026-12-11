import LuaVM.Types
import LuaVM.MathTableArgs
import LuaVM.MathTableAccess
namespace LuaVM.MathTableSequence

open LuaVM.Types LuaVM.MathTableArgs LuaVM.MathTableAccess

def create (c : Call) : M (List Val) := do
  let seq ← c.integer 1
  let recs ← c.optInt 2 0
  if seq < 0 || seq > 2147483647 then c.badArg 1 "out of range"
  else if recs < 0 || recs > 2147483647 then c.badArg 2 "out of range"
  else return [← allocTab [] seq.toNat]

def pack (xs : List Val) : M (List Val) := do
  let es := (xs.zipIdx 1).filterMap fun (v,i) =>
    if v.eqv .nil then none else some (Val.int (Int.ofNat i),v)
  return [← allocTab (es ++ [(.str "n", .int (Int.ofNat xs.length))]) xs.length]

def unpack (c : Call) (invoke : Invoke) : M (List Val) := do
  let t := c.arg 1
  let i ← c.optInt 2 1
  let e ← if (c.arg 3).eqv .nil then lengthAt c invoke t else c.integer 3
  let n := (e-i+1).toNat
  if n == 0 then return []
  if n >= 1000000 then c.err "too many results to unpack" else
    let rd ← reader c invoke t
    let rec loop : Nat → Int → List Val → M (List Val)
      | 0, _, vs => pure vs.reverse
      | k+1, j, vs => do loop k (j+1) ((← rd j)::vs)
    loop n i []

def concat (c : Call) (invoke : Invoke) : M (List Val) := do
  let t ← checkLike c 1 true false true
  let size ← lengthAt c invoke t
  let sep ← c.optString 2 ""
  let i ← c.optInt 3 1
  let e ← c.optInt 4 size
  let n := (e-i+1).toNat
  if n == 0 then return [.str ""]
  let rd ← reader c invoke t
  let rec loop : Nat → Int → List String → M (List Val)
    | 0, _, ss => pure [.str (sep.intercalate ss.reverse)]
    | k+1, j, ss => do
      let v ← rd j
      match stringVal? v with
      | some s => loop k (j+1) (s::ss)
      | none => c.err ("invalid value (" ++ v.kind ++ ") at index " ++ toString j ++ " in table for 'concat'")
  loop n i []

def insert (c : Call) (invoke : Invoke) : M (List Val) := do
  let t ← checkLike c 1 true true true
  let n ← lengthAt c invoke t
  let last := wrapInt (n+1)
  match c.args with
  | [_,v] =>
    writeAt c invoke t last v
    return []
  | [_,_,v] =>
    let pos ← c.integer 2
    if (pos-1) % wordSize >= last % wordSize then c.badArg 2 "position out of bounds" else
      copyRange c invoke t t pos (pos+1) (last-pos).toNat true
      writeAt c invoke t pos v
      return []
  | _ => c.err "wrong number of arguments to 'insert'"

def remove (c : Call) (invoke : Invoke) : M (List Val) := do
  let t ← checkLike c 1 true true true
  let size ← lengthAt c invoke t
  let pos ← c.optInt 2 size
  if pos != size && (pos-1) % wordSize > size % wordSize then c.badArg 2 "position out of bounds" else
    let v ← readAt c invoke t pos
    copyRange c invoke t t (pos+1) pos (size-pos).toNat false
    writeAt c invoke t (max pos size) .nil
    return [v]

def move (c : Call) (invoke : Invoke) : M (List Val) := do
  let f ← c.integer 2
  let e ← c.integer 3
  let t ← c.integer 4
  let s ← checkLike c 1 true false false
  let d ← checkLike c (if (c.arg 5).eqv .nil then 1 else 5) false true false
  if e < f then return [d]
  let n := e-f+1
  if n > maxInt then c.badArg 3 "too many elements to move" else
    if t+n-1 > maxInt then c.badArg 4 "destination wrap around" else
      let back ← if f < t && t <= e then equalForMove invoke s d else pure false
      copyRange c invoke s d f t n.toNat back
      return [d]

end LuaVM.MathTableSequence
