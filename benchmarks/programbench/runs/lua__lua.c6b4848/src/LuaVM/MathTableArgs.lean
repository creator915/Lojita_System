import LuaVM.Types
import LuaVM.Number
namespace LuaVM.MathTableArgs

open LuaVM.Types

def minInt : Int := -9223372036854775808
def maxInt : Int := 9223372036854775807
def wordSize : Int := 18446744073709551616

-- A Lua numeric string can be used at a coercing library boundary, but is
-- never itself an integer-tagged argument to an integer-preserving operation.
def numVal? : Val → Option Val
  | .int i => some (.int i)
  | v@(.nan _) => some v
  | .float x => some (.float x)
  | .str s => LuaVM.Number.parse s.trimAscii.toString
  | _ => none

def floatVal? (v : Val) : Option Float :=
  match numVal? v with
  | some (.int i) => some (intFloat i)
  | some (.nan bits) => some (Float.ofBits bits)
  | some (.float x) => some x
  | _ => none

def intVal? (v : Val) : Option Int :=
  match numVal? v with
  | some (.int i) => some i
  | some (.float x) => exactInt? x
  | _ => none

def stringVal? : Val → Option String
  | .str s => some s
  | .int i => some (toString i)
  | v@(.nan _) => some (LuaVM.Number.showVal v)
  | .float x => some (LuaVM.Number.showFloat x)
  | _ => none

def metaOf : Val → M Val
  | t@(.tab _) => do return (← getTab t).metatab
  | .str _ => do return (← get).stringMeta
  | _ => pure .nil

def metaField (t : Val) (key : String) : M Val := do
  rawGet (← metaOf t) (.str key)

def typeName (v : Val) : M String := do
  if let .tab _ := v then
    if let .str s ← metaField v "__name" then return s
  return v.kind

structure Call where
  name : String
  args : List Val

def Call.arg? (c : Call) (i : Nat) := c.args[i-1]?
def Call.arg (c : Call) (i : Nat) : Val := (c.arg? i).getD .nil
def Call.shortName (c : Call) : String := ((c.name.splitOn ".").getLast?).getD c.name

def Call.err {α : Type} (c : Call) (msg : String) : M α :=
  failLua msg ("in function '" ++ c.name ++ "'")

def Call.badArg {α : Type} (c : Call) (i : Nat) (why : String) : M α :=
  badLuaArg c.name i why

def Call.typeErr {α : Type} (c : Call) (i : Nat) (want : String) : M α := do
  let got ← match c.arg? i with
    | none => pure "no value"
    | some v => typeName v
  c.badArg i (want ++ " expected, got " ++ got)

def Call.anyArg (c : Call) (i : Nat) : M Val :=
  match c.arg? i with
  | some v => pure v
  | none => c.badArg i "value expected"

def Call.number (c : Call) (i : Nat) : M Float :=
  match floatVal? (c.arg i) with
  | some f => pure f
  | none => c.typeErr i "number"

def Call.integer (c : Call) (i : Nat) : M Int :=
  match intVal? (c.arg i) with
  | some n => pure n
  | none =>
    if (numVal? (c.arg i)).isSome then c.badArg i "number has no integer representation"
    else c.typeErr i "number"

def Call.optInt (c : Call) (i : Nat) (d : Int) : M Int :=
  if (c.arg i).eqv .nil then pure d else c.integer i

def Call.optNumber (c : Call) (i : Nat) (d : Float) : M Float :=
  if (c.arg i).eqv .nil then pure d else c.number i

def Call.optString (c : Call) (i : Nat) (d : String) : M String :=
  if (c.arg i).eqv .nil then pure d else
    match stringVal? (c.arg i) with
    | some s => pure s
    | none => c.typeErr i "string"

def firstResult (invoke : Invoke) (f : Val) (args : List Val) : M Val := do
  return (← invoke f args).headD .nil

-- Mixed comparisons must not round a 64-bit integer to double. Compare
-- against a rounded, range-checked float instead. The fallback also handles
-- infinities and leaves NaNs unordered.
def lessPrimitive : Val → Val → Option Bool
  | .nan _, b | b, .nan _ => if b.kind == "number" then some false else none
  | .int a, .int b => some (decide (a < b))
  | .int a, .float b =>
    some (match exactInt? b.ceil with
      | some n => decide (a < n)
      | none => decide (b >= 9223372036854775808.0))
  | .float a, .int b =>
    some (match exactInt? a.floor with
      | some n => decide (n < b)
      | none => decide (a < -9223372036854775808.0))
  | .float a, .float b => some (decide (a < b))
  | .str a, .str b => some (decide (a < b))
  | _, _ => none

def binaryMethod (key : String) (a b : Val) : M Val := do
  let f ← metaField a key
  if f.eqv .nil then metaField b key else return f

def less (c : Call) (invoke : Invoke) (a b : Val) : M Bool := do
  if let some r := lessPrimitive a b then return r
  let f ← binaryMethod "__lt" a b
  if !f.eqv .nil then return (← firstResult invoke f [a,b]).truth
  let x ← typeName a
  let y ← typeName b
  if x == y then c.err ("attempt to compare two " ++ x ++ " values")
  else c.err ("attempt to compare " ++ x ++ " with " ++ y)

end LuaVM.MathTableArgs
