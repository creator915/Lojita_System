import LuaVM.Types
import LuaVM.Number
namespace LuaVM.StrBase
open LuaVM.Types

-- Indices into Buf are zero-based byte offsets; public Lua indices are one-based.
abbrev Buf := Array Char
def buf (s : String) : Buf := s.toList.toArray
def slice (b : Buf) (lo hi : Nat) : String := String.ofList (b.extract lo hi).toList
def ch (b : Buf) (i : Nat) : Char := b[i]?.getD (Char.ofNat 0)
def byte (b : Buf) (i : Nat) := (ch b i).toNat % 256
def fromByte (n : Nat) := Char.ofNat (n % 256)
def relative (i : Int) (len : Nat) : Int := if i < 0 then len + 1 + i else i
def start (i : Int) (len : Nat) := ((relative i len) - 1).toNat
def finish (i : Int) (len : Nat) := min len (relative i len).toNat

def asciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def upper (c : Char) := if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c
def lower (c : Char) := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def arg (xs : List Val) (i : Nat) := xs[i-1]?.getD .nil
def num? : Val → Option Val
  | v@(.int _) | v@(.float _) | v@(.nan _) => some v
  | .str s => LuaVM.Number.parse s
  | _ => none

def asInt? (v : Val) : Option Int := do
  match ← num? v with
  | .int n => return n
  | .float x => exactInt? x
  | _ => none

def asStr? : Val → Option String
  | .str s => some s
  | .int n => some (toString n)
  | v@(.nan _) => some (LuaVM.Number.showVal v)
  | .float x => some (LuaVM.Number.showFloat x)
  | _ => none

def bad {α : Type} (name : String) (i : Nat) (why : String) : M α :=
  badLuaArg name i why

def expected {α : Type} (name : String) (xs : List Val) (i : Nat) (ty : String) : M α :=
  bad name i (ty ++ " expected, got " ++ ((xs[i-1]?).map Val.kind).getD "no value")

def strArg (name : String) (xs : List Val) (i : Nat) : M String :=
  match asStr? (arg xs i) with
  | some s => pure s
  | none => expected name xs i "string"

def intArg (name : String) (xs : List Val) (i : Nat) : M Int :=
  match asInt? (arg xs i) with
  | some n => pure n
  | none => if (num? (arg xs i)).isSome then bad name i "number has no integer representation"
            else expected name xs i "number"

def optInt (name : String) (xs : List Val) (i : Nat) (d : Int) : M Int :=
  if (arg xs i).eqv .nil then pure d else intArg name xs i

def floatArg (name : String) (xs : List Val) (i : Nat) : M Float :=
  match num? (arg xs i) with
  | some (.int n) => pure (intFloat n)
  | some (.nan u) => pure (Float.ofBits u)
  | some (.float f) => pure f
  | _ => expected name xs i "number"

def intV (n : Nat) : Val := .int n

def metaField (v : Val) (key : String) : M Val := do
  let mt ← match v with
    | .tab _ => pure (← getTab v).metatab
    | .str _ => pure (← get).stringMeta
    | _ => pure .nil
  rawGet mt (.str key)

def stringify (invoke : Invoke) (v : Val) : M String := do
  let mm ← metaField v "__tostring"
  if !(mm.eqv .nil) then
    let result ← invoke mm [v]
    if let some s := asStr? (arg result 1) then return s
    failLua "'__tostring' must return a string"
  else
    if let some s := asStr? v then return s
    return LuaVM.Number.showVal v

def checkedSize (n : Nat) : M Unit :=
  if n > 67108864 then failLua "resulting string too large" else pure ()

def repeatText (s : String) (n : Nat) : String :=
  let rec go : Nat → Nat → String → String → String
    | 0, _, _, acc => acc
    | fuel+1, k, piece, acc =>
      let acc := if k%2 == 1 then acc ++ piece else acc
      if k < 2 then acc else go fuel (k/2) (piece ++ piece) acc
  go (n.log2+1) n s ""
def zeros (n : Nat) := String.ofList (List.replicate n '0')

end LuaVM.StrBase
