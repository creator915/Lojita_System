import LuaVM.Types
import LuaVM.Number
import LuaVM.EvalBase
namespace LuaVM.EvalOps
open LuaVM.Types LuaVM.EvalBase

def isNum : Val → Bool
  | .int _ | .float _ | .nan _ => true
  | _ => false

def numeric? : Val → Option Val
  | .str s => LuaVM.Number.parse s.trimAscii.toString
  | v => if isNum v then some v else none

def asFloat : Val → Float
  | .float f => f
  | .nan u => Float.ofBits u
  | .int n => intFloat n
  | _ => 0

def integer? : Val → Option Int
  | .int n => some n
  | .float f => exactInt? f
  | _ => none

def intLtFloat (i : Int) (f : Float) : Bool :=
  if f.isNaN || f < -9223372036854775808.0 then false
  else if f >= 9223372036854775808.0 then true
  else match exactInt? f.floor with
    | none => false
    | some n => i < n || (i == n && f.floor < f)

-- Never round an integer to double just to make an ordering decision.
def numLT : Val → Val → Bool
  | .int x, .int y => x < y
  | .float x, .float y => x < y
  | .int x, .float y => intLtFloat x y
  | .float x, .int y => !x.isNaN && !(intLtFloat y x) && !(exactInt? x == some y)
  | _, _ => false

def numLE (x y : Val) := numLT x y || x.eqv y

def binEvent (call : Apply) (ev : String) (x y : Val) : M (Option Val) := do
  let left ← event x ev
  let mm ← if left.eqv .nil then event y ev else pure left
  if mm.eqv .nil then return none
  return some (first (← call mm [x,y] (metaHint ev)))

def equal (call : Apply) (x y : Val) : M Bool := do
  if x.eqv y then return true
  match x, y with
  | .tab _, .tab _ | .file _, .file _ =>
    return ((← binEvent call "__eq" x y).getD .nil).truth
  | _, _ => return false

def less (call : Apply) (le : Bool) (x y : Val) : M Bool := do
  if isNum x && isNum y then return (if le then numLE x y else numLT x y)
  if let .str a := x then
    if let .str b := y then return (if le then decide (a ≤ b) else decide (a < b))
  if let some v ← binEvent call (if le then "__le" else "__lt") x y then return v.truth
  let a ← typeName x
  let b ← typeName y
  if a == b then failLua ("attempt to compare two " ++ a ++ " values")
  else failLua ("attempt to compare " ++ a ++ " with " ++ b)

def arithEvent : String → String
  | "+" => "__add"
  | "-" => "__sub"
  | "*" => "__mul"
  | "%" => "__mod"
  | "^" => "__pow"
  | "/" => "__div"
  | "//" => "__idiv"
  | "&" => "__band"
  | "|" => "__bor"
  | "~" => "__bxor"
  | "<<" => "__shl"
  | ">>" => "__shr"
  | _ => ""

def isBit (op : String) := ["&", "|", "~", "<<", ">>"].contains op

def word (i : Int) : Nat := (i % 18446744073709551616).toNat

def shifted (left : Bool) (a b : Int) : Nat :=
  if b.natAbs >= 64 then 0
  else if left != (b < 0) then word a <<< b.natAbs else word a >>> b.natAbs

def bitResult (op : String) (a b : Int) : Val :=
  let bits := match op with
  | "&" => word a &&& word b
  | "|" => word a ||| word b
  | "~" => word a ^^^ word b
  | "<<" => shifted true a b
  | _ => shifted false a b
  .int (wrapInt (Int.ofNat bits))

def floorQuot (x y : Int) : Int := if y < 0 then (-x) / (-y) else x / y

-- In units of the smallest subnormal every finite binary64 value is an
-- integer (at most 2098 bits). Binary remainder in these units avoids both
-- double rounding of the quotient and overflow when the divisor is tiny.
def floatUnits (f : Float) : Nat :=
  let u := f.toBits.toNat
  let frac := u % 4503599627370496
  let exp := (u >>> 52) % 2048
  if exp == 0 then frac else (frac + 4503599627370496) <<< (exp-1)

def magnitudeBits (u : Nat) : Nat :=
  if u < 4503599627370496 then u else
    let shift := u.log2 - 52
    ((shift+1) <<< 52) + ((u >>> shift) - 4503599627370496)

def floatRem (a b : Float) : Float :=
  if !a.isFinite || b.isNaN || b == 0 then (0.0 / 0.0)
  else if !b.isFinite then a
  else
    let sign := (a.toBits.toNat >>> 63) <<< 63
    Float.ofBits ((sign + magnitudeBits (floatUnits a % floatUnits b)).toUInt64)

def floatMod (a b : Float) : Float :=
  let r := floatRem a b
  if (r < 0 && b > 0) || (r > 0 && b < 0) then r + b else r

def numCalc (op : String) (x y : Val) : M Val := do
  if let .int a := x then
    if let .int b := y then
      if op == "+" then return .int (wrapInt (a+b))
      if op == "-" then return .int (wrapInt (a-b))
      if op == "*" then return .int (wrapInt (a*b))
      if op == "//" then
        if b == 0 then return ← failLua "attempt to divide by zero"
        return .int (wrapInt (floorQuot a b))
      if op == "%" then
        if b == 0 then return ← failLua "attempt to perform 'n%0'"
        return .int (a - b * floorQuot a b)
  let a := asFloat x
  let b := asFloat y
  let make := fun z => Val.fresult z x y
  match op with
  | "+" => return make (a+b)
  | "-" => return make (a-b)
  | "*" => return make (a*b)
  | "/" => return make (a/b)
  | "//" => return make ((a/b).floor)
  | "^" => return make (Float.pow a b)
  | "%" => return make (floatMod a b)
  | _ => failLua ("unknown numeric operator '" ++ op ++ "'")

def noInteger {α : Type} (hint : String) : M α :=
  failLua ("number" ++ hintSuffix hint ++ " has no integer representation")

def binary (call : Apply) (op : String) (x y : Val) (hx hy : String) : M Val := do
  match op with
  | "==" => return .bool (← equal call x y)
  | "~=" => return .bool (!(← equal call x y))
  | "<" => return .bool (← less call false x y)
  | ">" => return .bool (← less call false y x)
  | "<=" => return .bool (← less call true x y)
  | ">=" => return .bool (← less call true y x)
  | ".." =>
    let ok := fun (v : Val) => v.kind == "string" || isNum v
    if ok x && ok y then
      let showOne := fun (v : Val) => match v with
        | .str s => s
        | _ => LuaVM.Number.showVal v
      return .str (showOne x ++ showOne y)
    if let some v ← binEvent call "__concat" x y then return v
    if !ok x then badUse "concatenate" x hx else badUse "concatenate" y hy
  | _ =>
    let ev := arithEvent op
    if ev.isEmpty then return ← failLua ("unknown binary operator '" ++ op ++ "'")
    if isBit op then
      if let some i := integer? x then
        if let some j := integer? y then return bitResult op i j
      if let some v ← binEvent call ev x y then return v
      if !(isNum x) then return ← badUse "perform bitwise operation on" x hx
      if !(isNum y) then return ← badUse "perform bitwise operation on" y hy
      return ← noInteger (if (integer? x).isNone then hx else hy)
    if isNum x && isNum y then return ← numCalc op x y
    if let some v ← binEvent call ev x y then return v
    if !(isNum x) then badUse "perform arithmetic on" x hx
    else badUse "perform arithmetic on" y hy

def unary (call : Apply) (op : String) (x : Val) (hx : String) : M Val := do
  match op with
  | "not" => return .bool (!x.truth)
  | "#" =>
    if let .str s := x then return .int s.length
    if let some v ← binEvent call "__len" x x then return v
    if let .tab _ := x then return .int (← rawLen x)
    badUse "get length of" x hx
  | "-" =>
    if !isNum x then
      if let some v ← binEvent call "__unm" x x then return v
    match x with
    | .int n => return .int (wrapInt (-n))
    | .nan u => return .nan (u ^^^ 0x8000000000000000)
    | .float f => return .float (-f)
    | _ => badUse "perform arithmetic on" x hx
  | "~" =>
    if let some n := integer? x then return .int (-1 - n)
    if let some v ← binEvent call "__bnot" x x then return v
    if isNum x then noInteger hx else badUse "perform bitwise operation on" x hx
  | _ => failLua ("unknown unary operator '" ++ op ++ "'")

end LuaVM.EvalOps
