import LuaVM.Types
import LuaVM.MathTableArgs
import LuaVM.MathTableRandom
namespace LuaVM.MathTableNumbers

open LuaVM.Types LuaVM.MathTableArgs

def integerIfFits (x : Float) : Val :=
  match exactInt? x with
  | some n => .int n
  | none => .float x

def unary (c : Call) (f : Float → Float) : M (List Val) := do
  let x := c.arg 1
  let z := f (← c.number 1)
  if c.name == "math.abs" then
    if let some u := x.nanBits? then return [.nan (u &&& 0x7fffffffffffffff)]
  return [Val.fresult z x .nil (c.name != "math.acos" && c.name != "math.asin")]

def roundWith (c : Call) (f : Float → Float) : M (List Val) := do
  if let .int i := c.arg 1 then return [.int i]
  if let .nan _ := c.arg 1 then return [c.arg 1]
  return [integerIfFits (f (← c.number 1))]

def splitNumber (c : Call) : M (List Val) := do
  if let .int i := c.arg 1 then return [.int i, .float 0.0]
  let x ← c.number 1
  if let .nan _ := c.arg 1 then return [c.arg 1, c.arg 1]
  let i := if x < 0.0 then x.ceil else x.floor
  return [integerIfFits i, .float (if i == x then 0.0 else x - i)]

-- A double is a dyadic rational. Take the remainder of the significands
-- in units of the smaller exponent. Unlike x - trunc(x/y)*y this works
-- even if the quotient would overflow or lose its low bits.
def frem (x y : Float) : Float :=
  if x.isNaN || y.isNaN then x + y
  else if y == 0.0 || !x.isFinite then 0.0 / 0.0
  else if x.abs < y.abs then x
  else
    let (fx, ex) := x.abs.frExp
    let (fy, ey) := y.abs.frExp
    let m := (fx.scaleB 53).toUInt64.toNat
    let n := (fy.scaleB 53).toUInt64.toNat
    let rem := (m <<< (ex - ey).toNat) % n
    let mag := rem.toUInt64.toFloat.scaleB (ey - 53)
    if x < 0.0 then -mag else mag

def fmod (c : Call) : M (List Val) := do
  match c.arg 1, c.arg 2 with
  | .int a, .int b =>
    if b == 0 then c.badArg 2 "zero"
    else
      let m := Int.ofNat (a.natAbs % b.natAbs)
      return [.int (if a < 0 then -m else m)]
  | _, _ =>
    let a ← c.number 1
    let b ← c.number 2
    return [Val.fresult (frem a b) (c.arg 1) (c.arg 2)]

def extrema (c : Call) (invoke : Invoke) (maximum : Bool) : M (List Val) := do
  let x::xs := c.args | c.badArg 1 "value expected"
  let r ← xs.foldlM (fun best next => do
    let change ← if maximum then less c invoke best next else less c invoke next best
    return if change then next else best) x
  return [r]

def run (invoke : Invoke) (c : Call) : M (List Val) := do
  match c.name with
  | "math.type" =>
    match ← c.anyArg 1 with
    | .int _ => return [.str "integer"]
    | .float _ | .nan _ => return [.str "float"]
    | _ => return [.nil]
  | "math.tointeger" =>
    let v ← c.anyArg 1
    return [(intVal? v).elim .nil Val.int]
  | "math.ult" =>
    let a ← c.integer 1
    let b ← c.integer 2
    return [.bool (decide (a % wordSize < b % wordSize))]
  | "math.abs" =>
    if let .int i := c.arg 1 then return [.int (wrapInt (Int.ofNat i.natAbs))]
    unary c Float.abs
  | "math.ceil" => roundWith c Float.ceil
  | "math.floor" => roundWith c Float.floor
  | "math.modf" => splitNumber c
  | "math.fmod" => fmod c
  | "math.sqrt" => unary c Float.sqrt
  | "math.exp" => unary c Float.exp
  | "math.sin" => unary c Float.sin
  | "math.cos" => unary c Float.cos
  | "math.tan" => unary c Float.tan
  | "math.asin" => unary c Float.asin
  | "math.acos" => unary c Float.acos
  | "math.atan" | "math.atan2" =>
    let y ← c.number 1
    let x ← c.optNumber 2 1.0
    return [Val.fresult (y.atan2 x) (c.arg 2) (c.arg 1)]
  | "math.deg" => unary c (fun x => x * (180.0 / 3.141592653589793))
  | "math.rad" => unary c (fun x => x * (3.141592653589793 / 180.0))
  | "math.log" =>
    let x ← c.number 1
    if (c.arg 2).eqv .nil then return [Val.fresult x.log (c.arg 1)]
    let b ← c.number 2
    return [Val.fresult (if b == 2.0 then x.log2 else if b == 10.0 then x.log10 else x.log / b.log) (c.arg 1) (c.arg 2)]
  | "math.log10" => unary c Float.log10
  | "math.sinh" => unary c Float.sinh
  | "math.cosh" => unary c Float.cosh
  | "math.tanh" => unary c Float.tanh
  | "math.pow" =>
    let x ← c.number 1
    let y ← c.number 2
    return [Val.fresult (x ^ y) (c.arg 1) (c.arg 2)]
  | "math.max" => extrema c invoke true
  | "math.min" => extrema c invoke false
  | "math.frexp" =>
    let (m, e) := (← c.number 1).frExp
    return [Val.fresult m (c.arg 1), .int e]
  | "math.ldexp" =>
    let x ← c.number 1
    let e ← c.integer 2
    return [Val.fresult (x.scaleB (max (-4096) (min 4096 ((e+2147483648)%4294967296-2147483648)))) (c.arg 1)]
  | "math.random" => LuaVM.MathTableRandom.sample c
  | "math.randomseed" => LuaVM.MathTableRandom.reseed c
  | _ => c.err ("unknown math function '" ++ c.name ++ "'")

end LuaVM.MathTableNumbers
