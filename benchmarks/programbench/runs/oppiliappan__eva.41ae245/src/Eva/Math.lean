import Eva.Types
namespace Eva.Math

open Eva.Types

private abbrev Stack := List Float

private def domainErr := "Domain Error: Out of bounds!"
private def divideErr := "Math Error: Divide by zero error!"
private def needOne := "Parser Error: To few arguments for function, need 1"
private def needTwo := "Parser Error: To few arguments for function, need 2"

private def overflowErr : String :=
  "Error: to large to process! Max value: 17976931348623157" ++
    String.ofList (List.replicate 292 '0')

private def piVal : Float := Float.ofBits 0x400921fb54442d18
private def eVal : Float := Float.ofBits 0x4005bf0a8b145769
private def infVal : Float := Float.ofBits 0x7ff0000000000000

private def radians (x : Float) : Float := x * (piVal / 180)
private def degrees (x : Float) : Float := x * (180 / piVal)

private def checkDomain (x : Float) : Except String Float :=
  if x.isFinite then .ok x else .error domainErr

private def apply1 (underflow : String) (f : Float → Except String Float) :
    Stack → Except String Stack
  | x :: rest => return (← f x) :: rest
  | _ => .error underflow

private def apply2 (underflow : String) (f : Float → Float → Except String Float) :
    Stack → Except String Stack
  | y :: x :: rest => return (← f x y) :: rest
  | _ => .error underflow

-- Work in integer multiples of the least positive subnormal. This computes
-- fmod even when x / y would overflow or round across an integer boundary.
private def magnitudeUnits (x : Float) : Nat :=
  let bits := x.abs.toBits.toNat
  let exp := bits >>> 52
  if exp == 0 then bits
  else ((1 <<< 52) + bits % (1 <<< 52)) <<< (exp - 1)

private def remainder (x y : Float) : Float :=
  if !x.isFinite || y.isNaN || y == 0 then Float.ofBits 0x7ff8000000000000
  else if !y.isFinite || x.abs < y.abs then x
  else
    let r := magnitudeUnits x % magnitudeUnits y
    -- r is smaller than |y| and a multiple of y's significand unit,
    -- so it has at most 53 significant bits and the shift below is exact.
    let k := r.log2 - 52
    let mag := (k <<< 52) + (r >>> k)
    Float.ofBits ((x.toBits &&& 0x8000000000000000) ||| mag.toUInt64)

private def factorialProd : Nat → Float
  | 0 => 1
  | n + 1 => factorialProd n * (n + 1).toUInt64.toFloat

private def factorial (x : Float) : Except String Float :=
  if x < 0 || x != x.floor then .error domainErr
  else if x > 170 then .ok infVal
  else .ok (factorialProd x.toUInt64.toNat)

private def applyOp (angle name : String) (stack : Stack) : Except String Stack :=
  let op2 := fun f => apply2 badStack f stack
  let fn1 := fun (f : Float → Float) => apply1 needOne (fun x => checkDomain (f x)) stack
  let fn2 := fun (f : Float → Float → Float) =>
    apply2 needTwo (fun x y => checkDomain (f x y)) stack
  let trigArg := fun x => if angle == "radian" then x else radians x
  match name with
  | "+" => op2 (fun x y => .ok (x + y))
  | "-" => op2 (fun x y => .ok (x - y))
  | "*" => op2 (fun x y => .ok (x * y))
  | "/" => op2 (fun x y => if y == 0 then .error divideErr else .ok (x / y))
  | "%" => op2 (fun x y => .ok (remainder x y))
  | "^" => op2 (fun x y => .ok (x.pow y))
  | "!" => op2 (fun x _ => factorial x)
  | "abs" => fn1 Float.abs
  | "floor" => fn1 Float.floor
  | "ceil" => fn1 Float.ceil
  | "round" => fn1 Float.round
  | "deg" => fn1 degrees
  | "rad" => fn1 radians
  | "cos" => fn1 (fun x => (trigArg x).cos)
  | "sin" => fn1 (fun x => (trigArg x).sin)
  | "tan" => fn1 (fun x => (trigArg x).tan)
  | "sec" => fn1 (fun x => 1 / (trigArg x).cos)
  | "csc" => fn1 (fun x => 1 / (trigArg x).sin)
  | "cot" => fn1 (fun x => 1 / (trigArg x).tan)
  | "acos" => fn1 Float.acos
  | "asin" => fn1 Float.asin
  | "atan" => fn1 Float.atan
  | "asec" => fn1 (fun x => Float.acos (1 / x))
  | "acsc" => fn1 (fun x => Float.asin (1 / x))
  | "acot" => fn1 (fun x => Float.atan (1 / x))
  | "cosh" => fn1 Float.cosh
  | "sinh" => fn1 Float.sinh
  | "tanh" => fn1 Float.tanh
  | "ln" => fn1 Float.log
  | "log2" => fn1 Float.log2
  | "log10" => fn1 Float.log10
  | "exp" => fn1 Float.exp
  | "exp2" => fn1 Float.exp2
  | "sqrt" => fn1 Float.sqrt
  | "log" => fn2 (fun x y => x.log / y.log)
  | "nroot" => fn2 (fun x y => x.pow (1 / y))
  | _ => .error badStack

private def step (readNumber : String → Option Float) (angle : String) (prev : Float)
    (stack : Stack) : Instr → Except String Stack
  | .atom "pi" => .ok (piVal :: stack)
  | .atom "e" => .ok (eVal :: stack)
  | .atom "_" => .ok (prev :: stack)
  | .atom s =>
    match readNumber s with
    | some x => .ok (x :: stack)
    | none => .error badStack
  | .op name => do
    let result ← applyOp angle name stack
    if let top :: _ := result then
      if !top.isFinite then throw overflowErr
    return result

def run (readNumber : String → Option Float) (cfg : Settings) (prev : Float)
    (prog : List Instr) : Except String Float := do
  let stack ← prog.foldlM (step readNumber cfg.angle prev) []
  match stack with
  | [x] => return x
  | _ => throw badStack

end Eva.Math
