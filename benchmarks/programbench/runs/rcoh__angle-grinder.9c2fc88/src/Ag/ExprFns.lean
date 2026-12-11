import Ag.Types
import Ag.ExprOps
import Ag.ExprDate
namespace Ag.ExprFns

open Ag.Types Ag.ExprOps Ag.ExprDate

private def expm1 (x : Float) : Float :=
  let y := x.exp
  if y == 1 then x else if x.abs < 0.5 then (y-1) * (x / y.log) else y-1

private def log1p (x : Float) : Float :=
  let y := 1+x
  if y == 1 then x else if x.abs < 0.5 then y.log * (x / (y-1)) else y.log

private def unaryMath (name : String) : Option (Float → Float) :=
  match name with
  | "abs" => some Float.abs
  | "acos" => some Float.acos
  | "asin" => some Float.asin
  | "atan" => some Float.atan
  | "cbrt" => some Float.cbrt
  | "ceil" => some Float.ceil
  | "cos" => some Float.cos
  | "cosh" => some Float.cosh
  | "exp" => some Float.exp
  | "expm1" => some expm1
  | "floor" => some Float.floor
  | "log" => some Float.log
  | "log10" => some Float.log10
  | "log1p" => some log1p
  | "round" => some Float.round
  | "sin" => some Float.sin
  | "sinh" => some Float.sinh
  | "sqrt" => some Float.sqrt
  | "tan" => some Float.tan
  | "tanh" => some Float.tanh
  | "toDegrees" => some (fun f => f * (180.0 / 3.14159265358979323846))
  | "toRadians" => some (fun f => f * (3.14159265358979323846 / 180.0))
  | _ => none

private def hypot (x y : Float) : Float :=
  let a := x.abs
  let b := y.abs
  let hi := if a > b then a else b
  let lo := if a > b then b else a
  if a.isInf then a else if b.isInf then b else if a.isNaN || b.isNaN then a+b else
  if hi == 0 then 0 else
  let q := lo / hi
  hi * (1 + q*q).sqrt

private def binaryMath (name : String) : Option (Float → Float → Float) :=
  match name with
  | "atan2" => some Float.atan2
  | "hypot" => some hypot
  | _ => none

def arityError (name n : String) (argc : Nat) :=
  "The '" ++ name ++ "' function expects " ++ n ++ " arguments, found " ++ toString argc

private def known (s : String) : Bool :=
  (unaryMath s).isSome || (binaryMath s).isSome ||
  ["concat","contains","length","now","num","parseDate","parseHex","substring","toLowerCase","toUpperCase",
   "isNull","isEmpty","isBlank","isNumeric","if"].contains s

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else
  let n := c.toLower.toNat
  if n ≥ 'a'.toNat && n ≤ 'f'.toNat then some (n - 'a'.toNat + 10) else none

def parseHex? (s : String) : Option Int := do
  let s := trim s
  let neg := s.startsWith "-"
  let unsigned := if neg || s.startsWith "+" then s.toList.drop 1 else s.toList
  let cs := if unsigned.take 2 == ['0','x'] || unsigned.take 2 == ['0','X'] then unsigned.drop 2 else unsigned
  if cs.isEmpty then failure
  let n ← cs.foldlM (fun n c => do
    let k := 16*n + (← hexDigit c)
    if k > 9223372036854775808 then failure else pure k) 0
  if !neg && n > 9223372036854775807 then failure
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def isSpace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 11 || n == 12 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (n ≥ 0x2000 && n ≤ 0x200A) || [0x2028,0x2029,0x202F,0x205F,0x3000].contains n

private def upperChar (c : Char) : String :=
  let n := c.toNat
  if n == 0xDF then "SS" else
  let k := if (n ≥ 0xE0 && n ≤ 0xF6) || (n ≥ 0xF8 && n ≤ 0xFE) ||
                (n ≥ 0x3B1 && n ≤ 0x3C1) || (n ≥ 0x3C3 && n ≤ 0x3CB) ||
                (n ≥ 0x430 && n ≤ 0x44F) then n-32
    else if n ≥ 0x450 && n ≤ 0x45F then n-80
    else if n == 0xFF then 0x178 else if n == 0x131 then 0x49 else if n == 0x3C2 then 0x3A3
    else if ((n ≥ 0x100 && n ≤ 0x12F) || (n ≥ 0x132 && n ≤ 0x137) ||
            (n ≥ 0x14A && n ≤ 0x177)) && n%2 == 1 then n-1
    else c.toUpper.toNat
  String.singleton (Char.ofNat k)

private def lowerChar (c : Char) : String :=
  let n := c.toNat
  if n == 0x130 then "i̇" else
  let k := if (n ≥ 0xC0 && n ≤ 0xD6) || (n ≥ 0xD8 && n ≤ 0xDE) ||
                (n ≥ 0x391 && n ≤ 0x3A1) || (n ≥ 0x3A3 && n ≤ 0x3AB) ||
                (n ≥ 0x410 && n ≤ 0x42F) then n+32
    else if n ≥ 0x400 && n ≤ 0x40F then n+80
    else if n == 0x178 then 0xFF else if n == 0x1E9E then 0xDF
    else if ((n ≥ 0x100 && n ≤ 0x12F) || (n ≥ 0x132 && n ≤ 0x137) ||
            (n ≥ 0x14A && n ≤ 0x177)) && n%2 == 0 then n+1
    else c.toLower.toNat
  String.singleton (Char.ofNat k)

private def upper (s : String) := String.join (s.toList.map upperChar)
private def lower (s : String) := String.join (s.toList.map lowerChar)

private def offset (v : V) : Except String Nat := do
  let f ← asFloat v
  if f < 0 || !f.isFinite then throw ("Expected positive number, found " ++ exprText v)
  return (floatInt f).toNat

private def substring (s a : V) (b : Option V) : Except String V := do
  let cs := (exprText s).toList
  let i ← offset a
  match b with
  | none => return .str (str (cs.drop i))
  | some endVal =>
    let j ← offset endVal
    if j < i then throw ("The 'substring' function failed with the error: end offset (" ++ toString j ++
      ") is less than the start offset (" ++ toString i ++ ")")
    return .str (str ((cs.drop i).take (j - i)))

private def lengthOf : V → Nat
  | .arr xs => xs.length
  | .obj fs => fs.length
  | v => (exprText v).length

private def single (name : String) (v : V) : Except String V := do
  match name with
  | "length" => return .int (lengthOf v)
  | "num" => asNumber v
  | "parseDate" => parseDate (.str (exprText v))
  | "parseHex" =>
    match parseHex? (exprText v) with
    | some n => return .int n
    | none => throw ("The 'parseHex' function failed with the error: invalid hex string -- " ++ exprText v)
  | "isNull" => return .bool (match v with | .null => true | _ => false)
  | "isEmpty" => return .bool (match v with | .null | .str "" => true | _ => false)
  | "isBlank" => return .bool (match v with | .null => true | .str s => s.toList.all isSpace | _ => false)
  | "isNumeric" => return .bool (asNumber? v).isSome
  | "toLowerCase" => return convert (trim (lower (exprText v)))
  | "toUpperCase" => return convert (trim (upper (exprText v)))
  | _ =>
    if let some op := unaryMath name then return V.num (op (← asFloat v))
    throw ("Unknown function " ++ name)

private def applyValues (nowISO name : String) (vs : List V) : Except String V := do
  match name, vs with
  | "concat", args => return .str (String.join (args.map exprText))
  | "contains", [s,needle] => return .bool ((exprText s).contains (exprText needle))
  | "substring", [s,a] => substring s a none
  | "substring", [s,a,b] => substring s a (some b)
  | "now", [] => return .date nowISO
  | _, [x,y] =>
    if let some op := binaryMath name then return V.num (op (← asFloat x) (← asFloat y))
    throw (arityError name (if name == "now" then "0" else "1") 2)
  | _, [x] =>
    if name == "now" then throw (arityError name "0" 1)
    if name == "substring" then throw (arityError name "2 or 3" 1)
    if name == "contains" || (binaryMath name).isSome then throw (arityError name "2" 1)
    single name x
  | _, _ =>
    let n := if name == "now" then "0" else if name == "substring" then "2 or 3"
       else if name == "contains" || (binaryMath name).isSome then "2" else "1"
    throw (arityError name n vs.length)

def makeCall (nowISO name : String) (args : List Eval) : Except Diag Eval :=
  if !known name then .error (Diag.plain ("Unknown function " ++ name)) else
  if name == "if" then
    match args with
    | [cond,yes,no] => .ok fun row => do
      if ← toBool (← cond row) then yes row else no row
    | _ => .ok fun _ => .error (arityError name "3" args.length)
  else
    .ok fun row => do applyValues nowISO name (← args.mapM (fun e => e row))

end Ag.ExprFns
