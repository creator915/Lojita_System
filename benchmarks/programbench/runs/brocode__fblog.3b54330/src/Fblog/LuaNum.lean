import Std.Data.TreeMap.Basic
namespace Fblog.LuaNum

inductive N where
  | i (v : Int)
  | f (v : Float)
  deriving Inhabited

def modulus : Int := 18446744073709551616
def upper : Int := 9223372036854775808
def signed (v : Int) := (v + upper) % modulus - upper
def inRange (v : Int) : Bool := -upper ≤ v && v < upper

def natFloat (n : Nat) : Float := (UInt64.ofNat n).toFloat
def intFloat (n : Int) : Float := if n < 0 then -(natFloat n.natAbs) else natFloat n.natAbs
def N.toF : N → Float | .i n => intFloat n | .f x => x

def digVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.isAlpha then c.toLower.toNat - 97 + 10 else 100

def parseDigits (b : Nat) (cs : List Char) : Option Nat :=
  cs.foldlM (fun n c => if digVal c < b then some (n*b + digVal c) else none) 0

def parseIntBase (s : String) (b : Nat) : Option Int := do
  if b < 2 || b > 36 then none else
  let chars := s.trimAscii.toString.toList
  let (neg, ds) := match chars with | '-'::t => (true,t) | '+'::t => (false,t) | _ => (false,chars)
  if ds.isEmpty then none else
  let v ← parseDigits b ds
  return signed (if neg then -(v : Int) else (v : Int))

def splitAtChar (p : Char → Bool) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c::t => if p c then ([], some t)
            else let (a,b) := splitAtChar p t; (c::a,b)

def decExp (cs : List Char) : Option Int := do
  let (neg,ds) := match cs with | '-'::t => (true,t) | '+'::t => (false,t) | _ => (false,cs)
  if ds.isEmpty then none else
  let n ← parseDigits 10 ds
  return if neg then -(n : Int) else (n : Int)

/-- Convert a finite rational to a double, rounding the binary significand to nearest, ties to even. -/
def ratioFloat (num den : Nat) (neg : Bool) : Float := Id.run do
  let signBit : Nat := if neg then 2^63 else 0
  if num == 0 then return Float.ofBits (UInt64.ofNat signBit)
  let nbits : Int := (num.log2 : Int) - (den.log2 : Int)
  let smaller := if nbits < 0 then num * 2^nbits.natAbs < den else num < den * 2^nbits.toNat
  let exponent := if smaller then nbits-1 else nbits
  if exponent > 1023 then return Float.ofBits (UInt64.ofNat (signBit + 2047 * 2^52))
  if exponent < -1075 then return Float.ofBits (UInt64.ofNat signBit)
  let shift := (52 : Int) - max exponent (-1022)
  let top := num * 2^shift.toNat
  let bot := den * 2^(-shift).toNat
  let q := top / bot
  let r := 2 * (top % bot)
  let m := if r > bot || (r == bot && q % 2 == 1) then q+1 else q
  let mag := if exponent < -1022 then m else (exponent+1023).toNat * 2^52 + m - 2^52
  return Float.ofBits (UInt64.ofNat (signBit + mag))

def read (s : String) : Option N := do
  let chars := s.trimAscii.toString.toList
  let (neg, ds) := match chars with | '-'::t => (true,t) | '+'::t => (false,t) | _ => (false,chars)
  let (hex, body) := match ds with
    | '0'::x::t => if x.toLower == 'x' then (true, t) else (false, ds)
    | _ => (false,ds)
  let (mant, exp?) := splitAtChar (fun c => c.toLower == (if hex then 'p' else 'e')) body
  let (whole, frac?) := splitAtChar (· == '.') mant
  let b := if hex then 16 else 10
  let frac := frac?.getD []
  let ds := whole ++ frac
  if ds.isEmpty then none else
  let v ← parseDigits b ds
  let z : Int := if neg then -(v : Int) else (v : Int)
  if frac?.isNone && exp?.isNone && (hex || inRange z) then return .i (signed z)
  let e ← match exp? with | none => some 0 | some cs => decExp cs
  let power := e - (frac.length * (if hex then 4 else 1) : Nat)
  let base := if hex then 2 else 10
  if v == 0 || power < -((ds.length * 4 + 1100 : Nat) : Int) then return .f (ratioFloat 0 1 neg)
  if power > 1100 then return .f (Float.ofBits (if neg then 0xfff0000000000000 else 0x7ff0000000000000))
  return .f (ratioFloat (v * base ^ power.toNat) (base ^ (-power).toNat) neg)

def parts (x : Float) : Bool × Nat × Nat :=
  let bits := x.toBits.toNat
  (bits ≥ 2^63, bits / 2^52 % 2048, bits % 2^52)

def magnitude (e m : Nat) : Nat × Nat :=
  let a := if e == 0 then m else m+2^52
  let k : Int := (max e 1 : Nat) - (1075 : Int)
  (a * 2^k.toNat, 2^(-k).toNat)

def integer? : N → Option Int
  | .i n => some n
  | .f x => Id.run do
    let (neg,e,m) := parts x
    if e == 2047 then return none
    let (a,b) := magnitude e m
    if a % b != 0 then return none
    let n : Int := if neg then -((a/b : Nat) : Int) else (a/b : Nat)
    return if inRange n then some n else none

def intCmpFloat (n : Int) (x : Float) : Option Ordering := Id.run do
  let (neg,e,m) := parts x
  if e == 2047 then return if m != 0 then none else some (if neg then .gt else .lt)
  let (a,b) := magnitude e m
  return some (compare (n * b) (if neg then -(a : Int) else (a : Int)))

def cmp : N → N → Option Ordering
  | .i a, .i b => some (compare a b)
  | .i a, .f b => intCmpFloat a b
  | .f a, .i b => (intCmpFloat b a).map Ordering.swap
  | .f a, .f b => if a < b then some .lt else if a == b then some .eq
                  else if a > b then some .gt else none

def op (ii : Int → Int → Int) (ff : Float → Float → Float) : N → N → N
  | .i a, .i b => .i (signed (ii a b))
  | a, b => .f (ff a.toF b.toF)

def zeros (count : Nat) : String := String.ofList (List.replicate count '0')

def formatF (x : Float) : String := Id.run do
  let (neg,e,m) := parts x
  let sg := if neg then "-" else ""
  if e == 2047 then return sg ++ (if m == 0 then "inf" else "nan")
  if e == 0 && m == 0 then return sg ++ "0.0"
  let (a,b) := magnitude e m
  let k0 : Int := ((toString a).length : Int) - (toString b).length
  let below := if k0 ≥ 0 then a < b * 10^k0.toNat else a * 10^k0.natAbs < b
  let k := if below then k0-1 else k0
  let d := 13-k
  let top := a * 10^d.toNat
  let bot := b * 10^(-d).toNat
  let q := top/bot
  let r := 2*(top%bot)
  let q := if r > bot || (r == bot && q%2 == 1) then q+1 else q
  let (ds,k) := if q == 10^14 then ("10000000000000", k+1) else (toString q,k)
  let cs := (ds.toList.reverse.dropWhile (· == '0')).reverse
  if k < -4 || k ≥ 14 then
    let d0 := String.ofList (cs.take 1)
    let tail := if cs.length > 1 then "." ++ String.ofList (cs.drop 1) else ""
    let ep := toString k.natAbs
    return sg ++ d0 ++ tail ++ "e" ++ (if k < 0 then "-" else "+") ++ zeros (2-ep.length) ++ ep
  if k < 0 then return sg ++ "0." ++ zeros (k.natAbs-1) ++ String.ofList cs
  let n := k.toNat+1
  if n ≥ cs.length then return sg ++ String.ofList cs ++ zeros (n-cs.length) ++ ".0"
  return sg ++ String.ofList (cs.take n) ++ "." ++ String.ofList (cs.drop n)

def showN : N → String | .i n => toString n | .f x => formatF x

end Fblog.LuaNum
