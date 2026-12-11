import LJ.Types
namespace LJ.Numeric
open LJ.Types

def word (n : Int) (w : Nat) : Nat := (n % (2^w : Int)).toNat

def signed (n w : Nat) : Int :=
  if n < 2^(w-1) then n else (n : Int) - 2^w

-- Round only once, including subnormals, using the quotient's low bit at ties.
def rounded (a b : Nat) : Nat :=
  let q := a / b
  let t := 2 * (a % b)
  if t > b || (t == b && q % 2 == 1) then q+1 else q

def scale (a b base : Nat) (e : Int) : Nat × Nat :=
  if e < 0 then (a, b * base^e.natAbs) else (a * base^e.toNat, b)

def infinity : Float := Float.ofBits 0x7ff0000000000000

def ratioFloat (a b : Nat) : Float := Id.run do
  if a == 0 then return 0
  let k := (a.log2 : Int) - b.log2
  let (n,d) := scale a b 2 (-k)
  let e := max (-1022) (if n < d then k-1 else k)
  if e > 1023 then return infinity
  let (u,v) := scale a b 2 (52-e)
  -- A carry from the rounded significand increments the exponent field.
  return Float.ofBits (((e+1022).toNat * 2^52 + rounded u v).toUInt64)

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else 99

def digits (cs : List Char) (base : Nat := 10) :=
  cs.foldl (fun n c => n * base + digit c) 0

def takeSign : List Char → Bool × List Char
  | '-'::xs => (true,xs)
  | '+'::xs => (false,xs)
  | xs => (false,xs)

def readExp (cs : List Char) (marker : Char) (limit : Nat) : Option Int := do
  if cs.isEmpty then return 0
  guard (cs.head? == some marker)
  let (neg, ds) := takeSign cs.tail
  guard (!ds.isEmpty && ds.all Char.isDigit)
  let n := ds.foldl (fun n c => min limit (n*10 + digit c)) 0
  return if neg then -(n : Int) else n

def space (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

def parseReal (s : String) : Option V := do
  let (neg,cs) := takeSign (((s.toLower.toList.dropWhile space).reverse).dropWhile space).reverse
  if cs == "inf".toList || cs == "infinity".toList then
    return .num (if neg then -infinity else infinity)
  if cs == "nan".toList then return .num (Float.ofBits 0x7ff8000000000000)
  let (base,rest) := match cs with
    | '0'::'x'::xs => (16,xs)
    | '0'::'b'::xs => (2,xs)
    | _ => (10,cs)
  let ok := fun c => digit c < base
  let whole := rest.takeWhile ok
  let suffix := rest.dropWhile ok
  if suffix == ['l','l'] || suffix == ['u','l','l'] || suffix == ['l','l','u'] then
    guard (!whole.isEmpty)
    let radix := if base == 10 && whole.head? == some '0' then 8 else base
    guard (whole.all (fun c => digit c < radix))
    let n := digits whole radix
    guard (n < 2^64)
    let m := word (if neg then -(n : Int) else n) 64
    let unsigned := suffix.length == 3
    return .int64 (if unsigned then m else signed m 64) unsigned
  if base == 2 then
    guard (!whole.isEmpty && suffix.isEmpty && whole.length ≤ 64)
    let f := ratioFloat (digits whole 2) 1
    return .num (if neg then -f else f)
  let (frac,tail) := match suffix with
    | '.'::xs => (xs.takeWhile ok, xs.dropWhile ok)
    | _ => ([],suffix)
  guard (!whole.isEmpty || !frac.isEmpty)
  let hex := base == 16
  let e ← readExp tail (if hex then 'p' else 'e') (4*rest.length + 1200)
  let m := digits (whole ++ frac) base
  let shift := e - (if hex then 4 else 1) * (frac.length : Int)
  let (a,b) := scale m 1 (if hex then 2 else 10) shift
  let f := ratioFloat a b
  return .num (if neg then -f else f)

def parseNum (s : String) : Option V := do
  if s.endsWith "i" || s.endsWith "I" then
    let .num n ← parseReal (s.dropEnd 1).toString | none
    return .complex 0 n
  parseReal s

def asFloat : V → Option Float
  | .num f => some f
  | .int64 n _ => some (Float.ofInt n)
  | .str s => match parseNum s with
    | some (.num f) => some f
    | _ => none
  | _ => none

def repeatChar (c : Char) (k : Nat) := String.ofList (List.replicate k c)

def zpad (s : String) (n : Nat) := repeatChar '0' (n-s.length) ++ s

def ratio (x : Float) : Nat × Nat :=
  let bits := x.abs.toBits.toNat
  let exp : Nat := bits / 2^52
  let frac := bits % 2^52
  if exp == 0 then (frac, 2^1074)
  else scale (2^52 + frac) 1 2 ((exp : Int) - 1075)

def expo (c : String) (e : Int) : String :=
  c ++ (if e < 0 then "-" else "+") ++ zpad (toString e.natAbs) (if c == "p" then 1 else 2)

-- Move the radix point to 'atPos' in the already-rounded digit string.
def pointAt (s : String) (atPos : Int) (trim alt : Bool) : String :=
  let cs := s.toList
  let k := atPos.toNat
  let lhs := if k == 0 then "0" else
    String.ofList (cs.take k) ++ repeatChar '0' (k-cs.length)
  let rhs := List.replicate (-atPos).toNat '0' ++ cs.drop k
  let tail := if trim then (rhs.reverse.dropWhile (· == '0')).reverse else rhs
  if tail.isEmpty && !alt then lhs else lhs ++ "." ++ String.ofList tail

def decimal (x : Float) (c : Char) (prec : Nat) (alt : Bool) : String := Id.run do
  let (a,b) := ratio x
  if c == 'f' then
    let s := toString (rounded (a * 10^prec) b)
    return pointAt s ((s.length : Int) - prec) false alt
  let g := c == 'g'
  let p := if g then max prec 1 else prec+1
  let k := ((toString a).length : Int) - (toString b).length
  let (u,v) := scale a b 10 (-k)
  let e := if a == 0 then 0 else if u < v then k-1 else k
  let (n,d) := scale a b 10 ((p : Int)-1-e)
  let q := rounded n d
  let carry := q ≥ 10^p
  let e := if carry then e+1 else e
  let s := zpad (toString (if carry then q/10 else q)) p
  if g && e ≥ -4 && e < (p : Int) then
    return pointAt s (e+1) (!alt) alt
  return pointAt s 1 (g && !alt) alt ++ expo "e" e

def hexFloat (x : Float) (prec : Option Nat) (alt : Bool) : String :=
  let (n,d) := ratio x
  let e := if n == 0 then 0 else (n.log2 : Int) - d.log2
  let p := prec.getD 13
  let (a,b) := scale n d 2 (4*(p : Int)-e)
  let s := zpad (String.ofList (Nat.toDigits 16 (rounded a b))) (p+1)
  pointAt s 1 prec.isNone alt ++ expo "p" e

structure Fmt where
  conv : Char
  flags : List Char := []
  width : Nat := 0
  prec : Option Nat := none

def readFmt (spec : String) : Fmt :=
  let cs := spec.toList.drop 1
  let flag := fun c => ['-','+',' ','#','0'].contains c
  let rest := cs.dropWhile flag
  let p := match rest.dropWhile Char.isDigit with
    | '.'::xs => some (min 999 (digits (xs.takeWhile Char.isDigit)))
    | _ => none
  { conv := cs.getLast?.getD 'g', flags := cs.takeWhile flag,
    width := min 999 (digits (rest.takeWhile Char.isDigit)), prec := p }

def Fmt.pad (f : Fmt) (pre body : String) (zero : Bool) : String :=
  let k := f.width - pre.length - body.length
  if f.flags.contains '-' then pre ++ body ++ repeatChar ' ' k
  else if zero && f.flags.contains '0' then pre ++ repeatChar '0' k ++ body
  else repeatChar ' ' k ++ pre ++ body

def Fmt.sign (f : Fmt) (neg : Bool) : String :=
  if neg then "-" else if f.flags.contains '+' then "+"
  else if f.flags.contains ' ' then " " else ""

def floatFmt (f : Fmt) (x : Float) : String :=
  let c := f.conv.toLower
  let upper := fun (s : String) => if c != f.conv then s.toUpper else s
  let sign := f.sign (x.toBits.toNat ≥ 2^63 && !x.isNaN)
  let alt := f.flags.contains '#'
  if x.isInf || x.isNaN then f.pad sign (upper (if x.isInf then "inf" else "nan")) false
  else if c == 'a' then f.pad (sign ++ upper "0x") (upper (hexFloat x f.prec alt)) true
  else f.pad sign (upper (decimal x c (f.prec.getD 6) alt)) true

def showNum (x : Float) : String :=
  if x.abs < 1.0e14 && x == x.floor && x.toBits != 0x8000000000000000 then
    toString x.toInt64.toInt
  else floatFmt { conv := 'g', prec := some 14 } x

def formatNum (spec : String) (v : V) : String := Id.run do
  let f := readFmt spec
  let c := f.conv.toLower
  let x := (asFloat v).getD 0
  if ['a','e','f','g'].contains c then return floatFmt f x
  let n := match v with
    | .int64 n _ => n
    | _ => if x ≥ 9223372036854775808.0 then (x.toUInt64.toNat : Int) else x.toInt64.toInt
  if c == 'c' then return f.pad "" (String.singleton (Char.ofNat (word n 8))) false
  let isSigned := c == 'd' || c == 'i'
  let m := if isSigned then signed (word n 64) 64 else (word n 64 : Int)
  let radix := if c == 'x' then 16 else if c == 'o' then 8 else 10
  let s := if m == 0 && f.prec == some 0 then ""
    else zpad (String.ofList (Nat.toDigits radix m.natAbs)) (f.prec.getD 0)
  let upper := f.conv == 'X'
  let pre := if isSigned then f.sign (m < 0)
    else if !f.flags.contains '#' then ""
    else if c == 'x' && m != 0 then (if upper then "0X" else "0x")
    else if c == 'o' && !s.startsWith "0" then "0" else ""
  return f.pad pre (if upper then s.toUpper else s) f.prec.isNone

def mathNames : List String :=
  ["abs", "acos", "asin", "atan", "atan2", "ceil", "cos", "cosh", "deg", "exp",
   "floor", "fmod", "frexp", "ldexp", "log", "log10", "max", "min", "modf",
   "pow", "rad", "sin", "sinh", "sqrt", "tan", "tanh"]

def bitNames : List String :=
  ["tobit", "tohex", "bnot", "bor", "band", "bxor", "lshift", "rshift",
   "arshift", "rol", "ror", "bswap"]

def names : List String :=
  mathNames.map ("math." ++ ·) ++ bitNames.map ("bit." ++ ·)

def number (name : String) (args : Vs) (i : Nat) : Except String Float :=
  match asFloat (arg args i) with
  | some x => .ok x
  | none =>
    let got := (args[i]?.map V.ty).getD "no value"
    .error s!"bad argument #{i+1} to '{name}' (number expected, got {got})"

def signedMag (x y : Float) : Float :=
  if x.toBits.toNat ≥ 2^63 then -y.abs else y.abs

-- Integer remainder in common binary units avoids overflow of x/y.
def fmod (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then infinity - infinity
  else if y.isInf || x.abs < y.abs then x
  else
    let (a,b) := ratio x
    let (c,d) := ratio y
    signedMag x (ratioFloat ((a*d) % (b*c)) (b*d))

def mathLib (name : String) (args : Vs) : Result := do
  let x ← number name args 0
  if name == "frexp" then
    let (m,e) := if x.isInf || x.isNaN then (x,0) else x.frExp
    return [.num m, V.int e]
  if name == "modf" then
    let n := signedMag x x.abs.floor
    return [.num n, .num (signedMag x (if x.isInf then 0 else x-n))]
  if name == "min" || name == "max" then
    let mut best := x
    let mut i := 1
    for v in args.tail do
      let y ← match asFloat v with
        | some y => pure y
        | none => number name args i
      if (if name == "min" then y < best else y > best) then best := y
      i := i+1
    return [.num best]
  if ["atan2","pow","ldexp","fmod"].contains name ||
      (name == "log" && arg args 1 != .nil) then
    let y ← number name args 1
    let z := match name with
      | "atan2" => x.atan2 y
      | "pow" => x.pow y
      | "ldexp" => x.scaleB (signed (word y.toInt64.toInt 32) 32)
      | "fmod" => fmod x y
      | _ => if y == 2 then x.log2 else if y == 10 then x.log10 else x.log / y.log
    return [.num z]
  let pi : Float := 3.14159265358979323846
  let z := match name with
    | "abs" => x.abs
    | "acos" => x.acos
    | "asin" => x.asin
    | "atan" => x.atan
    | "ceil" => x.ceil
    | "cos" => x.cos
    | "cosh" => x.cosh
    | "deg" => x * (180/pi)
    | "exp" => x.exp
    | "floor" => x.floor
    | "log" => x.log
    | "log10" => x.log10
    | "rad" => x * (pi/180)
    | "sin" => x.sin
    | "sinh" => x.sinh
    | "sqrt" => x.sqrt
    | "tan" => x.tan
    | "tanh" => x.tanh
    | _ => x
  return [.num z]

-- BitOp's double-to-word conversion uses the rounded low 32 mantissa bits.
def tobit (x : Float) : Nat :=
  (x + 6755399441055744.0).toBits.toUInt32.toNat

def bitArg (name : String) (args : Vs) (i w : Nat) (v : V) : Except String Nat := do
  if let .int64 n _ := v then return word n w
  let x ← match asFloat v with
    | some x => pure x
    | none => number name args i
  if w == 32 then return tobit x
  if x ≥ 9223372036854775808.0 then return x.toUInt64.toNat
  return word x.toInt64.toInt 64

def bitResult (x w : Nat) (unsigned : Bool) : V :=
  let n := x % (2^w)
  if w == 32 then V.int (signed n 32)
  else .int64 (if unsigned then n else signed n 64) unsigned

def bitLib (name : String) (args : Vs) : Result := do
  let fold := ["bor","band","bxor"].contains name
  let vals := if fold then args else args.take 1
  let wide := name != "tobit" && vals.any (fun | .int64 .. => true | _ => false)
  let unsigned := vals.any (fun | .int64 _ u => u | _ => false)
  let w := if wide then 64 else 32
  let out := fun x => [bitResult x w unsigned]
  let x ← bitArg name args 0 w (arg args)
  if fold then
    let mut z := x
    let mut i := 1
    for v in args.tail do
      let y ← bitArg name args i w v
      z := match name with
        | "band" => z &&& y
        | "bor" => z ||| y
        | _ => z ^^^ y
      i := i+1
    return out z
  if name == "tobit" then return out x
  if name == "bnot" then return out (2^w - 1 - x)
  if name == "bswap" then
    let mut z := 0
    for i in [:w/8] do z := 256*z + (x >>> (8*i)) % 256
    return out z
  if name == "tohex" then
    let n ← if arg args 1 == .nil then pure (Int.ofNat (w/4))
      else do pure (signed (← bitArg name args 1 32 (arg args 1)) 32)
    let count := min n.natAbs (w/4)
    if count == 0 then return [.str ""]
    let s := zpad (String.ofList (Nat.toDigits 16 (x % (16^count)))) count
    return [.str (if n < 0 then s.toUpper else s)]
  let k := (← bitArg name args 1 32 (arg args 1)) % w
  let z := match name with
    | "lshift" => x <<< k
    | "rshift" => x >>> k
    | "arshift" => word (signed x w / 2^k) w
    | "rol" => (x <<< k) ||| (x >>> (w-k))
    | _ => (x >>> k) ||| (x <<< (w-k))
  return out z

def lib (name : String) (args : Vs) : Result :=
  let op := String.ofList (name.toList.dropWhile (· != '.')).tail
  if name.startsWith "math." && mathNames.contains op then mathLib op args
  else if name.startsWith "bit." && bitNames.contains op then bitLib op args
  else .error ("unknown function '" ++ name ++ "'")

end LJ.Numeric
