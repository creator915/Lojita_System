import Jq.Types
namespace Jq.Ops
open Jq.Types

-- A decimal stores its non-leading-zero digits and the power of ten
-- multiplying them. The exponent is not expanded during comparison.
private structure Dec where
  neg : Bool
  digits : String
  power : Int

private def readDec (s : String) : Dec :=
  let neg := s.startsWith "-"
  let cs := if neg || s.startsWith "+" then s.toList.drop 1 else s.toList
  let m := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let e := cs.drop (m.length + 1)
  let ex := ((String.ofList (e.dropWhile (· == '+'))).toInt?).getD 0
  let whole := m.takeWhile (· != '.')
  let part := m.drop (whole.length + 1)
  let ds := (whole ++ part).dropWhile (· == '0')
  ⟨neg, String.ofList ds, ex - part.length⟩

private def Dec.point (d : Dec) : Int := d.power + d.digits.length

private def special (s : String) : Bool :=
  s.endsWith "Infinity" || s.endsWith "NaN" || s.endsWith "inf" || s.endsWith "nan"

private def inf : Float := 1.0 / 0.0
private def nanVal : Float := 0.0 / 0.0

private def specialVal (s : String) : Float :=
  if s.endsWith "NaN" || s.endsWith "nan" then nanVal
  else if s.startsWith "-" then -inf else inf

def toInt (j : J) : Int :=
  match j with
  | .num s =>
    if special s then
      if (specialVal s).isNaN then 0 else if s.startsWith "-" then -9223372036854775808 else 9223372036854775807
    else
      let d := readDec s
      if d.digits.isEmpty || d.point <= 0 then 0 else
      -- Bound expansion for pathological exponents used as count arguments.
      if d.power > 1000000 then (if d.neg then -9223372036854775808 else 9223372036854775807) else
      let intPart := ((d.digits.take d.point.toNat).toString.toNat?).getD 0
      let v : Int := Int.ofNat (intPart * 10 ^ d.power.toNat)
      if d.neg then -v else v
  | _ => 0

private def nearest (a b : Nat) : Nat :=
  let q := a / b
  let r := 2 * (a % b)
  if r > b || (r == b && q % 2 == 1) then q+1 else q

private def unit52 : Nat := 4503599627370496

-- Round a positive ratio once, including at the subnormal boundary.
private def ratioFloat (a b : Nat) : Float :=
  if a == 0 then 0.0 else
  let k : Int := Int.ofNat a.log2 - Int.ofNat b.log2
  let e := if a <<< (-k).toNat < b <<< k.toNat then k - 1 else k
  if e > 1023 then inf else
  let p := max e (-1022) - 52
  let m := nearest (a <<< (-p).toNat) (b <<< p.toNat)
  Float.ofBits (UInt64.ofNat ((p + 1074).toNat * unit52 + m))

private def magnitude (d : Dec) : Float :=
  if d.digits.isEmpty || d.point < -323 then 0.0
  else if d.point > 309 then inf
  else
    let m := d.digits.toNat?.getD 0
    if d.power == 0 && m < unit52 then (UInt64.ofNat m).toFloat
    else ratioFloat (m * 10^d.power.toNat) (10^(-d.power).toNat)

def toFloat (j : J) : Float :=
  match j with
  | .num s =>
    if special s then specialVal s else
    let d := readDec s
    let f := magnitude d
    if d.neg then -f else f
  | _ => 0.0

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def formatDigits (m : Nat) (power : Int) : String :=
  let raw := toString m
  let pt : Int := power + raw.length
  let s := String.ofList ((raw.toList.reverse.dropWhile (· == '0')).reverse)
  if pt <= -4 || pt > Int.ofNat s.length + 15 then
    let sig := if s.length == 1 then s else (s.take 1).toString ++ "." ++ (s.drop 1).toString
    let exp := pt - 1
    sig ++ (if exp < 0 then "e-" else "e+") ++
      (if exp.natAbs < 10 then "0" else "") ++ toString exp.natAbs
  else if pt <= 0 then "0." ++ zeros (-pt).toNat ++ s
  else if pt.toNat >= s.length then s ++ zeros (pt.toNat - s.length)
  else (s.take pt.toNat).toString ++ "." ++ (s.drop pt.toNat).toString

-- Look for the shortest decimal inside the rounding interval. For
-- powers of two the lower margin can be smaller than the upper one.
private def shortest (even : Bool) : Nat → Nat → Nat → Nat → Nat → Int → String
  | 0, a, b, _, _, k => formatDigits (nearest a b) k
  | fuel+1, a, b, l, h, k =>
    let q := a / b
    let r := a % b
    let down := r < l || (even && r == l)
    let up := b-r < h || (even && b-r == h)
    if down || up then
      formatDigits (if down && up then nearest a b else if up then q+1 else q) k
    else shortest even fuel (a*10) b (l*10) (h*10) (k-1)

private def finiteString (f : Float) : String :=
  let bits := f.toBits.toNat
  let e := bits / unit52
  let m := bits % unit52 + if e == 0 then 0 else unit52
  if m == 0 then "0" else
  let p : Int := Int.ofNat (max e 1) - 1075
  if p >= -52 && p <= 0 && m % (1 <<< (-p).toNat) == 0 then
    toString (m >>> (-p).toNat)
  else
    let u := 1 <<< p.toNat
    let a := (4 * m) * u
    let b := 4 <<< (-p).toNat
    let t : Int := Int.ofNat (toString a).length - Int.ofNat (toString b).length
    let k := if a * 10^(-t).toNat < b * 10^t.toNat then t-1 else t
    let c := 10^(-k).toNat
    let low := if m == unit52 && e > 1 then u else 2*u
    shortest (m % 2 == 0) 17 (a*c) (b * 10^k.toNat) (low*c) (2*u*c) k

def ofFloat (f : Float) : J :=
  if f.isNaN then .num "NaN" else
  let sign := if f.toBits.toNat >= 9223372036854775808 then "-" else ""
  .num (sign ++ (if f.isInf then "Infinity" else finiteString f.abs))

private def rank : J → Nat
  | .null => 0
  | .bool false => 1
  | .bool true => 2
  | .num _ => 3
  | .str _ => 4
  | .arr _ => 5
  | .obj _ => 6

private def decSign (d : Dec) : Int :=
  if d.digits.isEmpty then 0 else if d.neg then -1 else 1

private def decCmp (x y : Dec) : Ordering :=
  if decSign x != decSign y then compare (decSign x) (decSign y)
  else if x.digits.isEmpty then .eq else
    let c := if x.point != y.point then compare x.point y.point else
      let a := x.digits.length
      let b := y.digits.length
      compare (x.digits ++ zeros (b-a)) (y.digits ++ zeros (a-b))
    if x.neg then c.swap else c

private def numCmp (x y : String) : Ordering :=
  if special x && (specialVal x).isNaN then .lt
  else if special y && (specialVal y).isNaN then .gt
  else if special x || special y then
    let tag := fun s => if !special s then 1 else if s.startsWith "-" then 0 else 2
    compare (tag x) (tag y)
  else if x == y then .eq else decCmp (readDec x) (readDec y)

private def depth : J → Nat
  | .arr xs => xs.foldl (fun h v => max h (depth v + 1)) 0
  | .obj kv => kv.foldl (fun h p => max h (depth p.2 + 1)) 0
  | _ => 0
termination_by j => sizeOf j
decreasing_by
  all_goals
    have hz := List.sizeOf_lt_of_mem (by assumption)
    try cases p
    simp_all
    omega

private def lex {α : Type} (f : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a::as, b::bs =>
    match f a b with
    | .eq => lex f as bs
    | o => o

private def cmpAt : Nat → J → J → Ordering
  | 0, x, y => compare (rank x) (rank y)
  | n+1, x, y =>
    match x, y with
    | .num a, .num b => numCmp a b
    | .str a, .str b => compare a b
    | .arr a, .arr b => lex (cmpAt n) a b
    | .obj a, .obj b =>
      let xs := a.mergeSort (fun p q => p.1 <= q.1)
      let ys := b.mergeSort (fun p q => p.1 <= q.1)
      match lex (fun p q => compare p.1 q.1) xs ys with
      | .eq => lex (fun p q => cmpAt n p.2 q.2) xs ys
      | o => o
    | _, _ => compare (rank x) (rank y)

def cmp (x y : J) : Ordering := cmpAt (depth x + 1) x y

def equal (x y : J) : Bool := cmp x y == .eq

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def escape (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n == 8 then "\\b" else if n == 12 then "\\f" else
    if n < 32 || n == 127 then "\\u00" ++ String.ofList [hexChar (n/16), hexChar (n%16)]
    else String.singleton c

private def quoted (s : String) : String :=
  "\"" ++ String.join ((s.take 16).toString.toList.map escape) ++ "\""

private def compact : Nat → J → String
  | 0, _ => "..."
  | _+1, .null => "null"
  | _+1, .bool b => toString b
  | _+1, .num s =>
    if special s then
      if (specialVal s).isNaN then "null" else
      (if s.startsWith "-" then "-" else "") ++ "1.7976931348623157e+308"
    else s
  | _+1, .str s => quoted s
  | n+1, .arr xs => "[" ++ String.intercalate "," ((xs.take 16).map (compact n)) ++ "]"
  | n+1, .obj xs => "{" ++ String.intercalate ","
      ((xs.take 16).map fun p => quoted p.1 ++ ":" ++ compact n p.2) ++ "}"

private def preview (j : J) : String :=
  let s := compact 16 j
  if s.utf8ByteSize <= 14 then s else (s.take 11).toString ++ "..."

def describe (j : J) : String := j.kind ++ " (" ++ preview j ++ ")"

private def pairError (x y : J) (msg : String) : Except String J :=
  .error (describe x ++ " and " ++ describe y ++ " " ++ msg)

private def merge (a b : List (String × J)) : J :=
  .obj (b.foldl (fun acc p => putField acc p.1 p.2) a)

private def mergeDeep : Nat → J → J → J
  | 0, _, b => b
  | n+1, .obj a, .obj b =>
    .obj (b.foldl (fun acc p =>
      let old := (acc.lookup p.1).getD .null
      putField acc p.1 (mergeDeep n old p.2)) a)
  | _+1, _, b => b

private def add (x y : J) : Except String J :=
  match x, y with
  | .null, v | v, .null => .ok v
  | .num _, .num _ => .ok (ofFloat (toFloat x + toFloat y))
  | .arr a, .arr b => .ok (.arr (a ++ b))
  | .str a, .str b => .ok (.str (a ++ b))
  | .obj a, .obj b => .ok (merge a b)
  | _, _ => pairError x y "cannot be added"

private def sub (x y : J) : Except String J :=
  match x, y with
  | .num _, .num _ => .ok (ofFloat (toFloat x - toFloat y))
  | .arr a, .arr b => .ok (.arr (a.filter fun v => !(b.any (equal v))))
  | _, _ => pairError x y "cannot be subtracted"

private def copies (s : String) : Nat → Nat → String
  | 0, _ => ""
  | n+1, k =>
    let t := copies s n (k/2)
    if k % 2 == 0 then t ++ t else t ++ t ++ s

-- Integral part of a binary64, without going through its decimal spelling.
private def truncFloat (f : Float) : Int :=
  if !f.isFinite then 0 else
  let bits := f.abs.toBits.toNat
  let e := Int.ofNat (bits / unit52) - 1075
  let v := Int.ofNat (((unit52 + bits % unit52) <<< e.toNat) >>> (-e).toNat)
  if f < 0 then -v else v

private def repeatStr (s : String) (y : J) : Except String J :=
  let n := toFloat y
  if n.isNaN || n < 0 then .ok .null
  else if n > 2147483647.0 || n * (UInt64.ofNat s.utf8ByteSize).toFloat > 2147483647.0 then
    .error "Repeat string result too long"
  else
    let k := (truncFloat n).toNat
    .ok (.str (copies s (k.log2 + 1) k))

private def mul (x y : J) : Except String J :=
  match x, y with
  | .num _, .num _ => .ok (ofFloat (toFloat x * toFloat y))
  | .str a, .num _ => repeatStr a y
  | .num _, .str b => repeatStr b x
  | .obj _, .obj _ => .ok (mergeDeep (depth y + 1) x y)
  | _, _ => pairError x y "cannot be multiplied"

private def divide (x y : J) : Except String J :=
  match x, y with
  | .num _, .num _ =>
    if toFloat y == 0 then pairError x y "cannot be divided because the divisor is zero"
    else .ok (ofFloat (toFloat x / toFloat y))
  | .str s, .str sep =>
    if s.isEmpty then .ok (.arr [])
    else if sep.isEmpty then .ok (.arr (s.toList.map (fun c => .str (String.singleton c))))
    else .ok (.arr ((s.splitOn sep).map J.str))
  | _, _ => pairError x y "cannot be divided"

private def asLong (f : Float) : Int :=
  if f >= 9223372036854775808.0 then 9223372036854775807
  else if f <= -9223372036854775808.0 then -9223372036854775808
  else truncFloat f

private def modulo (x y : J) : Except String J :=
  match x, y with
  | .num _, .num _ =>
    let a := toFloat x
    let b := toFloat y
    let d := asLong b
    if a.isNaN || b.isNaN then .ok (.num "NaN")
    else if d == 0 then pairError x y "cannot be divided (remainder) because the divisor is zero"
    else .ok (ofFloat (toFloat (jint ((asLong a).tmod d))))
  | _, _ => pairError x y "cannot be divided (remainder)"

def binary (op : String) (x y : J) : Except String J :=
  match op with
  | "+" => add x y
  | "-" => sub x y
  | "*" => mul x y
  | "/" => divide x y
  | "%" => modulo x y
  | "==" => .ok (.bool (equal x y))
  | "!=" => .ok (.bool (!equal x y))
  | "<" => .ok (.bool (cmp x y == .lt))
  | "<=" => .ok (.bool (cmp x y != .gt))
  | ">" => .ok (.bool (cmp x y == .gt))
  | ">=" => .ok (.bool (cmp x y != .lt))
  | _ => .error ("Unknown operator " ++ op)

private def cutPoint (len : Nat) (v : J) (upper : Bool) : Nat :=
  let x := toFloat v
  let limit := (UInt64.ofNat len).toFloat
  if v.isNull || x.isNaN then (if upper then len else 0) else
    let i := if x < 0.0 then limit + x else x
    if i >= limit then len else if i <= 0.0 then 0 else
    (truncFloat (if upper then i.ceil else i.floor)).toNat

private def sliceable : J → Bool
  | .num _ | .null => true
  | _ => false

def slice (base lo hi : J) : Except String J :=
  if base.isNull then .ok .null else
  let len := match base with
    | .str s => s.length
    | .arr a => a.length
    | _ => 0
  let start := cutPoint len lo false
  let count := cutPoint len hi true - start
  let bad := !sliceable lo || !sliceable hi
  match base with
  | .arr xs =>
    if bad then .error "Array/string slice indices must be integers"
    else .ok (.arr ((xs.drop start).take count))
  | .str s =>
    if bad then .error "Array/string slice indices must be integers"
    else .ok (.str ((s.drop start).take count).toString)
  | _ => .error ("Cannot index " ++ base.kind ++ " with object")

private def matchesAt : List J → List J → Bool
  | _, [] => true
  | [], _::_ => false
  | x::xs, y::ys => equal x y && matchesAt xs ys

private def findAll (pat : List J) : List J → Nat → List J → List J
  | [], _, acc => acc.reverse
  | x::xs, i, acc =>
    let acc := if matchesAt (x::xs) pat then jnat i :: acc else acc
    findAll pat xs (i+1) acc

private def atNumber (xs : List J) (k : J) : J :=
  let f := toFloat k
  if !f.isFinite then .null else
  let i := truncFloat f
  let idx := if i < 0 then i + xs.length else i
  if idx < 0 then .null else xs[idx.toNat]?.getD .null

def index (base key : J) : Except String J :=
  match base, key with
  | .null, .str _ | .null, .num _ | .null, .obj _ => .ok .null
  | .obj _, .str k => .ok (base.get k)
  | .arr xs, .num _ => .ok (atNumber xs key)
  | .arr xs, .arr pat => .ok (.arr (if pat.isEmpty then [] else findAll pat xs 0 []))
  | .arr _, .obj kv | .str _, .obj kv =>
    if !(kv.any (fun p => p.1 == "start" || p.1 == "end")) then
      .error "Expected start and end keys for array slice"
    else slice base (key.get "start") (key.get "end")
  | _, .str _ => .error ("Cannot index " ++ base.kind ++ " with string " ++ preview key)
  | _, _ => .error ("Cannot index " ++ base.kind ++ " with " ++ key.kind)

private def signBits : Nat := 9223372036854775808

private def copySign (x y : Float) : Float :=
  if y.toBits.toNat >= signBits then -x.abs else x.abs

private def nextToward (x y : Float) : Float :=
  if x.isNaN || y.isNaN then nanVal
  else if x == y then y
  else if x == 0 then copySign (Float.ofBits 1) y
  else if (x < y) == (x > 0) then Float.ofBits (x.toBits + 1)
  else Float.ofBits (x.toBits - 1)

private def roundEven (x : Float) : Float :=
  let n := x.abs.floor
  let r := x.abs - n
  copySign (if r > 0.5 || (r == 0.5 && (truncFloat n) % 2 != 0) then n + 1 else n) x

private def hypot (x y : Float) : Float :=
  if x.isInf || y.isInf then inf else
  if x.isNaN || y.isNaN then nanVal else
  let h := max x.abs y.abs
  let l := min x.abs y.abs
  if h == 0 then 0.0 else
    let k := -h.frExp.2
    let a := h.scaleB k
    let b := l.scaleB k
    (a*a+b*b).sqrt.scaleB (-k)

-- Represent finite magnitudes as integer multiples of the least subnormal.
private def units (x : Float) : Nat :=
  let t := x.abs.toBits.toNat
  let e := t / unit52
  if e == 0 then t else (unit52 + t % unit52) <<< (e-1)

private def signedUnits (x : Float) : Int :=
  let n := Int.ofNat (units x)
  if x < 0 then -n else n

-- Exact product and sum at the common scale 2^-2148, one final rounding.
private def fused (a b c : Float) : Float :=
  if !a.isFinite || !b.isFinite then a*b+c
  else if !c.isFinite then c
  else if a == 0 || b == 0 then a*b+c
  else
    let r := signedUnits a * signedUnits b + signedUnits c * Int.ofNat (1 <<< 1074)
    let m := ratioFloat r.natAbs (1 <<< 2148)
    if r < 0 then -m else m

private def remFloat (x y : Float) (useNearest : Bool) : Float :=
  if !x.isFinite || y.isNaN || y == 0 then nanVal else
  if y.isInf then x else
  let a := units x
  let b := units y
  let q := if useNearest then nearest a b else a/b
  let r := Int.ofNat a - Int.ofNat (q*b)
  let f := copySign (ratioFloat r.natAbs (1 <<< 1074)) x
  if r < 0 then -f else f

private def logPlusOne (x : Float) : Float :=
  let u := 1+x
  if u == 1 then x
  else if x.abs > 0.5 then u.log
  else u.log * (x / (u-1))

private def expMinusOne (x : Float) : Float :=
  let u := x.exp
  if u == 1 then x
  else if x.abs > 0.5 then u-1
  else (u-1) * (x/u.log)

private def smallFloat (n : Nat) := (UInt64.ofNat n).toFloat

-- Positive-term series near the origin, then the continued fraction
-- for the complementary tail. Keep the small tail separate from 1-erf.
private def erfPair (x : Float) : Float × Float :=
  let a := x.abs
  let z := a*a
  let c := (-z).exp / 1.772453850905516
  let vals :=
    if a < 3.5 then
      let p := (List.range 64).foldl (fun p i =>
        1.0 + (2.0*z*p) / smallFloat (129-2*i)) 1.0
      let v := 2*a*c*p
      (v, 1-v)
    else
      let t := (List.range 50).foldl (fun t i =>
        smallFloat (50-i) / (2.0 * (a+t))) 0.0
      let w := c / (a+t)
      (1-w, w)
  if x < 0 then (-vals.1, 2-vals.2) else vals

-- Lanczos approximation for log gamma with reflection below 1/2.
private def logGammaPos (a : Float) : Float :=
  let z := a-1
  let t := z+7.5
  let p := 0.99999999999980993 + 676.5203681218851 / (z+1) -
    1259.1392167224028 / (z+2) + 771.32342877765313 / (z+3) -
    176.61502916214059 / (z+4) + 12.507343278686905 / (z+5) -
    0.13857109526572012 / (z+6) + 9.984369578019572e-6 / (z+7) +
    1.5056327351493116e-7 / (z+8)
  0.9189385332046727 + (z+0.5)*t.log - t + p.log

private def gammaFn (x : Float) (lg : Bool) : Float :=
  if x.isNaN then nanVal
  else if x == 0 then (if lg then inf else copySign inf x)
  else if x < 0 && x.floor == x then (if lg then inf else nanVal)
  else if x.isInf then inf
  else if x == x.floor && x <= 171 then
    let f := ((List.range ((truncFloat x).toNat-1)).foldl
      (fun f i => f * smallFloat (i+1)) 1.0)
    if lg then f.log else f
  else if x >= 0.5 then
    let l := logGammaPos x
    if lg then l else l.exp
  else
    let pi := 3.141592653589793
    let s := (pi*x).sin
    let l := pi.log - s.abs.log - logGammaPos (1-x)
    if lg then l else copySign l.exp s

private def trig (name : String) : Option (Float → Float) :=
  match name with
  | "sin" => some Float.sin
  | "cos" => some Float.cos
  | "tan" => some Float.tan
  | "asin" => some Float.asin
  | "acos" => some Float.acos
  | "atan" => some Float.atan
  | "sinh" => some Float.sinh
  | "cosh" => some Float.cosh
  | "tanh" => some Float.tanh
  | "asinh" => some Float.asinh
  | "acosh" => some Float.acosh
  | "atanh" => some Float.atanh
  | _ => none

private def expLog (name : String) : Option (Float → Float) :=
  match name with
  | "exp" => some Float.exp
  | "exp2" => some Float.exp2
  | "exp10" | "pow10" => some (Float.pow 10.0)
  | "expm1" => some expMinusOne
  | "log" => some Float.log
  | "log2" => some Float.log2
  | "log10" => some Float.log10
  | "log1p" => some logPlusOne
  | "logb" => some fun x =>
    if x == 0 then -inf else if !x.isFinite then x.abs else toFloat (jint (x.frExp.2-1))
  | "significand" => some fun x => x.frExp.1 * 2
  | "sqrt" => some Float.sqrt
  | "cbrt" => some Float.cbrt
  | _ => trig name

-- Integer-order cylindrical functions. For small arguments evaluate
-- J_n by the ascending series and Y_0 and its derivative together.
private def besselSeries (n : Nat) (x : Float) : Float := Id.run do
  let mut a := 1.0
  for i in [:n] do a := a * (x / (2 * smallFloat (i+1)))
  let mut value := a
  for i in [1:96] do
    a := -a * (x*x/4) / (smallFloat i * smallFloat (i+n))
    let next := value + a
    if value == next then break
    value := next
  return value

private def baseY (x : Float) : Float × Float := Id.run do
  let mut a := 1.0
  let mut h := 0.0
  let mut ys := 0.0
  let mut dy := 0.0
  for i in [1:96] do
    let k := smallFloat i
    h := h + 1/k
    a := -a * (x*x/4) / (k*k)
    ys := ys - h*a
    dy := dy + 2*k*h*a/x
  let l := (x/2).log + 0.5772156649015329
  let j := besselSeries 0 x
  return ((l*j + ys) * 0.6366197723675814,
          (l*besselSeries 1 x - j/x + dy) * 0.6366197723675814)

private def besselLarge (y : Bool) (n : Nat) (x : Float) : Float := Id.run do
  let mut a := 1.0
  let mut p := 1.0
  let mut q := 0.0
  for i in [1:20] do
    let k := smallFloat (2*i-1)
    a := a * (4*smallFloat (n*n)-k*k) / (smallFloat i*8*x)
    let b := if i%4 >= 2 then -a else a
    if i%2 == 0 then p := p + b else q := q + b
  let t := x - (smallFloat n + 0.5)*1.5707963267948966
  let factor := (0.6366197723675814/x).sqrt
  return factor * (if y then p*t.sin + q*t.cos else p*t.cos - q*t.sin)

private def bessel (y : Bool) (order : Int) (arg : Float) : Float := Id.run do
  if arg.isNaN || (y && arg < 0) then return nanVal
  if arg.isInf then return 0
  let n := min 4096 order.natAbs
  let sign := if n%2 == 1 && decide (arg < 0) != decide (order < 0) then -1.0 else 1.0
  let x := arg.abs
  if y && x == 0 then return -inf*sign
  if !y && (x < 13 || smallFloat n > x) then return sign * besselSeries n x
  let (a,b) := if x < 13 then baseY x else (besselLarge y 0 x,besselLarge y 1 x)
  if n == 0 then return sign*a
  let mut prev := a
  let mut cur := b
  for i in [1:n] do
    let next := 2*smallFloat i/x*cur - prev
    prev := cur
    cur := next
  return sign*cur

private def unaryMath (name : String) : Option (Float → Float) :=
  match name with
  | "j0" => some (bessel false 0)
  | "j1" => some (bessel false 1)
  | "y0" => some (bessel true 0)
  | "y1" => some (bessel true 1)
  | "floor" => some Float.floor
  | "ceil" => some Float.ceil
  | "round" => some Float.round
  | "trunc" => some fun x => copySign x.abs.floor x
  | "nearbyint" | "rint" => some roundEven
  | "fabs" => some Float.abs
  | "erf" => some fun x => (erfPair x).1
  | "erfc" => some fun x => (erfPair x).2
  | "gamma" | "lgamma" => some fun x => gammaFn x true
  | "tgamma" => some fun x => gammaFn x false
  | _ => expLog name

private def binaryMath (name : String) : Option (Float → Float → Float) :=
  match name with
  | "jn" => some fun n => bessel false (asLong n)
  | "yn" => some fun n => bessel true (asLong n)
  | "pow" => some Float.pow
  | "atan2" => some Float.atan2
  | "copysign" => some copySign
  | "nextafter" | "nexttoward" => some nextToward
  | "hypot" => some hypot
  | "fmod" => some fun x y => remFloat x y false
  | "remainder" | "drem" => some fun x y => remFloat x y true
  | "fdim" => some fun x y => if x <= y then 0.0 else x-y
  | "fmin" => some fun x y => if x.isNaN || y < x then y else x
  | "fmax" => some fun x y => if x.isNaN || x < y then y else x
  | "ldexp" | "scalbn" | "scalbln" => some fun x y => x.scaleB (min 4096 (max (-4096) (asLong y)))
  | "scalb" => some fun x y => if y.floor != y then nanVal else x.scaleB (min 4096 (max (-4096) (asLong y)))
  | _ => none

private def isNum : J → Bool
  | .num _ => true
  | _ => false

private def numberError (x : J) : Except String J :=
  .error (describe x ++ " number required")

private def mathZero (name : String) (input : J) : Option (Except String J) :=
  match name with
  | "modf" | "frexp" | "lgamma_r" =>
    if !isNum input then some (numberError input) else
    let x := toFloat input
    let value :=
      if name == "modf" then
        let m := copySign x.abs.floor x
        let frac := if x.isInf then 0.0 else x-m
        [ofFloat (copySign frac x),ofFloat m]
      else if name == "frexp" then
        [ofFloat x.frExp.1,jint x.frExp.2]
      else
        let sign := if x < 0 && x.floor != x && (x*3.141592653589793).sin < 0 then -1 else 1
        [ofFloat (gammaFn x true),jint sign]
    some (.ok (.arr value))
  | "nan" => some (.ok (.num "NaN"))
  | "infinite" => some (.ok (.num "Infinity"))
  | "isnan" =>
    some (.ok (.bool (toFloat input).isNaN))
  | "isinfinite" => some (.ok (.bool (toFloat input).isInf))
  | "isfinite" => some (.ok (.bool (isNum input && !(toFloat input).isInf)))
  | "isnormal" =>
    let x := toFloat input
    some (.ok (.bool (x.isFinite && x.abs.toBits.toNat >= unit52)))
  | "abs" =>
    if isNum input && input.asStr.startsWith "-" then
      some (.ok (.num (input.asStr.drop 1).toString))
    else some (.ok input)
  | _ =>
    (unaryMath name).map fun f =>
      if isNum input then .ok (ofFloat (f (toFloat input))) else numberError input

def mathFn (name : String) (input : J) (args : List J) : Option (Except String J) :=
  match args with
  | [] => mathZero name input
  | [a,b] =>
    (binaryMath name).map fun f =>
      if isNum a && isNum b then .ok (ofFloat (f (toFloat a) (toFloat b)))
      else pairError a b "number required"
  | [a,b,c] =>
    if name != "fma" then none else
    if !isNum a then some (numberError a)
    else if !isNum b then some (numberError b)
    else if !isNum c then some (numberError c)
    else some (.ok (ofFloat (fused (toFloat a) (toFloat b) (toFloat c))))
  | _ => none

end Jq.Ops
