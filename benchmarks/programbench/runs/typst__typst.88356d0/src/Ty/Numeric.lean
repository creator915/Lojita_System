import Ty.Types
namespace Ty.Numeric
open Ty.Types

def pi : Float := 3.141592653589793
def inf : Float := 1 / 0

-- Round a positive rational to binary64 (nearest, ties to even).
def nearest (a b : Nat) : Nat :=
  let q := a / b
  let r := 2 * (a % b)
  if r > b || (r == b && q % 2 == 1) then q+1 else q

def fromRat (a b : Nat) : Float := Id.run do
  if a == 0 then return 0
  let e := (a.log2 : Int) - b.log2
  let e := if a * 2^(-e).toNat < b * 2^e.toNat then e-1 else e
  if e > 1023 then return inf
  let k := max e (-1022)
  let m := nearest (a * 2^(52-k).toNat) (b * 2^(k-52).toNat)
  return Float.ofBits (((k+1022).toNat * 2^52 + m).toUInt64)

def zeros (n : Nat) := String.ofList (List.replicate n '0')

def decimal (digits : String) (point : Int) (json : Bool) : String :=
  if json && (point < -4 || point > 16) then
    let rest := if digits.length == 1 then "" else "." ++ (digits.drop 1).toString
    (digits.take 1).toString ++ rest ++ "e" ++ toString (point-1)
  else if point ≤ 0 then "0." ++ zeros (-point).toNat ++ digits
  else if point.toNat ≥ digits.length then
    digits ++ zeros (point.toNat - digits.length) ++ (if json then ".0" else "")
  else (digits.take point.toNat).toString ++ "." ++ (digits.drop point.toNat).toString

-- The first significant-width decimal inside the rounding interval wins.
def floatStr (f : Float) : String := Id.run do
  if !f.isFinite then return "null"
  let sign := if f.toBits.toNat ≥ 2^63 then "-" else ""
  if f == 0 then return sign ++ "0.0"
  let bits := f.abs.toBits.toNat
  let exponent := bits / 2^52
  let m := bits % 2^52 + if exponent == 0 then 0 else 2^52
  let e := (max 1 exponent : Nat)
  let a := m * 2^(e-1075)
  let b := 2^(1075-e)
  let k := ((toString a).length : Int) - (toString b).length
  let k := if a * 10^(-k).toNat < b * 10^k.toNat then k-1 else k
  for i in [:17] do
    let p := k - i
    let den := 10^(-p).toNat
    let mul := 10^p.toNat
    let n := nearest (a*den) (b*mul)
    if fromRat (n*mul) den == f.abs then
      let s := toString n
      return sign ++ decimal (if n % 10 == 0 then "1" else s) (p+s.length) true
  return toString f

def showNum (f : Float) (places : Nat := 2) : String := Id.run do
  if !f.isFinite || f.abs > 1.0e14 then return floatStr f
  let n := (f.abs * Float.ofNat (10^places) + 0.5).floor.toUInt64.toNat
  if n == 0 then return "0"
  let d := (toString n).length
  let mut m := n
  for _ in [:places] do
    if m % 10 == 0 then m := m / 10
  return (if f < 0 then "-" else "") ++ decimal (toString m) ((d : Int) - places) false

def suffixes := ["pt","cm","mm","in","em","deg","rad","fr","%"]

def combine (s t : String) : String :=
  if s == "" then t else if t == "" then s else
  if t.startsWith "-" then s ++ " - " ++ (t.drop 1).toString else s ++ " + " ++ t

def length (pt em : Float) : Val :=
  let s := combine (if pt == 0 && em != 0 then "" else showNum pt ++ "pt")
    (if em == 0 then "" else showNum em ++ "em")
  .obj "length" s [("pt",.float pt),("em",.float em)]

def ratio (r : Float) : Val := .obj "ratio" (showNum (100*r) ++ "%") [("value",.float r)]
def angle (d : Float) : Val := .obj "angle" (showNum d ++ "deg") [("value",.float d)]
def frac (f : Float) : Val := .obj "fraction" (showNum f ++ "fr") [("value",.float f)]
def relative (r pt em : Float) : Val :=
  let l := length pt em
  let q := ratio r
  .obj "relative" (combine q.string l.string) [("ratio",q),("length",l)]

def unitVal (u : String) (x : Float) : Val :=
  match u with
  | "deg" => angle x
  | "rad" => angle (x * (180 / pi))
  | "fr" => frac x
  | "%" => ratio (x/100)
  | "em" => length 0 x
  | "cm" => length (x * (72/2.54)) 0
  | "mm" => length (x * (72/2.54/10)) 0
  | "in" => length (x * 72) 0
  | _ => length x 0

def digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

def radix (s : String) (base : Nat) : Option Nat := do
  guard (!s.isEmpty)
  let mut n := 0
  for c in s.toList do
    let d ← digit c
    guard (d < base)
    n := n*base + d
  return n

def parseFloat (s : String) : Option Float := do
  let (v,k) ← match s.toLower.splitOn "e" with
    | [a] => some (a, (0 : Int))
    | [a,b] => (b.dropPrefix "+").toString.toInt?.map fun k => (a,k)
    | _ => none
  let (n,e) ← match v.splitOn "." with
    | [a] => a.toNat?.map fun n => (n,k)
    | [a,b] => (a++b).toNat?.map fun n => (n,k - b.length)
    | _ => none
  if n == 0 || e < -400 - (s.length : Int) then return 0
  if e > 400 then return inf
  return fromRat (n * 10^e.toNat) (10^(-e).toNat)

def literal (s : String) : Option Val := do
  let neg := s.startsWith "-"
  let s := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let mk := fun (n : Nat) => Val.int (if neg then -(n:Int) else n)
  for (p,b) in [("0x",16),("0o",8),("0b",2)] do
    if s.startsWith p then return mk (← radix (s.drop 2).toString b)
  if let some n := s.toNat? then return mk n
  let u := (suffixes.find? fun u => s.endsWith u).getD ""
  let v ← parseFloat (s.dropEnd u.length).toString
  let v := if neg then -v else v
  return if u.isEmpty then .float v else unitVal u v

def scalar (a : Val) := a.kind == "int" || a.kind == "float"
def dimensional (a : Val) := ["length","angle","fraction","ratio","relative"].contains a.kind

-- Coordinates are (absolute pt, font-relative em, ratio), with the first
-- coordinate also used for scalar, angular and fractional quantities.
structure Qty where
  x : Float := 0
  y : Float := 0
  z : Float := 0

def qty (v : Val) : Qty :=
  let l := if v.kind == "relative" then v.get "length" else v
  let r := if v.kind == "relative" then v.get "ratio" else v
  match v.kind with
  | "length" | "relative" | "ratio" =>
    ⟨(l.get "pt").num, (l.get "em").num, (r.get "value").num⟩
  | "fraction" | "angle" => { x := (v.get "value").num }
  | _ => { x := v.num }

def Qty.pack (v : Qty) (k : String) : Val :=
  match k with
  | "angle" => angle v.x
  | "fraction" => frac v.x
  | "length" => length v.x v.y
  | "relative" => relative v.z v.x v.y
  | "ratio" => ratio v.z
  | _ => .float v.x

def Qty.scale (v : Qty) (k : Float) : Qty := ⟨v.x*k,v.y*k,v.z*k⟩
def Qty.main (v : Qty) := if v.x != 0 then v.x else if v.y != 0 then v.y else v.z
def Qty.zero (v : Qty) := v.main == 0
def parallel (a b : Qty) :=
  a.x*b.y == a.y*b.x && a.y*b.z == a.z*b.y && a.x*b.z == a.z*b.x

def checked (i : Int) : Result :=
  if i < -9223372036854775808 || i > 9223372036854775807 then .error "the result is too large"
  else .ok (.int i)

def compareOp (op : String) (eq lt gt : Bool) : Option Result := do
  let b ← match op with
    | "==" => some eq
    | "!=" => some (!eq)
    | "<" => some lt
    | ">" => some gt
    | "<=" => some (eq || lt)
    | ">=" => some (eq || gt)
    | _ => none
  return .ok (.bool b)

def zeroErr : Result := .error "cannot divide by zero"

def binary (op : String) (a b : Val) : Option Result := do
  if a.kind == "color" && b.kind == "color" && (op == "==" || op == "!=") then
    return .ok (.bool ((op == "==") == (a.string == b.string)))
  guard ((scalar a || dimensional a) && (scalar b || dimensional b))
  if let (.int i,.int j) := (a,b) then
    match op with
    | "+" => return checked (i+j)
    | "-" => return checked (i-j)
    | "*" => return checked (i*j)
    | "/" => pure ()
    | _ => return ← compareOp op (i == j) (i < j) (i > j)
  let u := qty a
  let v := qty b
  let same := a.kind == b.kind || (scalar a && scalar b)
  let rel := ["length","relative","ratio"]
  let compat := same || (rel.contains a.kind && rel.contains b.kind)
  let k := if same then a.kind else "relative"
  let failOp := Except.error ("cannot apply " ++ op ++ " to " ++ a.kind ++ " and " ++ b.kind)
  match op with
  | "+" | "-" =>
    if !compat then return failOp
    let w := if op == "+" then v else v.scale (-1)
    return .ok (Qty.pack ⟨u.x+w.x,u.y+w.y,u.z+w.z⟩ k)
  | "*" =>
    if scalar a then return .ok ((v.scale u.x).pack b.kind)
    if scalar b then return .ok ((u.scale v.x).pack a.kind)
    if a.kind == "ratio" then return .ok ((v.scale u.z).pack b.kind)
    if b.kind == "ratio" then return .ok ((u.scale v.z).pack a.kind)
    return failOp
  | "/" =>
    if v.zero then return zeroErr
    if scalar b then return .ok (Qty.pack ⟨u.x/v.x,u.y/v.x,u.z/v.x⟩ a.kind)
    if same && parallel u v then return .ok (.float (u.main/v.main))
    if b.kind == "ratio" then return .ok ((u.scale (1/v.z)).pack a.kind)
    return failOp
  | _ =>
    if op != "==" && op != "!=" && (!compat || !parallel u v) then return failOp
    compareOp op (compat && u.x == v.x && u.y == v.y && u.z == v.z)
      (u.main < v.main) (u.main > v.main)

def truncInt (x : Float) : Int :=
  let n : Int := x.abs.toUInt64.toNat
  if x < 0 then -n else n

def radians (a : Val) := if a.kind == "angle" then (qty a).x * (pi/180) else a.num

def bad : Result := .error "invalid arguments"
def domain : Result := .error "the result is not a real number"

def extremum (op : String) (vs : List Val) : Result := do
  let v :: rest := vs | bad
  let mut best := v
  for x in rest do
    let some result := binary op x best | return ← bad
    if let .bool true ← result then best := x
  return best

def combinatorial (name : String) (n k : Int) : Result := do
  if n < 0 || k < 0 then return ← bad
  if k > n then return .int 0
  let count := if name == "binom" then min k (n-k) else k
  if count > 66 then return ← checked (2^64)
  let mut result := 1
  for i in [:count.toNat] do
    result := result * (n - i)
    if name == "binom" then result := result / (i+1:Int)
  checked result

def calcFn (name : String) (args : List Val) (named : Fields) : Result := do
  let a := args.headD .nil
  let b := args[1]?.getD .nil
  let c := args[2]?.getD .nil
  let x := a.num
  let y := b.num
  let f := Val.float
  let t := radians a
  let deg := unitVal "rad"
  match name with
  | "min" => extremum "<" args
  | "max" => extremum ">" args
  | "clamp" =>
    if let some (.ok (.bool true)) := binary ">" b c then
      throw "max must be greater than or equal to min"
    extremum "<" [← extremum ">" [a,b],c]
  | "abs" =>
    if let .int i := a then return ← checked i.natAbs
    if !scalar a && !dimensional a then return ← bad
    let q := qty a
    if (q.x*q.y < 0) || (q.x*q.z < 0) || (q.y*q.z < 0) then return ← bad
    return Qty.pack ⟨q.x.abs,q.y.abs,q.z.abs⟩ a.kind
  | "sin" | "cos" | "tan" | "sinh" | "cosh" | "tanh" =>
    if !scalar a && a.kind != "angle" then return ← bad
    return f (match name with
      | "sin" => t.sin
      | "cos" => t.cos
      | "tan" => t.tan
      | "sinh" => t.sinh
      | "cosh" => t.cosh
      | _ => t.tanh)
  | _ =>
    if !scalar a then return ← bad
    if ["atan2","pow","root","rem","quo","div-euclid","rem-euclid"].contains name && !scalar b then
      return ← bad
    match name with
    | "asin" | "acos" =>
      if x.abs > 1 then return ← domain
      return deg (if name == "asin" then x.asin else x.acos)
    | "atan" => return deg x.atan
    | "atan2" => return deg (y.atan2 x)
    | "exp" => return f x.exp
    | "ln" | "log" =>
      let base := ((named.lookup "base").getD (.int 10)).num
      if x < 0 || base <= 0 || base == 1 then return ← domain
      if name == "ln" then return f x.log
      return f (if base == 2 then x.log2 else if base == 10 then x.log10 else x.log / base.log)
    | "sqrt" =>
      if x < 0 then return ← domain
      return f x.sqrt
    | "root" =>
      let .int n := b | bad
      if n <= 0 || (x < 0 && n%2 == 0) then return ← domain
      return f ((if x < 0 then -1 else 1) * x.abs.pow (1/y))
    | "pow" =>
      if x == 0 && y == 0 then throw "zero to the power of zero is undefined"
      if let (.int i, .int j) := (a,b) then
        if j >= 0 then
          if j > 63 then
            if i.natAbs > 1 then return ← checked (2^64)
            return .int (if i == -1 && j%2 == 0 then 1 else i)
          return ← checked (i ^ j.toNat)
      let z := x.pow y
      if z.isNaN then return ← domain
      return f z
    | "floor" | "ceil" | "trunc" =>
      if a.kind == "int" then return a
      checked (truncInt (if name == "floor" then x.floor else if name == "ceil" then x.ceil else x))
    | "fract" =>
      if a.kind == "int" then return .int 0
      return f (x - (if x < 0 then x.ceil else x.floor))
    | "round" =>
      let .int d := (named.lookup "digits").getD (.int 0) | bad
      if let .int i := a then
        if d >= 0 then return a
        if d < -19 then return .int 0
        let p := 10^d.natAbs
        return ← checked (i.sign * (((i.natAbs + p/2) / p * p : Nat) : Int))
      if d > 308 then return a
      if d < -308 then return f 0
      let p := Float.pow 10 (Float.ofInt d)
      return f ((x*p).round / p)
    | "quo" | "rem" | "div-euclid" | "rem-euclid" =>
      if y == 0 then return ← zeroErr
      if let (.int i, .int j) := (a,b) then
        return ← checked (match name with
          | "quo" => i.tdiv j
          | "rem" => i.tmod j
          | "div-euclid" => i / j
          | _ => i % j)
      let q := if x/y < 0 then (x/y).ceil else (x/y).floor
      let r := x - y*q
      match name with
      | "quo" => checked (truncInt q)
      | "rem" => return f r
      | "div-euclid" => return f (if r < 0 then q - (if y < 0 then -1 else 1) else q)
      | _ => return f (if r < 0 then r + y.abs else r)
    | _ =>
      let .int i := a | bad
      if name == "even" then return .bool (i%2 == 0)
      if name == "odd" then return .bool (i%2 != 0)
      if name == "fact" then return ← combinatorial name i i
      let .int j := b | bad
      match name with
      | "perm" | "binom" => combinatorial name i j
      | "gcd" => checked (i.natAbs.gcd j.natAbs)
      | "lcm" => checked (i.natAbs.lcm j.natAbs)
      | _ => bad

def palette : Pairs :=
  [("black","000000"),("gray","aaaaaa"),("silver","dddddd"),("white","ffffff"),
   ("navy","001f3f"),("blue","0074d9"),("aqua","7fdbff"),("teal","39cccc"),
   ("eastern","239dad"),("purple","b10dc9"),("fuchsia","f012be"),("maroon","85144b"),
   ("red","ff4136"),("orange","ff851b"),("yellow","ffdc00"),("olive","3d9970"),
   ("green","2ecc40"),("lime","01ff70")]

def clip (x : Float) := max 0 (min 1 x)
def byte (x : Float) := ((clip x)*255).round.toUInt64.toNat
def hexByte (x : Float) : String :=
  let h := "0123456789abcdef".toList
  String.ofList [h[byte x / 16]!,h[byte x % 16]!]

structure RGB where
  r : Float
  g : Float
  b : Float
  a : Float := 1

def RGB.hex (c : RGB) : String :=
  "#" ++ hexByte c.r ++ hexByte c.g ++ hexByte c.b ++ (if byte c.a == 255 then "" else hexByte c.a)

def RGB.map (c : RGB) (f : Float → Float) : RGB := ⟨f c.r,f c.g,f c.b,c.a⟩

def readHex (s : String) : Option RGB := do
  let t := (s.dropPrefix "#").toString
  guard ([3,4,6,8].contains t.length)
  let s := if t.length < 5 then String.ofList (t.toList.flatMap fun c => [c,c]) else t
  let mut vals := #[]
  for i in [:s.length / 2] do
    let n ← radix ((s.drop (2*i)).take 2).toString 16
    vals := vals.push (Float.ofNat n / 255)
  return ⟨vals[0]!,vals[1]!,vals[2]!,vals[3]?.getD 1⟩

def rgbOf (v : Val) : RGB :=
  ⟨(v.get "r").num,(v.get "g").num,(v.get "b").num,(v.get "a").num⟩

def linear (x : Float) := if x <= 0.04045 then x/12.92 else ((x+0.055)/1.055).pow 2.4
def gamma (x : Float) := if x <= 0.0031308 then 12.92*x else 1.055*x.pow (1/2.4) - 0.055
def wrap (x m : Float) := x - m * (x/m).floor

def lab (c : RGB) : RGB :=
  let ⟨r,g,b,a⟩ := c.map linear
  let l := (0.4122214708*r+0.5363325363*g+0.0514459929*b).pow (1/3)
  let m := (0.2119034982*r+0.6806995451*g+0.1073969566*b).pow (1/3)
  let s := (0.0883024619*r+0.2817188376*g+0.6299787005*b).pow (1/3)
  ⟨0.2104542553*l+0.793617785*m-0.0040720468*s,
    1.9779984951*l-2.428592205*m+0.4505937099*s,
    0.0259040371*l+0.7827717662*m-0.808675766*s,a⟩

def unlab (c : RGB) : RGB :=
  let ⟨x,y,z,a⟩ := c
  let cube := fun t : Float => t*t*t
  let l := cube (x+0.3963377774*y+0.2158037573*z)
  let m := cube (x-0.1055613458*y-0.0638541728*z)
  let s := cube (x-0.0894841775*y-1.291485548*z)
  RGB.map ⟨4.0767416621*l-3.3077115913*m+0.2309699292*s,
    -1.2684380046*l+2.6097574011*m-0.3413193965*s,
    -0.0041960863*l-0.7034186147*m+1.707614701*s,a⟩ (clip ∘ gamma)

def spaces := ["rgb","luma","cmyk","hsl","hsv","linear-rgb","oklab","oklch"]

def components (space : String) (c : RGB) : List Val :=
  let ⟨r,g,b,_⟩ := c
  let hi := max r (max g b)
  let lo := min r (min g b)
  let d := hi - lo
  let h := angle (if d == 0 then 0 else
    wrap (60*(if hi == r then (g-b)/d else if hi == g then (b-r)/d+2 else (r-g)/d+4)) 360)
  let div := fun x y : Float => if y == 0 then 0 else x/y
  match space with
  | "luma" => [ratio (0.2126*r+0.7152*g+0.0722*b)]
  | "linear-rgb" => [r,g,b].map (ratio ∘ linear)
  | "hsl" => [h,ratio (div d (1-(hi+lo-1).abs)),ratio ((hi+lo)/2)]
  | "hsv" => [h,ratio (div d hi),ratio hi]
  | "cmyk" => [r,g,b].map (fun v => ratio (div (hi-v) hi)) ++ [ratio (1-hi)]
  | "oklab" | "oklch" =>
    let ⟨x,y,z,_⟩ := lab c
    if space == "oklab" then [ratio x,.float y,.float z]
    else [ratio x,.float (y*y+z*z).sqrt,angle (wrap (z.atan2 y * 180/pi) 360)]
  | _ => [r,g,b].map fun v => .int (byte v)

-- CMYK has nonunique inverses; preserve the original components when available.
def color (c : RGB) (space : String := "rgb") (original : Option (List Val) := none) : Val :=
  let cs := original.getD (components space c)
  let label := if space == "rgb" then "\"" ++ c.hex ++ "\"" else
    String.intercalate ", " ((cs ++ (if c.a == 1 then [] else [ratio c.a])).map fun v =>
      if v.kind == "float" then showNum v.num 3 else v.string)
  .obj "color" ((if ["hsl","hsv","linear-rgb"].contains space then "color." else "") ++ space ++ "(" ++ label ++ ")")
    [("components",.arr cs),("space",.obj "function" space []),("r",.float c.r),("g",.float c.g),("b",.float c.b),("a",.float c.a)]

def channel (v : Val) :=
  match v with
  | .int _ => v.num/255
  | .float n => n
  | _ => (v.get "value").num

def makeColor (s : String) (args : List Val) : Result := do
  if let [v] := args then
    if v.kind == "color" then return color (rgbOf v) s
    if let .str text := v then
      if ((text.dropPrefix "#").toString.toList.any fun ch => (digit ch).isNone) then throw "color string contains non-hexadecimal letters"
      let some c := readHex text | throw "color string has wrong length"
      return color c s
  if args.any (fun v => !scalar v && v.kind != "ratio" && v.kind != "angle") then return ← bad
  let count := if s == "cmyk" then 4 else if s == "luma" then 1 else 3
  if args.length < count || args.length > count+1 then return ← bad
  let a := channel (args[count]?.getD (.float 1))
  let x := channel (args[0]?.getD .nil)
  let y := channel (args[1]?.getD .nil)
  let z := channel (args[2]?.getD .nil)
  let c := match s with
    | "luma" => RGB.mk x x x a
    | "cmyk" =>
      let v := 1 - channel (args[3]?.getD .nil)
      RGB.mk ((1-x)*v) ((1-y)*v) ((1-z)*v) a
    | "hsv" | "hsl" =>
      let d := y * (if s == "hsv" then z else 1-(2*z-1).abs)
      let m := z - (if s == "hsv" then d else d/2)
      let hue := fun k => m+d*clip ((wrap (x/60+k) 6 - 3).abs-1)
      RGB.mk (hue 0) (hue 4) (hue 2) a
    | "linear-rgb" => RGB.map ⟨x,y,z,a⟩ gamma
    | "oklab" => unlab ⟨x,y,z,a⟩
    | "oklch" => unlab ⟨x,y*(z*pi/180).cos,y*(z*pi/180).sin,a⟩
    | _ => RGB.mk x y z a
  if [c.r,c.g,c.b,c.a].any (fun t => t < 0 || t > 1) then throw "number must be between 0 and 255"
  if s == "cmyk" || s == "luma" then
    return color c s (some ((args.take count).map (ratio ∘ channel)))
  return color c s

def mix (args : List Val) (named : Fields) : Result := do
  let space := ((named.lookup "space").getD (.str "oklab")).string
  let mut total : Float := 0
  let mut sum := RGB.mk 0 0 0 0
  for arg in args do
    let (v,w) := match arg.list with
      | [v,w] => (v,if scalar w then w.num else channel w)
      | _ => (arg,1)
    if v.kind != "color" || w < 0 then return ← bad
    let c := rgbOf v
    let c := if space.endsWith "oklab" then lab c else if space.endsWith "linear-rgb" then c.map linear else c
    total := total + w
    sum := ⟨sum.r+w*c.r,sum.g+w*c.g,sum.b+w*c.b,sum.a+w*c.a⟩
  if total == 0 then return ← bad
  let c := RGB.mk (sum.r/total) (sum.g/total) (sum.b/total) (sum.a/total)
  return color (if space.endsWith "oklab" then unlab c else if space.endsWith "linear-rgb" then c.map gamma else c) space

def constant (name : String) : Option Val := do
  match name with
  | "calc.pi" => return .float pi
  | "calc.tau" => return .float (2*pi)
  | "calc.e" => return .float 2.718281828459045
  | "calc.inf" => return .float inf
  | "calc.nan" => return .float (0/0)
  | _ =>
    let s := (name.dropPrefix "color.").toString
    return color (← readHex (← palette.lookup s))

def builtin (name : String) (args : List Val) (named : Fields) : Option Result := do
  if name.startsWith "calc." then return calcFn (name.drop 5).toString args named
  let s := (name.dropPrefix "color.").toString
  if spaces.contains s then return makeColor s args
  if name == "color.mix" then return mix args named
  none

def method (v : Val) (name : String) (args : List Val) (named : Fields) : Option Result := do
  let arg := args.headD .nil
  let q := qty v
  if v.kind == "angle" then
    match name with
    | "deg" => return .ok (.float q.x)
    | "rad" => return .ok (.float (radians v))
    | _ => return ← none
  if v.kind == "length" then
    if name == "to-absolute" then return .ok (length (q.x+11*q.y) 0)
    let unit ← match name with
      | "pt" | "mm" | "cm" => some name
      | "inches" | "in" => some "in"
      | _ => none
    if q.y != 0 then return .error "cannot convert a font-relative length to an absolute length"
    return .ok (.float (q.x / (qty (unitVal unit 1)).x))
  guard (v.kind == "color")
  let c := rgbOf v
  let space := (v.get "space").string
  let t := channel arg
  match name with
  | "to-hex" => return .ok (.str c.hex)
  | "space" => return .ok (v.get "space")
  | "components" =>
    let alpha := match named.lookup "alpha" with | some (.bool b) => b | _ => true
    let a := if space == "rgb" then Val.int (byte c.a) else ratio c.a
    return .ok (.arr ((v.get "components").list ++ (if alpha then [a] else [])))
  | "lighten" | "darken" | "negate" =>
    let f := fun x => clip (if name == "negate" then 1-x else if name == "lighten" then x+t*(1-x) else x*(1-t))
    return .ok (color (c.map f) space)
  | "transparentize" | "opacify" =>
    let a := if name == "transparentize" then c.a*(1-t) else c.a+t*(1-c.a)
    return .ok (color { c with a := clip a } space)
  | "rotate" =>
    let hsl := components "hsl" c
    let h := wrap ((qty (hsl.headD .nil)).x + t) 360
    return (makeColor "hsl" (angle h :: hsl.drop 1 ++ [ratio c.a])).map fun x => color (rgbOf x) space
  | "mix" => return mix (v::args) named
  | _ => none


end Ty.Numeric

