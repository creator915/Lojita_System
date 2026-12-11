import Q.Core
import Q.Value
namespace Q.Ops
open Q.Core Q.Value

def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.isAlpha then c.toLower.toNat - 87 else 36

def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32,160,5760,8232,8233,8239,8287,12288,65279].contains n

def digits (cs : List Char) (r : Nat) : Option Nat :=
  if cs.isEmpty then none else some (cs.foldl (fun n c => n*r + digit c) 0)

def signPart : List Char → Bool × List Char
  | '-'::xs => (true,xs)
  | '+'::xs => (false,xs)
  | xs => (false,xs)

def readBig (s : String) : Option Int := do
  let cs := ((s.toList.dropWhile space).reverse.dropWhile space).reverse
  if cs.isEmpty then return 0
  let (neg,xs) := signPart cs
  let (r,ds) := match cs with
    | '0'::c::ys =>
      match c.toLower with
      | 'x' => (16,ys)
      | 'o' => (8,ys)
      | 'b' => (2,ys)
      | _ => (10,xs)
    | _ => (10,xs)
  guard (ds.all (digit · < r))
  let n := Int.ofNat (← digits ds r)
  return if neg then -n else n

def i32 (n : Int) := (n + 2147483648) % 4294967296 - 2147483648

def parseInteger (s : String) (radix : Int) : Float := Id.run do
  let (neg,xs) := signPart (s.toList.dropWhile space)
  let r := i32 radix
  if r != 0 && (r < 2 || r > 36) then return nan
  let (base,cs) := match xs with
    | '0'::c::ys => if (r == 0 || r == 16) && c.toLower == 'x' then (16,ys)
                    else (if r == 0 then 10 else r.toNat,xs)
    | _ => (if r == 0 then 10 else r.toNat,xs)
  let some n := digits (cs.takeWhile (digit · < base)) base | return nan
  let f := Float.ofNat n
  return if neg then -f else f

def parseDecimal (s : String) : Float := Id.run do
  let (neg,cs) := signPart (s.toList.dropWhile space)
  if (String.ofList (cs.take 8)) == "Infinity" then return if neg then -inf else inf
  let whole := cs.takeWhile Char.isDigit
  let (mant,rest) := match cs.dropWhile Char.isDigit with
    | '.'::xs => (whole ++ ('.'::xs.takeWhile Char.isDigit),xs.dropWhile Char.isDigit)
    | xs => (whole,xs)
  if whole.isEmpty && mant.length ≤ 1 then return nan
  let exp := match rest with
    | e::xs =>
      let (minus,ds) := signPart xs
      if e.toLower == 'e' && (ds.headD ' ').isDigit then
        ['e'] ++ (if minus then ['-'] else []) ++ ds.takeWhile Char.isDigit
      else []
    | _ => []
  let x := parseNum (String.ofList (mant ++ exp))
  return if neg then -x else x

def units (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n] else [55296+(n-65536)/1024,56320+n%1024]

def fromUnits (xs : List Nat) : String := Id.run do
  let mut out := ""
  let mut rest := xs
  for _ in xs do
    let x::ys := rest | break
    rest := ys
    if let y::zs := ys then
      if x ≥ 55296 && x < 56320 && y ≥ 56320 && y < 57344 then
        out := out.push (Char.ofNat (65536+(x-55296)*1024+y-56320))
        rest := zs
        continue
    out := out.push (Char.ofNat x)
  return out

def hex (n : Nat) : Char := Char.ofNat (if n < 10 then n+48 else n+55)
def pairHex (n : Nat) := [hex (n/16), hex (n%16)]

def reserved := ";/?:@&=+$,#"

def encode (s : String) (legacy full : Bool) : String :=
  let ns := if legacy then units s else s.toUTF8.data.toList.map UInt8.toNat
  let keep := if legacy then "@*_+-./" else "-_.!~*'()" ++ (if full then reserved else "")
  String.ofList <| ns.flatMap fun n =>
    let c := Char.ofNat n
    if n < 128 && (c.isAlphanum || keep.contains c) then [c]
    else if n < 256 then '%'::pairHex n
    else ['%','u'] ++ pairHex (n/256) ++ pairHex (n%256)

def unescapeText (cs : List Char) : String := Id.run do
  let mut rest := cs
  let mut out := #[]
  for _ in cs do
    let c::xs := rest | break
    rest := xs
    if c == '%' then
      let (n,ds) := if xs.head? == some 'u' then (4,xs.drop 1) else (2,xs)
      let part := ds.take n
      if part.length == n && part.all (digit · < 16) then
        out := out.push (part.foldl (fun v a => v*16 + digit a) 0)
        rest := ds.drop n
        continue
    out := out.push c.toNat
  return fromUnits out.toList

def decode (s : String) (full : Bool) : M Val := do
  let mut out := ByteArray.empty
  let mut pending := []
  for c in s.toList do
    match pending with
    | [] =>
      if c == '%' then pending := ['%']
      else out := out ++ (String.singleton c).toUTF8
    | [_] => pending := [c,'%']
    | a::_::_ =>
      if digit a ≥ 16 || digit c ≥ 16 then failJS "URIError" "malformed URI"
      let n := digit a * 16 + digit c
      if full && reserved.contains (Char.ofNat n) then
        out := out ++ (String.ofList ['%',a,c]).toUTF8
      else out := out.push n.toUInt8
      pending := []
  if !pending.isEmpty then failJS "URIError" "malformed URI"
  let some t := String.fromUTF8? out | failJS "URIError" "malformed URI"
  return .str t

def asText (v : Val) : M String :=
  match v with
  | .sym _ => typeErr "cannot convert symbol to string"
  | _ => str v

def asNumber (v : Val) : M Float :=
  match v with
  | .big _ => typeErr "cannot convert bigint to number"
  | .sym _ => typeErr "cannot convert symbol to number"
  | _ => num v

def global (name : String) (args : List Val) : M Val := do
  let s ← asText (arg args)
  match name with
  | "parseInt" => return .num (parseInteger s (truncInt (← asNumber (arg args 1))))
  | "parseFloat" => return .num (parseDecimal s)
  | "unescape" => return .str (unescapeText s.toList)
  | "decodeURI" | "decodeURIComponent" => decode s (name == "decodeURI")
  | _ => return .str (encode s (name == "escape") (name == "encodeURI"))

def unary (op : String) (v : Val) : M Val := do
  match op, v with
  | "typeof", _ => return .str (← typeOf v)
  | "void", _ => return .undef
  | "!", _ => return .bool (!truth v)
  | "-", .big n => return .big (-n)
  | "~", .big n => return .big (-n-1)
  | "-", _ => return .num (-(← asNumber v))
  | "~", _ => return intV (i32 (-truncInt (← asNumber v)-1))
  | _, _ => return .num (← asNumber v)

-- One extra sign bit makes the finite representation sign-extensible.
def bits (op : String) (a b : Int) : Int :=
  let half : Int := 1 <<< ((max a.natAbs b.natAbs).log2+1)
  let x := (a % (2*half)).toNat
  let y := (b % (2*half)).toNat
  let z : Int := Int.ofNat (if op == "&" then x &&& y else if op == "|" then x ||| y else x ^^^ y)
  if z ≥ half then z - 2*half else z

def bigOp (op : String) (a b : Int) : M Val := do
  match op with
  | "+" => return .big (a+b)
  | "-" => return .big (a-b)
  | "*" => return .big (a*b)
  | "/" | "%" =>
    if b == 0 then rangeErr "BigInt division by zero"
    return .big (if op == "/" then a.tdiv b else a.tmod b)
  | "**" =>
    if b < 0 then rangeErr "BigInt negative exponent"
    if a == 0 && b != 0 then return .big 0
    if a.natAbs == 1 then return .big (if b % 2 == 0 then 1 else a)
    if (a.natAbs.log2+1) * b.toNat > 16777216 then rangeErr "integer overflow"
    return .big (a ^ b.toNat)
  | ">>>" => typeErr "bigint operands are forbidden for >>>"
  | "<<" | ">>" =>
    let n := if op == "<<" then b else -b
    if a == 0 then return .big 0
    if n > 16777216 then rangeErr "integer overflow"
    if n < 0 then return .big (a >>> min n.natAbs (a.natAbs.log2+2))
    return .big (a <<< n.toNat)
  | _ => return .big (bits op a b)

-- Reduce the exact binary significands rather than rounding x/y.
def significand (x : Float) : Int × Int :=
  let (f,e) := x.frExp
  (truncInt (Float.scaleB f 53), e-53)

def fmod (x y : Float) : Float := Id.run do
  if x.isNaN || y.isNaN || x.isInf || y == 0 then return nan
  if y.isInf || x.abs < y.abs then return x
  let (a,i) := significand x.abs
  let (b,j) := significand y.abs
  let r := Float.scaleB (Float.ofInt ((a <<< (i-j).toNat) % b)) j
  return if x < 0 then -r else r

def numberOp (op : String) (a b : Float) : Val :=
  let x := i32 (truncInt a)
  let y := i32 (truncInt b)
  let n := (y % 32).toNat
  match op with
  | "+" => .num (a+b)
  | "-" => .num (a-b)
  | "*" => .num (a*b)
  | "/" => .num (a/b)
  | "%" => .num (fmod a b)
  | "**" => .num (if a.abs == 1 && (b.isInf || b.isNaN) then nan else a ^ b)
  | "<<" => intV (i32 (x <<< n))
  | ">>" => intV (x >>> n)
  | ">>>" => intV ((x % 4294967296) >>> n)
  | _ => intV (bits op x y)

def objectLike : Val → Bool
  | .ref _ | .native _ => true
  | _ => false

def primitive (x : Val) : M Val := do
  if objectLike x then
    let o ← obj x
    if ["Number","Boolean","String","BigInt","Symbol"].contains o.kind && !o.data.isU then
      return o.data
    return .str (← str x)
  return x

def bigCompare (a : Int) (b : Val) : M (Option Ordering) := do
  if let .str s := b then return (readBig s).map (compare a)
  let n ← asNumber b
  if n.isNaN then return none
  if n.isInf then return some (if n < 0 then .gt else .lt)
  let (m,e) := significand n
  return some (compare (a <<< (-e).toNat) (m <<< e.toNat))

def relation (a b : Val) : M (Option Ordering) := do
  match a,b with
  | .str x, .str y => return some (compare (units x) (units y))
  | .big x, .big y => return some (compare x y)
  | .big x, _ => bigCompare x b
  | _, .big y => return (← bigCompare y a).map Ordering.swap
  | _, _ =>
    let x ← asNumber a
    let y ← asNumber b
    if x.isNaN || y.isNaN then return none
    return some (if x < y then .lt else if x > y then .gt else .eq)

def loose (a b : Val) : M Bool := do
  if a.nil || b.nil then return a.nil && b.nil
  if objectLike a && objectLike b then return equal a b
  let x ← primitive a
  let y ← primitive b
  match x,y with
  | .sym _, _ | _, .sym _ | .str _, .str _ => return equal x y
  | _, _ => return (← relation x y) == some .eq

def hasKey (a b : Val) : M Bool := do
  if !objectLike b then typeErr "invalid 'in' operand"
  let k ← str a
  let mut v := b
  for _ in [0:(← get).heap.size] do
    let o ← obj v
    if (o.props.lookup k).isSome then return true
    if let some i := idx k then
      if let some x := o.elems[i]? then
        if !hole x then return true
    if k == "length" && o.kind == "Array" then return true
    if !o.proto.isRef then break
    v := o.proto
  return !(← field b k).isU

def binary (op : String) (a b : Val) : M Val := do
  match op with
  | "in" => return .bool (← hasKey a b)
  | "===" => return .bool (equal a b)
  | "!==" => return .bool (!equal a b)
  | "==" => return .bool (← loose a b)
  | "!=" => return .bool (!(← loose a b))
  | "," => return b
  | "<" | ">" | "<=" | ">=" =>
    let some c ← relation (← primitive a) (← primitive b) | return .bool false
    return .bool (match op with
      | "<" => c == .lt
      | ">" => c == .gt
      | "<=" => c != .gt
      | _ => c != .lt)
  | _ =>
    let x ← if op == "+" then primitive a else pure a
    let y ← if op == "+" then primitive b else pure b
    match x,y with
    | .big m,.big n => bigOp op m n
    | .str _,_ | _,.str _ =>
      if op == "+" then return .str ((← asText x) ++ (← asText y))
      return numberOp op (← asNumber x) (← asNumber y)
    | _,_ => return numberOp op (← asNumber x) (← asNumber y)

end Q.Ops
