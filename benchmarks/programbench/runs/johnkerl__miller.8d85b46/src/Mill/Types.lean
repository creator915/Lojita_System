import Std.Data.HashMap.Basic
namespace Mill.Types

inductive V where
  | atom (k s : String)
  | obj (xs : List (String × V))
  | arr (xs : List V)
  deriving Inhabited

abbrev Fields := List (String × V)
structure Row where
  fs : Fields := []
  file : String := "(stdin)"
  nr : Nat := 0
  fnr : Nat := 0
  filenum : Nat := 1
  deriving Inhabited

abbrev Rows := List Row
abbrev Opts := List (String × String)
structure Cmd where
  name : String := ""
  opts : Opts := []
  args : List String := []
  deriving Inhabited
structure Result where
  rows : Rows := []
  out : String := ""
  err : String := ""
  code : Nat := 0
  deriving Inhabited

def ok (rs : Rows) : Result := {rows := rs}
def failMsg (s : String) : Result := {err := "mlr: " ++ s ++ "\n", code := 1}
def Cmd.has (c : Cmd) (key : String) : Bool := c.opts.any (·.1 == key)
def Cmd.opt (c : Cmd) (key : String) (d : String := "") : String :=
  ((c.opts.reverse.lookup key).getD d)
def csvList (s : String) : List String := if s == "" then [] else s.splitOn ","
def Cmd.list (c : Cmd) (key : String) : List String := csvList (c.opt key)
def Cmd.num (c : Cmd) (key : String) (d : Nat := 0) : Nat := (c.opt key).toNat?.getD d
def V.k : V → String
  | .atom k _ => k
  | .obj _ => "map"
  | .arr _ => "array"
def V.s : V → String
  | .atom _ s => s
  | .obj _ => "{}"
  | .arr _ => "[]"
def str (s : String) : V := .atom (if s == "" then "empty" else "string") s
def emptyV := str ""
def absent := V.atom "absent" ""
def nullV := V.atom "null" "null"
def intV (i : Int) := V.atom "int" (toString i)
def natV (i : Nat) := V.atom "int" (toString i)
def boolV (b : Bool) := V.atom "bool" (toString b)
def V.missing (x : V) := x.k == "absent"
def V.blank (x : V) := x.missing || x.k == "empty"
def V.numeric (x : V) := x.k == "int" || x.k == "float"
def get (fs : Fields) (key : String) : V := (fs.lookup key).getD absent
def set (fs : Fields) (key : String) (v : V) : Fields :=
  match fs with
  | [] => [(key,v)]
  | (a,b)::xs => if key == a then (key,v)::xs else (a,b)::set xs key v
def erase (fs : Fields) (key : String) := fs.filter (·.1 != key)
def keys (fs : Fields) := fs.map Prod.fst
def select (fs : Fields) (ks : List String) : Fields :=
  ks.filterMap fun k => (fs.lookup k).map (k, ·)
def Row.get (r : Row) (key : String) : V := Mill.Types.get r.fs key
def Row.set (r : Row) (key : String) (v : V) : Row := {r with fs := Mill.Types.set r.fs key v}
def Row.keys (r : Row) := Mill.Types.keys r.fs
def V.cmp (a b : V) : Ordering := compare a.s b.s
def rep (n : Nat) (c : Char) := String.ofList (List.replicate n c)
def pad0 (s : String) (n : Nat) := rep (n-s.length) '0' ++ s
def fmtDecimal (n : Nat) (p : Int) : String :=
  let s := toString n
  if p >= 0 then s ++ rep p.toNat '0'
  else
    let i := (-p).toNat
    let t := pad0 s (i+1)
    (t.dropEnd i).toString ++ "." ++ (t.takeEnd i).toString
def qrRound (a b : Nat) : Nat :=
  let q := a/b
  let r := (a%b)*2
  if r > b || (r == b && q % 2 == 1) then q+1 else q
def fracBits (x : Float) : Nat × Nat × Nat :=
  let bits := x.toBits.toNat
  let e := (bits / 2^52) % 2048
  let mant := bits % 2^52 + if e == 0 then 0 else 2^52
  let sh := max e 1
  (mant, 2^(sh - 1075), 2^(1075-sh))
def fixed (x : Float) (places : Nat) : String :=
  let (m,u,d) := fracBits x
  (if x < 0 then "-" else "") ++ fmtDecimal (qrRound (m*u*10^places) d) (-(Int.ofNat places))

def floatStr (x : Float) : String := Id.run do
  if x.isNaN then return "NaN"
  let sign := if x < 0 then "-" else ""
  if x.isInf then return if x < 0 then "-Inf" else "+Inf"
  if x == 0 then return "0"
  let (m,u,d) := fracBits x
  let a := m*u
  if a % d == 0 && a/d < 2^53 then return sign ++ toString (a/d)
  let exp := Int.ofNat (toString a).length - Int.ofNat (toString d).length
  let mut up := 10^((-exp).toNat)
  let mut dn := 10^(exp.toNat)
  for i in [:19] do
    let q := qrRound (a*up) (d*dn)
    let hv := q*d*dn
    let av := a*up
    let delta := (hv-av + (av-hv)) * (if hv < av && m == 2^52 then 4 else 2)
    if delta < u*up || (delta == u*up && m%2 == 0) then
      return sign ++ fmtDecimal q (exp - Int.ofNat i)
    up := up*10
  return toString x

def floatV (x : Float) := V.atom "float" (floatStr x)
def nf (n : Nat) : Float := n.toUInt64.toFloat
def iFloat (n : Int) : Float := if n < 0 then -(nf n.natAbs) else nf n.natAbs
def noSign (s : String) := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
def readInt (s : String) : Option Int := Id.run do
  let t := noSign s
  let u := t.toLower
  let base := if u.startsWith "0x" then 16 else if u.startsWith "0b" then 2 else if u.startsWith "0o" then 8 else 10
  let neg := s.startsWith "-"
  if base == 10 then return (t.toNat?).map (fun n => if neg then -(Int.ofNat n) else Int.ofNat n)
  if t.length <= 2 then return none
  let mut n := 0
  for c in (u.drop 2).toString.toList do
    let v := if c.isDigit then c.toNat-48 else if c >= 'a' && c <= 'f' then c.toNat-87 else 16
    if v >= base then return none
    n := n*base+v
  return some (if neg then -(Int.ofNat n) else Int.ofNat n)
def decimalParts (s : String) : Option (Nat × Int) := do
  let parts := (noSign s).toLower.splitOn "e"
  let e ← match parts with
    | [_] => some (0 : Int)
    | [_,p] => readInt p
    | _ => none
  let t := parts.headD ""
  let (a,b) ← match t.splitOn "." with
    | [i] => some (i,"")
    | [i,f] => some (i,f)
    | _ => none
  let n ← (a++b).toNat?
  if e.natAbs > 500 then none else some (n,e-Int.ofNat b.length)
def ratioFloat (a b : Nat) : Float := Id.run do
  if a == 0 then return 0
  if a < 2^53 && b < 2^53 then return nf a / nf b
  let exp := Int.ofNat a.log2 - Int.ofNat b.log2
  let fac := 52-exp
  let mut num := a*2^fac.toNat
  let mut den := b*2^(-fac).toNat
  let mut bias := 1023+exp
  if num < den * 2^52 then
    num := num * 2
    bias := bias-1
  return Float.ofBits (((bias-1).toNat * 2^52 + qrRound num den).toUInt64)
def readFloat (s : String) : Option Float := do
  if let some n := readInt s then return iFloat n
  let (n,e) ← decimalParts s
  let f := ratioFloat (n*10^e.toNat) (10^(-e).toNat)
  return if s.startsWith "-" then -f else f
def V.i (v : V) : Int :=
  if v.k == "int" && v.s.startsWith "0" && v.s.length > 1 && v.s.toList.all Char.isDigit then
    (readInt ("0o" ++ v.s)).getD ((readInt v.s).getD 0)
  else (readInt v.s).getD 0
def V.f (v : V) : Float := if v.k == "int" then iFloat v.i else (readFloat v.s).getD 0
def infer (s : String) : V := Id.run do
  if s == "" then return emptyV
  let t := noSign s
  if let some i := readInt s then
    if t.startsWith "0" && t.length > 1 && (t.toList[1]?.any Char.isDigit) then return str s
    if i.natAbs > 9223372036854775807 then return str s
    return .atom "int" s
  if decimalParts s |>.isSome then return .atom "float" s
  return str s

end Mill.Types
