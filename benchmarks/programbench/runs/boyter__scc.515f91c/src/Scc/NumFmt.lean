import Std.Data.HashSet.Basic
namespace Scc.NumFmt

def repeatChar (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def padLeft (n : Nat) (c : Char) (s : String) : String :=
  repeatChar c (n - s.length) ++ s

private def triples : List Char → List Char
  | a :: b :: c :: d :: rest => a :: b :: c :: ',' :: triples (d :: rest)
  | xs => xs

def commas (n : Nat) : String :=
  String.ofList ((triples (toString n).toList.reverse).reverse)

def count (grouped : Bool) (n : Nat) : String :=
  if grouped then commas n else toString n

def fl (n : Nat) : Float := OfScientific.ofScientific n false 0

def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := (n % d) * 2
  if twice > d || (twice == d && q % 2 == 1) then q+1 else q

private def digit (c : Char) : Nat :=
  let n := c.toLower.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 97 ≤ n && n ≤ 102 then n - 87 else 16

private def goodSeparators (base : Nat) (maySep : Bool) : List Char → Bool
  | [] => true
  | '_' :: [] => false
  | '_' :: c :: cs => maySep && digit c < base && goodSeparators base true cs
  | c :: cs => goodSeparators base (digit c < base) cs

private def cleanDigits? (base : Nat) (s : String) (afterPrefix := false) : Option String :=
  if !s.contains '_' then some s
  else if goodSeparators base afterPrefix s.toList then some (s.replace "_" "") else none

private def unsigned? (base : Nat) (s : String) : Option Nat := do
  if s.isEmpty then none else
    s.toList.foldlM (fun (n : Nat) c =>
      if digit c < base then some (n * base + digit c) else none) 0

def signedInteger? (s : String) : Option Int := do
  let neg := s.startsWith "-"
  let t := (if neg || s.startsWith "+" then (s.drop 1).toString else s).toLower
  let base := if t.startsWith "0x" then 16 else if t.startsWith "0b" then 2
        else if t.startsWith "0" then 8 else 10
  let pre := t.startsWith "0x" || t.startsWith "0o" || t.startsWith "0b"
  let digits ← cleanDigits? base (if pre then (t.drop 2).toString else t) pre
  let n ← unsigned? base digits
  if n > 2^63 || (!neg && n == 2^63) then none
  else return if neg then -(n : Int) else (n : Int)

private def binaryFloat? (m : Nat) (exp : Int) : Option Float := do
  if m == 0 then return 0
  let e := exp + (m.log2 : Int)
  if e > 1023 then none else
    if e < -1075 then return 0
    let shift := exp - max (-1074) (e - 52)
    let sig := if shift ≥ 0 then m * 2^shift.toNat else roundEven m (2^shift.natAbs)
    let bits := (e+1022).toNat * 2^52 + sig
    if bits ≥ 2047 * 2^52 then none else return Float.ofBits bits.toUInt64

private def hexadecimal? (s : String) : Option Float := do
  let t ← cleanDigits? 16 (s.drop 2).toString true
  let [v,ep] := t.toLower.splitOn "p" | none
  let exp ← (if ep.startsWith "+" then (ep.drop 1).toString else ep).toInt?
  let (digits, frac) ← match v.splitOn "." with
    | [a] => some (a, 0)
    | [a,b] => some (a ++ b, b.length)
    | _ => none
  let m ← unsigned? 16 digits
  binaryFloat? m (exp - (4*frac : Nat))

private def magnitude? (s : String) : Option Float := do
  if s.toLower.startsWith "0x" then return ← hexadecimal? s
  let s ← cleanDigits? 10 s
  let parts := s.toLower.splitOn "e"
  let exp ← match parts with
    | [_] => some (0 : Int)
    | [_, e] => (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
    | _ => none
  let mant := (parts.headD "").splitOn "."
  let (digits, frac) ← match mant with
    | [a] => some (a, 0)
    | [a,b] => some (a ++ b, b.length)
    | _ => none
  let n ← digits.toNat?
  let p := exp - (frac : Int)
  if n == 0 then return 0
  if p > 310 then none else
    if p + (digits.length : Int) < -340 then return 0
    let x : Float := OfScientific.ofScientific n (p < 0) p.natAbs
    if x.isInf then none else return x

def parseFloat? (s : String) : Option Float :=
  let neg := s.startsWith "-"
  let x := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let v : Option Float := match x.toLower with
    | "inf" | "infinity" => some (1 / 0)
    | "nan" => if x == s then some (0 / 0) else none
    | _ => magnitude? x
  v.map (fun a => if neg then -a else a)

def signBit (x : Float) : Bool := (x.toBits.toNat / 2^63) != 0

/-- Magnitude as an exact binary fraction. The caller excludes NaN and infinity. -/
def ratio (x : Float) : Nat × Nat :=
  let bits := x.toBits.toNat
  let e := bits / 2^52 % 2048
  let m := bits % 2^52 + (if e == 0 then 0 else 2^52)
  let biased := max 1 e
  if biased ≥ 1075 then (m * 2^(biased - 1075), 1)
  else (m, 2^(1075 - biased))

private def decimal (precision scaled : Nat) (grouped : Bool) : String :=
  let div := 10 ^ precision
  let whole := count grouped (scaled / div)
  if precision == 0 then whole else
    whole ++ "." ++ padLeft precision '0' (toString (scaled % div))

/-- `%.*f` with IEEE-754 ties to even, optionally using thousands separators. -/
def fixed (x : Float) (precision : Nat) (grouped := true) : String :=
  if x.isNaN then "NaN"
  else
    let sign := if signBit x && (!grouped || x != 0) then "-" else ""
    if x.isInf then (if grouped then sign ++ "∞" else if signBit x then "-Inf" else "+Inf")
    else
      let (n,d) := ratio x
      sign ++ decimal precision (roundEven (n * 10 ^ precision) d) grouped

/-- The short cost report converts to a signed 64-bit integer before formatting. -/
def truncated (x : Float) : String :=
  let (n,d) := ratio x
  let k := n / d
  if x.isNaN || x.isInf || k ≥ 2^63 then "-9,223,372,036,854,775,808"
  else (if signBit x && k != 0 then "-" else "") ++ commas k

end Scc.NumFmt

