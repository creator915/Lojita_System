import LuaVM.StrBase
namespace LuaVM.StrFloatFmt
open LuaVM.StrBase

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)

def digits (n base : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | fuel+1, v, acc =>
      let acc := digit (v%base) :: acc
      if v < base then acc else go fuel (v/base) acc
  String.ofList (go (n.log2+1) n [])

def pad0 (n : Nat) (s : String) := zeros (n-s.length) ++ s

def roundEven (n d : Nat) : Nat :=
  let q := n/d
  let twice := (n%d)*2
  if twice > d || (twice == d && q%2 == 1) then q+1 else q

-- For finite binary64, n/d is the exact magnitude, not a decimal
-- approximation. All printf rounding decisions below are integer decisions.
def ratio (field frac : Nat) : Nat × Nat :=
  let mant := if field == 0 then frac else frac+2^52
  let e : Int := if field == 0 then -1074 else (field : Int)-1075
  if e < 0 then (mant, 2^e.natAbs) else (mant*2^e.toNat,1)

def scaled (n d : Nat) (k : Int) :=
  if k < 0 then roundEven n (d*10^k.natAbs) else roundEven (n*10^k.toNat) d

def decExponent (n d : Nat) : Int := Id.run do
  if n == 0 then return 0
  let e : Int := ((toString n).length : Int)-(toString d).length
  let smaller := if e < 0 then n*10^e.natAbs < d else n < d*10^e.toNat
  return if smaller then e-1 else e

def significant (n d count : Nat) : Nat × Int := Id.run do
  let e := decExponent n d
  let q := scaled n d ((count : Int)-1-e)
  return if q ≥ 10^count then (q/10,e+1) else (q,e)

def mantissa (left right : String) (alt trim : Bool) : String :=
  let r := if trim then String.ofList ((right.toList.reverse.dropWhile (· == '0')).reverse) else right
  if r.isEmpty && !alt then left else left ++ "." ++ r

def putPoint (text : String) (p : Nat) (alt trim : Bool) :=
  let s := pad0 (p+1) text
  let k := s.length-p
  mantissa (s.take k).toString (s.drop k).toString alt trim

def expText (mark : Char) (e : Int) (minDigits : Nat) :=
  String.singleton mark ++ (if e < 0 then "-" else "+") ++ pad0 minDigits (toString e.natAbs)

def decimal (n d : Nat) (fmt : Char) (precision : Option Nat) (alt : Bool) : String := Id.run do
  let p := precision.getD 6
  if lower fmt == 'f' then return putPoint (toString (scaled n d p)) p alt false
  let g := lower fmt == 'g'
  let count := if g then max 1 p else p+1
  let (q,e) := significant n d count
  let trim := g && !alt
  if g && -4 ≤ e && e < (count : Int) then
    return putPoint (toString q) ((count : Int)-1-e).toNat alt trim
  return putPoint (toString q) (count-1) alt trim ++ expText (if fmt == lower fmt then 'e' else 'E') e 2

def hexFloat (field frac : Nat) (precision : Option Nat) (alt : Bool) : String :=
  let e : Int := if field == 0 then (if frac == 0 then 0 else -1022) else (field : Int)-1023
  let mant := if field == 0 then frac else frac+2^52
  let p := precision.getD 13
  let q := if p < 13 then roundEven mant (16^(13-p)) else mant*16^(p-13)
  putPoint (digits q 16) p alt precision.isNone ++ expText 'p' e 1

def isNegative (f : Float) : Bool := f.toBits.toNat ≥ 2^63

def parts (f : Float) (fmt : Char) (precision : Option Nat) (alt : Bool) : String × String :=
  let bits := f.toBits.toNat
  let field := (bits/2^52)%2048
  let frac := bits%2^52
  let cap := fmt != lower fmt
  let adapt := fun (s : String) => if cap then String.ofList (s.toList.map upper) else s
  if field == 2047 then ("",adapt (if frac == 0 then "inf" else "nan"))
  else if lower fmt == 'a' then (adapt "0x",adapt (hexFloat field frac precision alt))
  else let (n,d) := ratio field frac; ("",decimal n d fmt precision alt)

end LuaVM.StrFloatFmt
