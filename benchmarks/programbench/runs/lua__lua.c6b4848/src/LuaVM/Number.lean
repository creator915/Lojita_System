import LuaVM.Types
namespace LuaVM.Number
open LuaVM.Types

def roundDiv (n d : Nat) := Id.run do
  let v := n / d
  let r := 2 * (n % d)
  return if r > d || (r == d && v % 2 == 1) then v+1 else v

def scale (base : Nat) (n d : Nat) (pow : Int) : Nat × Nat :=
  if pow < 0 then (n, d * base ^ pow.natAbs) else (n * base ^ pow.toNat, d)

def ratBits (n d : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let e : Int := Int.ofNat n.log2 - Int.ofNat d.log2
  let (a,b) := scale 2 n d (-e)
  let e := if a < b then e-1 else e
  if e > 1023 then return 2047 * 2^52
  if e < -1075 then return 0
  let (a,b) := scale 2 n d (52 - max e (-1022))
  let m := roundDiv a b
  if e < -1022 then return m
  return (e + 1022).toNat * 2^52 + m

def digit (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat-48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat-87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat-55
  else 16

def digitsVal (base : Nat) (cs : List Char) : Nat := cs.foldl (fun n c => n*base + digit c) 0

def parse (s : String) : Option Val := do
  let s := s.trimAscii.toString
  let neg := s.startsWith "-"
  let u := (if neg || s.startsWith "+" then (s.drop 1).toString else s).toLower
  let hex := u.startsWith "0x"
  let base := if hex then 16 else 10
  let u := if hex then (u.drop 2).toString else u
  let ep := u.splitOn (if hex then "p" else "e")
  let mant ← ep.head?
  let pow ← match ep.drop 1 with
    | [] => some (0 : Int)
    | [e] => (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
    | _ => none
  let ms := mant.splitOn "."
  guard (ms.length ≤ 2)
  let left := ms[0]?.getD ""
  let right := ms[1]?.getD ""
  let cs := left.toList ++ right.toList
  guard (!cs.isEmpty && cs.all (fun c => digit c < base))
  let n := digitsVal base cs
  let i := if neg then -Int.ofNat n else Int.ofNat n
  if ms.length == 1 && ep.length == 1 && (hex || (i >= -9223372036854775808 && i <= 9223372036854775807)) then
    return .int (wrapInt i)
  let sign := if neg then 2^63 else 0
  let adj := pow - Int.ofNat (right.length * (if hex then 4 else 1))
  let magnitude := (if hex then Int.ofNat n.log2 else Int.ofNat (toString n).length - 1) + adj
  let bits := if n == 0 || magnitude < (if hex then -1075 else -325) then 0
    else if magnitude > (if hex then 1024 else 309) then 2047*2^52
    else let (a,b) := scale (if hex then 2 else 10) n 1 adj
         ratBits a b
  return .float (Float.ofBits (sign + bits).toUInt64)

def zeroes (n : Nat) : String := String.ofList (List.replicate n '0')

def rational (f : Float) : Nat × Nat := Id.run do
  let bits := f.toBits.toNat % 2^63
  let e := bits / 2^52
  let m := bits % 2^52
  return scale 2 (if e == 0 then m else m + 2^52) 1 (Int.ofNat (max e 1) - 1075)

def decimalRep (n d prec : Nat) : Nat × Int := Id.run do
  if n == 0 then return (0,0)
  let e : Int := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  let (a,b) := scale 10 n d (-e)
  let e := if a < b then e-1 else e
  let (a,b) := scale 10 n d (Int.ofNat prec - 1 - e)
  let m := roundDiv a b
  return if m >= 10^prec then (m/10,e+1) else (m,e)

def stripZeroes (s : String) := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)

def general (m : Nat) (e : Int) (prec : Nat) (luaStyle : Bool := true) : String := Id.run do
  if m == 0 then return if luaStyle then "0.0" else "0"
  let ds := stripZeroes (toString m)
  if e < -4 || e >= Int.ofNat prec then
    let ex := toString e.natAbs
    return (ds.take 1).toString ++ (if ds.length > 1 then "." ++ (ds.drop 1).toString else "") ++
      (if e < 0 then "e-" else "e+") ++ zeroes (2-ex.length) ++ ex
  if e < 0 then return "0." ++ zeroes (e.natAbs-1) ++ ds
  let p := e.toNat+1
  if p < ds.length then return (ds.take p).toString ++ "." ++ (ds.drop p).toString
  return ds ++ zeroes (p-ds.length) ++ (if luaStyle then ".0" else "")

def showFloat (f : Float) : String := Id.run do
  let bits := f.toBits.toNat
  let sign := if bits >= 2^63 then "-" else ""
  if f.isNaN then return sign ++ "nan"
  if f.isInf then return sign ++ "inf"
  let (n,d) := rational f
  let (m,e) := decimalRep n d 15
  let (a,b) := scale 10 m 1 (e-14)
  if ratBits a b == bits % 2^63 then return sign ++ general m e 15
  let (m,e) := decimalRep n d 17
  return sign ++ general m e 17

def showVal : Val → String
  | .nil => "nil"
  | .bool true => "true"
  | .bool false => "false"
  | .int i => toString i
  | .float f => showFloat f
  | .nan u => if u >= 0x8000000000000000 then "-nan" else "nan"
  | .str s => s
  | .tab i => "table: 0x" ++ toString (10000+i)
  | .native n => "function: 0x" ++ String.ofList (Nat.toDigits 16 ((hash n).toNat % 1099511627776 + 2199023255552))
  | .fn i => "function: 0x" ++ toString (30000+i)
  | .file i => "file (0x" ++ toString (40000+i) ++ ")"
  | .thread i => "thread: 0x" ++ toString (50000+i)

end LuaVM.Number
