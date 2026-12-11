import Hush.Raw
import LojitaCtx.Posix.Types
namespace Hush.ExtraBytes
open LojitaCtx.Posix

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

def hexVal (n : Nat) : Option Nat :=
  if 48 ≤ n && n ≤ 57 then some (n-48)
  else if 65 ≤ n && n ≤ 70 then some (n-55)
  else if 97 ≤ n && n ≤ 102 then some (n-87)
  else none

def hexEncode (xs : Bytes) : String :=
  String.ofList (xs.flatMap fun x => [hexDigit (x.toNat/16), hexDigit (x.toNat%16)])

private def hexAt (c : Char) (pos : Nat) : Except String Nat :=
  (hexVal c.toNat).elim (.error ("Invalid character '" ++ String.singleton c ++
    "' at position " ++ toString pos)) Except.ok

private def hexPairs : List Char → Nat → Bytes → Except String Bytes
  | [], _, acc => .ok acc.reverse
  | a :: b :: rest, i, acc => do
    let hi ← hexAt a i
    let lo ← hexAt b (i+1)
    hexPairs rest (i+2) ((16 * hi + lo).toUInt8 :: acc)
  | [_], _, _ => .error "Odd number of digits"

def hexDecode (s : String) : Except String Bytes :=
  if s.utf8ByteSize % 2 != 0 then .error "Odd number of digits"
  else hexPairs s.toList 0 []

def sextet (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n) else
  if n < 52 then Char.ofNat (97 + n - 26) else
  if n < 62 then Char.ofNat (48 + n - 52) else
  if n == 62 then '+' else '/'

private def emit64 (s : String) (a b c : UInt8) (count : Nat) : String :=
  let x := a.toNat
  let y := b.toNat
  let z := c.toNat
  (((s.push (sextet (x / 4))).push (sextet ((x%4)*16+y/16))).push
    (if count ≥ 2 then sextet ((y%16)*4+z/64) else '=')).push
    (if count == 3 then sextet (z%64) else '=')

private def enc64 (acc : String) : Bytes → String
  | [] => acc
  | [a] => emit64 acc a 0 0 1
  | [a,b] => emit64 acc a b 0 2
  | a::b::c::rest => enc64 (emit64 acc a b c 3) rest

def base64Encode := enc64 ""

private def sextetAt (c : UInt8) (pos : Nat) : Except String Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then .ok (n-65)
  else if 97 ≤ n && n ≤ 122 then .ok (n-97+26)
  else if 48 ≤ n && n ≤ 57 then .ok (n-48+52)
  else if n == 43 then .ok 62 else if n == 47 then .ok 63
  else .error ("Invalid byte " ++ toString n ++ ", offset " ++ toString pos ++ ".")

private def trailing (v i : Nat) : String :=
  "Invalid last symbol " ++ toString v ++ ", offset " ++ toString i ++ "."

private def dec64 : Bytes → Nat → Bytes → Except String Bytes
  | [], _, acc => .ok acc.reverse
  | a::b::c::d::rest, pos, acc => do
    let x ← sextetAt a pos
    let y ← sextetAt b (pos+1)
    let acc := (4*x+y/16).toUInt8 :: acc
    if c == 61 then
      if !(rest.isEmpty && d == 61) then throw ("Invalid byte 61, offset " ++ toString (pos+2) ++ ".")
      if y%16 != 0 then throw (trailing b.toNat (pos+1))
      return acc.reverse
    let z ← sextetAt c (pos+2)
    let acc := (16*(y%16)+z/4).toUInt8 :: acc
    if d == 61 then
      if !rest.isEmpty then throw ("Invalid byte 61, offset " ++ toString (pos+3) ++ ".")
      if z%4 != 0 then throw (trailing c.toNat (pos+2))
      return acc.reverse
    let w ← sextetAt d (pos+3)
    dec64 rest (pos+4) ((64*(z%4)+w).toUInt8 :: acc)
  | _, _, _ => .error "Invalid input length"

def base64Decode (s : String) : Except String Bytes :=
  let xs := Hush.Raw.encode s
  if xs.length % 4 == 1 then .error "Encoded text cannot have a 6-bit remainder."
  else dec64 (xs ++ List.replicate ((4 - xs.length % 4) % 4) 61) 0 []

end Hush.ExtraBytes

