import Eth.Types
import Eth.TypeRead
import Eth.Fields
namespace Eth.Parse

open Eth.Types

private def invalid {α : Type} : R α := .error "Invalid data"

private def withCause (label why : String) : String :=
  label ++ ": " ++ why ++ "\n\nCaused by:\n    " ++ why

def parseTy := Eth.TypeRead.parseTy
def tyName := Eth.TypeRead.tyName

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def hexBytes (s : String) : R Bytes :=
  match readHex s with
  | .ok bs => .ok bs
  | .error why => .error (withCause "Hex parsing error" why)

private def unprefixHex (s : String) : String :=
  if s.startsWith "0x" then (s.drop 2).toString else s

private def exactBytes (n : Nat) (s : String) : R Bytes := do
  let bs ← hexBytes s
  if bs.length == n then return bs
  else invalid

private def abiWord (s : String) : R Nat := numOfBytes <$> exactBytes 32 s

private def modulus : Nat := 2^256

private def digitError {α : Type} : R α := .error "Uint parse error: InvalidCharacter"

private def lengthError {α : Type} : R α := .error "Uint parse error: InvalidLength"

private def readMagnitude : List Char → Nat → R Nat
  | [], n => .ok n
  | c :: cs, n =>
    if !isDigit c then digitError
    else
      let next := n*10 + (c.toNat - 48)
      if next >= modulus then lengthError
      else readMagnitude cs next

private def unitPlaces : String → Option Nat
  | "wei" => some 0
  | "gwei" | "nanoether" | "nano" => some 9
  | "ether" => some 18
  | _ => none

private def unitSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
    n == 0x205F || n == 0x3000

private def scaledAmount (s : String) : R Nat := do
  let cs := s.toList
  let integer := cs.takeWhile isDigit
  if integer.isEmpty then digitError
  let rest := cs.dropWhile isDigit
  let (fraction, suffix) ← match rest with
    | '.' :: tail =>
      let digits := tail.takeWhile isDigit
      if digits.isEmpty then digitError else pure (digits, tail.dropWhile isDigit)
    | _ => pure ([], rest)
  let some places := unitPlaces (String.ofList (suffix.dropWhile unitSpace)) | digitError
  if fraction.length > places then digitError
  let n ← readMagnitude integer 0
  let f ← readMagnitude fraction 0
  let total := n * 10^places + f * 10^(places-fraction.length)
  if total >= modulus then digitError
  return total

private def decimalUint (s : String) : R Nat :=
  match readMagnitude s.toList 0 with
  | .ok n => .ok n
  | .error e =>
    if e == "Uint parse error: InvalidCharacter" then scaledAmount s
    else .error e

private def decimalInt (s : String) : R Nat := do
  let (neg, digits) := match s.toList with
    | '-' :: cs => (true,cs.dropWhile (· == '-'))
    | cs => (false,cs)
  let n ← readMagnitude digits 0
  if neg then
    if n > 2^255 then throw "int256 parse error: Underflow"
    else return (modulus - n) % modulus
  else if n >= 2^255 then throw "int256 parse error: Overflow"
  else return n

-- A full ABI word is already in the strict representation even in lenient mode.
private def tokenizeNumber (s : String) (signed lenient : Bool) : R Nat :=
  if !lenient then abiWord s
  else
    let decimal := fun _ : Unit => if signed then decimalInt s else decimalUint s
    if s.utf8ByteSize == 64 then
      match abiWord s with
      | .ok n => .ok n
      | .error _ => decimal ()
    else decimal ()

mutual
  def parseVal (ty : Ty) (s : String) (lenient : Bool) : R Val := do
    match ty with
    | .bool =>
      match s with
      | "true" | "1" => return .flag true
      | "false" | "0" => return .flag false
      | _ => invalid
    | .string => return .str s
    | .uint _ => return .num (← tokenizeNumber s false lenient)
    | .sint _ => return .num (← tokenizeNumber s true lenient)
    | .address => return .addr (← exactBytes 20 (unprefixHex s))
    | .fixedBytes n => return .fixedBytes (← exactBytes n (unprefixHex s))
    | .bytes => return .bytes (← hexBytes (unprefixHex s))
    | .array elem =>
      let fields ← Eth.Fields.split true s
      return .array (← fields.mapM (fun field => parseVal elem field lenient))
    | .fixedArray elem n =>
      let fields ← Eth.Fields.split true s
      let els ← fields.mapM (fun field => parseVal elem field lenient)
      if els.length != n then invalid
      return .fixedArray els
    | .tuple tys =>
      let fields ← Eth.Fields.split false s
      return .tuple (← parseTupleVals tys fields lenient)

  -- A supplied tuple may be a prefix of its declared type but may not exceed it.
  private def parseTupleVals (tys : List Ty) (fields : List String) (lenient : Bool) : R (List Val) := do
    match tys, fields with
    | _, [] => return []
    | ty :: ts, f :: fs =>
      let v ← parseVal ty f lenient
      return v :: (← parseTupleVals ts fs lenient)
    | [], _ :: _ => invalid
end

end Eth.Parse
