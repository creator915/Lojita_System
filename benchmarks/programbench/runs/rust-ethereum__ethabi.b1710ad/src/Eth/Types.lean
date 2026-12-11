import LojitaCtx.Posix.Types
namespace Eth.Types

abbrev Bytes := List UInt8
abbrev R := Except String

inductive Ty where
  | uint (bits : Nat)
  | sint (bits : Nat)
  | address
  | bool
  | string
  | bytes
  | fixedBytes (len : Nat)
  | array (elem : Ty)
  | fixedArray (elem : Ty) (len : Nat)
  | tuple (elems : List Ty)
  deriving Inhabited

inductive Val where
  | num (n : Nat)
  | addr (bs : Bytes)
  | flag (b : Bool)
  | str (s : String)
  | bytes (bs : Bytes)
  | fixedBytes (bs : Bytes)
  | array (els : List Val)
  | fixedArray (els : List Val)
  | tuple (els : List Val)
  deriving Inhabited

structure Param where
  name : String
  ty : Ty
  indexed : Bool := false
  deriving Inhabited

structure Item where
  kind : String
  name : String
  inputs : List Param := []
  outputs : List Param := []
  anonymous : Bool := false
  deriving Inhabited

def nybble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then n + 48 else n + 87)

private def badHex (b : UInt8) (pos : Nat) : String :=
  let n := b.toNat
  let lit := match n with
    | 0 => "\\0"
    | 9 => "\\t"
    | 10 => "\\n"
    | 13 => "\\r"
    | 39 => "\\'"
    | 92 => "\\\\"
    | _ =>
      if n < 32 || (127 ≤ n && n ≤ 160) || n == 173 then
        let digits := if n < 16 then [hexDigit n] else [hexDigit (n/16), hexDigit (n%16)]
        "\\u{" ++ String.ofList digits ++ "}"
      else String.singleton (Char.ofNat n)
  "Invalid character '" ++ lit ++ "' at position " ++ toString pos

private def hexScan : List UInt8 → Nat → Bytes → R Bytes
  | a :: b :: bs, pos, rev => do
    let some x := nybble (Char.ofNat a.toNat) | throw (badHex a pos)
    let some y := nybble (Char.ofNat b.toNat) | throw (badHex b (pos+1))
    hexScan bs (pos+2) (UInt8.ofNat (16*x+y) :: rev)
  | [], _, rev => .ok rev.reverse
  | _, _, _ => .error "Odd number of digits"

def readHexAux (bs : List UInt8) (pos : Nat) : R Bytes := hexScan bs pos []

def readHex (s : String) : R Bytes :=
  if s.utf8ByteSize % 2 == 1 then .error "Odd number of digits" else readHexAux s.toUTF8.data.toList 0

def hex (bs : Bytes) : String :=
  String.ofList (bs.flatMap (fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]))

def numOfBytes (bs : Bytes) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0

def word (n : Nat) : Bytes :=
  (List.range 32).reverse.map (fun i => UInt8.ofNat (n >>> (8*i)))

private def boundary (bs : ByteArray) (i : Nat) : Bool :=
  (bs.data[i]?.getD 0).toNat / 64 != 2

private def containing (atByte : Nat) : List Char → Nat → Option (Char × Nat × Nat)
  | [], _ => none
  | c :: cs, lo =>
    let hi := lo + c.utf8Size
    if atByte < hi then some (c, lo, hi) else containing atByte cs hi

private def badIndex (s : String) (loc : String) (i : Nat) : String :=
  match containing i s.toList 0 with
  | some (c, lo, hi) =>
    "PANIC:\nthread 'main' (7) panicked at " ++ loc ++
    ":\nbyte index " ++ toString i ++ " is not a char boundary; it is inside '" ++
    String.singleton c ++ "' (bytes " ++ toString lo ++ ".." ++ toString hi ++ ") of `" ++ s ++
    "`\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace"
  | none => "Invalid data"

/-- Slice at byte positions without introducing a failing index operation. -/
def checkedSlice (s : String) (bs : ByteArray) (loc : Option String) (lo hi : Nat) : R String :=
  let invalid i := loc.elim "Invalid data" (fun site => badIndex s site i)
  if lo > hi || hi > bs.size then .error "Invalid data"
  else if !boundary bs lo then .error (invalid lo)
  else if !boundary bs hi then .error (invalid hi)
  else
    match String.fromUTF8? (bs.extract lo hi) with
    | some v => .ok v
    | none => .error "Invalid data"

end Eth.Types
