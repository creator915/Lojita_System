import LuaVM.Types
import LuaVM.StrBase
namespace LuaVM.Utf8Lib
open LuaVM.Types LuaVM.StrBase

def charpattern : String := String.ofList
  (['[',fromByte 0,'-',fromByte 127,fromByte 194,'-',fromByte 253,']',
    '[',fromByte 128,'-',fromByte 191,']','*'])

def cont (b : Nat) := 128 ≤ b && b < 192

def encoding (cp : Nat) : List Char := Id.run do
  if cp < 128 then return [fromByte cp]
  let (n,lead) := if cp < 2048 then (1,192) else if cp < 65536 then (2,224)
    else if cp < 2097152 then (3,240) else if cp < 67108864 then (4,248) else (5,252)
  let rec emit : Nat → Nat → List Char → List Char
    | 0, v, tail => fromByte (lead+v) :: tail
    | k+1, v, tail => emit k (v/64) (fromByte (128+v%64) :: tail)
  return emit n cp []

-- Decode the full sequence beginning at i, even if a caller's requested
-- *starting-byte* interval ends in the middle of it.
def decode (s : Buf) (i : Nat) (lax : Bool) : Option (Nat × Nat) := do
  if i ≥ s.size then none else
    let b := byte s i
    if b < 128 then return (b,i+1)
    let (n,lead,minVal) := if b < 192 then (0,0,0) else if b < 224 then (1,192,128)
      else if b < 240 then (2,224,2048) else if b < 248 then (3,240,65536)
      else if b < 252 then (4,248,2097152) else if b < 254 then (5,252,67108864) else (0,0,0)
    if n == 0 || i+n ≥ s.size then none else
      let rec readTail : Nat → Nat → Nat → Option Nat
        | 0, _, v => some v
        | k+1, j, v =>
          let b := byte s j
          if cont b then readTail k (j+1) (64*v+(b-128)) else none
      let v ← readTail n (i+1) (b-lead)
      if v < minVal || (!lax && (v > 1114111 || (55296 ≤ v && v ≤ 57343))) then none
      else return (v,i+n+1)

def uChar (name : String) (xs : List Val) : M (List Val) := do
  let chunks ← xs.zipIdx.mapM fun (_,k) => do
    let v ← intArg name xs (k+1)
    if v < 0 || v > 2147483647 then bad name (k+1) "value out of range" else
      pure (encoding v.toNat)
  return [.str (String.ofList chunks.flatten)]

def codeRange (name : String) (xs : List Val) (wantLen : Bool) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let i ← optInt name xs 2 1
  let j ← optInt name xs 3 (if wantLen then -1 else i)
  let lo := relative i s.size
  let hi := relative j s.size
  if lo < 1 || (wantLen && lo > (s.size : Int)+1) then bad name 2 "initial position out of bounds"
  if hi > (s.size : Int) then bad name 3 "final position out of bounds"
  let lax := (arg xs 4).truth
  let rec loop : Nat → Nat → Nat → List Val → M (List Val)
    | fuel, pos, count, acc => do
      if pos ≥ hi.toNat then return if wantLen then [intV count] else acc.reverse
      match fuel with
      | 0 => return if wantLen then [intV count] else acc.reverse
      | k+1 =>
        let some (v,next) := decode s pos lax |
          if wantLen then return [.nil,intV (pos+1)] else failLua "invalid UTF-8 code"
        loop k next (count+1) (if wantLen then acc else intV v :: acc)
  loop s.size (lo-1).toNat 0 []

def headAt (s : Buf) (i : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k+1 => if cont (byte s (k+1)) then go k else k+1
  go i

def skipCont (s : Buf) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j => if cont (byte s j) then go k (j+1) else j
  go (s.size-i) i

def offset (name : String) (xs : List Val) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let n ← intArg name xs 2
  let init := relative (← optInt name xs 3 (if n < 0 then s.size+1 else 1)) s.size
  if init < 1 || init > (s.size : Int)+1 then bad name 3 "position out of bounds"
  let i := (init-1).toNat
  let positions (j : Nat) := [intV (j+1), intV (max (j+1) (skipCont s (j+1)))]
  if n == 0 then return positions (headAt s i)
  if cont (byte s i) then failLua "initial position is a continuation byte"
  if n < 0 then
    let rec back : Nat → Nat → Option Nat
      | 0, j => some j
      | _+1, 0 => none
      | k+1, j+1 => back k (headAt s j)
    return ((back n.natAbs i).map positions).getD [.nil]
  else
    let rec fwd : Nat → Nat → Option Nat
      | 0, j => some j
      | k+1, j => if j == s.size then none else fwd k (skipCont s (j+1))
    return ((fwd (n.toNat-1) i).map positions).getD [.nil]

def iter := "utf8.codes#iter"
def iterLax := "utf8.codes#lax"

def codes (name : String) (xs : List Val) : M (List Val) := do
  let s ← strArg name xs 1
  if cont (byte (buf s) 0) then failLua "invalid UTF-8 code"
  return [.native (if (arg xs 2).truth then iterLax else iter),.str s,.int 0]

def nextCode (name : String) (xs : List Val) : M (List Val) := do
  let s := buf (← strArg name xs 1)
  let prev := (asInt? (arg xs 2)).getD 0
  let pos := if prev == 0 then 0 else skipCont s prev.toNat
  if prev < 0 || pos ≥ s.size then return []
  let some (v,next) := decode s pos (name == iterLax) | failLua "invalid UTF-8 code"
  if cont (byte s next) then failLua "invalid UTF-8 code"
  return [intV (pos+1),intV v]

def run (name : String) (xs : List Val) : M (List Val) :=
  match name with
  | "utf8.char" => uChar name xs
  | "utf8.codepoint" => codeRange name xs false
  | "utf8.len" => codeRange name xs true
  | "utf8.offset" => offset name xs
  | "utf8.codes" => codes name xs
  | "utf8.codes#iter" | "utf8.codes#lax" => nextCode name xs
  | _ => failLua ("unknown utf8 function '" ++ name ++ "'")

end LuaVM.Utf8Lib
