import Css.Types
namespace Css.Hash

-- SipHash-1-3 with both keys zero, as for Rust's DefaultHasher::new().
private structure State where
  a : UInt64 := 0x736f6d6570736575
  b : UInt64 := 0x646f72616e646f6d
  c : UInt64 := 0x6c7967656e657261
  d : UInt64 := 0x7465646279746573

private def rotl (x n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

private def round (s : State) : State :=
  let a := s.a + s.b
  let b := rotl s.b 13 ^^^ a
  let c := s.c + s.d
  let d := rotl s.d 16 ^^^ c
  let a := rotl a 32 + d
  let c := c + b
  ⟨a, rotl b 17 ^^^ c, rotl c 32, rotl d 21 ^^^ a⟩

private def compress (s : State) (word : UInt64) : State :=
  let t := round { s with d := s.d ^^^ word }
  { t with a := t.a ^^^ word }

-- Accumulate each little-endian word, keeping only the unfinished tail.
private structure Stream where
  state : State := {}
  word : UInt64 := 0
  shift : UInt64 := 0

private def push (st : Stream) (byte : UInt8) : Stream :=
  let word := st.word ||| (byte.toUInt64 <<< st.shift)
  if st.shift == 56 then { state := compress st.state word }
  else { st with word, shift := st.shift + 8 }

private def hashStr (s : String) : UInt64 :=
  let bytes := s.toUTF8
  -- Hash for str appends 0xff. This can itself complete a word.
  let st := push (bytes.data.foldl push {}) 0xff
  let last := st.word ||| ((bytes.size.toUInt64 + 1) <<< 56)
  let t := compress st.state last
  let u := round (round (round { t with c := t.c ^^^ 0xff }))
  u.a ^^^ u.b ^^^ u.c ^^^ u.d

private def alphabet : Array Char :=
  "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ1234567890_-".toList.toArray

private def sextet (x : UInt64) : Char :=
  alphabet[(x &&& 63).toNat]?.getD '_'

-- Unpadded base64 of the low four bytes, serialized least significant first.
private def encode (h : UInt64) (escapeDigit : Bool) : String :=
  let byte (shift : UInt64) := (h >>> shift) &&& (0xff : UInt64)
  let bits := (byte 0 <<< 24) ||| (byte 8 <<< 16) ||| (byte 16 <<< 8) ||| byte 24
  let first := sextet (bits >>> 26)
  let code := String.ofList [first, sextet (bits >>> 20), sextet (bits >>> 14),
    sextet (bits >>> 8), sextet (bits >>> 2), sextet (bits <<< 4)]
  if escapeDigit && first.isDigit then "_" ++ code else code

def hashLiteral (s : String) (escapeDigit : Bool) := encode (hashStr s) escapeDigit

def hash (path : String) (escapeDigit : Bool) : String :=
  let name := if path.startsWith "./" then (path.drop 2).toString else path
  encode (hashStr name) escapeDigit

end Css.Hash
