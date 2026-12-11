import Rnr.Types
namespace Rnr.Dump

open Rnr.Types

private def hexDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def escapeChar (acc : String) (c : Char) : String :=
  match c with
  | '"'  => acc ++ "\\\""
  | '\\' => acc ++ "\\\\"
  | '\n' => acc ++ "\\n"
  | '\r' => acc ++ "\\r"
  | '\t' => acc ++ "\\t"
  | _ =>
    let n := c.toNat
    if n == 8 then acc ++ "\\b"
    else if n == 12 then acc ++ "\\f"
    else if n < 32 then ((acc ++ "\\u00").push (hexDigit (n / 16))).push (hexDigit (n % 16))
    else acc.push c

private def quoted (acc s : String) : String :=
  (s.foldl escapeChar (acc.push '"')).push '"'

private def emitOp (acc : String) (op : Op) : String :=
  let acc := quoted (acc ++ "    {\n      \"source\": ") op.source
  quoted (acc ++ ",\n      \"target\": ") op.target ++ "\n    }"

/-- Emit the pretty dump layout; the closing brace is the very last byte. -/
def encode (date : String) (ops : List Op) : String :=
  let start := quoted "{\n  \"date\": " date ++ ",\n  \"operations\": ["
  match ops with
  | [] => start ++ "]\n}"
  | o :: os =>
    let body := os.foldl (fun acc op => emitOp (acc ++ ",\n") op) (emitOp (start ++ "\n") o)
    body ++ "\n  ]\n}"


private abbrev Chars := List Char
private abbrev Parser (α : Type) := Chars → Option (α × Chars)

private def whitespace : Char → Bool
  | ' ' | '\t' | '\r' | '\n' => true
  | _ => false

private def ws (cs : Chars) : Chars := cs.dropWhile whitespace

private def expect (ch : Char) (cs : Chars) : Option Chars :=
  match ws cs with
  | c :: rest => if c == ch then some rest else none
  | [] => none

private def fromHex (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def hexWord (a b c d : Char) : Option Nat := do
  let w ← fromHex a
  let x ← fromHex b
  let y ← fromHex c
  let z ← fromHex d
  return 4096*w + 256*x + 16*y + z

private def shortEscape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

-- A materialized string needs Unicode scalars. In a skipped JSON value
-- each \uXXXX escape only needs to be syntactically well formed.
private def readBody (keep : Bool) : Chars → String → Option Nat → Option (String × Chars)
  | [], _, _ => none
  | '"' :: rest, acc, high =>
    if high.isSome then none else some (acc, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, acc, high => do
    let n ← hexWord a b c d
    if !keep then readBody keep rest acc none
    else
      match high with
      | some h =>
        if 0xdc00 ≤ n && n < 0xe000 then
          let scalar := 0x10000 + (h - 0xd800)*1024 + (n - 0xdc00)
          readBody keep rest (acc.push (Char.ofNat scalar)) none
        else none
      | none =>
        if 0xd800 ≤ n && n < 0xdc00 then readBody keep rest acc (some n)
        else if 0xdc00 ≤ n && n < 0xe000 then none
        else readBody keep rest (acc.push (Char.ofNat n)) none
  | '\\' :: c :: rest, acc, high => do
    guard high.isNone
    let ch ← shortEscape c
    readBody keep rest (if keep then acc.push ch else acc) none
  | '\\' :: [], _, _ => none
  | c :: rest, acc, high =>
    if high.isSome || c.toNat < 32 then none
    else readBody keep rest (if keep then acc.push c else acc) none

private def stringToken (keep : Bool) : Parser String := fun cs => do
  let rest ← expect '"' cs
  readBody keep rest "" none

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def digits1 : Chars → Option Chars
  | c :: cs => if digit c then some (cs.dropWhile digit) else none
  | [] => none

private def skipNumber (cs : Chars) : Option Chars := do
  let unsigned := match cs with | '-' :: rest => rest | rest => rest
  let cs ← match unsigned with | '0' :: rest => some rest | ds => digits1 ds
  let cs ← match cs with | '.' :: rest => digits1 rest | rest => some rest
  match cs with
  | 'e' :: rest | 'E' :: rest =>
    digits1 (match rest with | '+' :: ds | '-' :: ds => ds | ds => ds)
  | rest => some rest

-- Skip unknown fields without constructing their strings, numbers or containers.
mutual
  private def skipValue : Nat → Chars → Option Chars
    | 0, _ => none
    | n+1, cs =>
      match ws cs with
      | '[' :: more =>
        match ws more with
        | ']' :: rest => some rest
        | items => skipItems n items
      | '{' :: more =>
        match ws more with
        | '}' :: rest => some rest
        | fields => skipFields n fields
      | '"' :: more => Prod.snd <$> readBody false more "" none
      | 't' :: 'r' :: 'u' :: 'e' :: rest => some rest
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some rest
      | 'n' :: 'u' :: 'l' :: 'l' :: rest => some rest
      | number => skipNumber number

  private def skipItems : Nat → Chars → Option Chars
    | 0, _ => none
    | n+1, cs => do
      let more ← skipValue n cs
      match ws more with
      | ']' :: rest => some rest
      | ',' :: rest => skipItems n rest
      | _ => none

  private def skipFields : Nat → Chars → Option Chars
    | 0, _ => none
    | n+1, cs => do
      let (_, more) ← stringToken false cs
      let more ← expect ':' more
      let more ← skipValue n more
      match ws more with
      | '}' :: rest => some rest
      | ',' :: rest => skipFields n rest
      | _ => none
end

-- Both records have exactly two required fields. Extra keys are ignored,
-- but repeated known keys are rejected (including escaped spellings).
private def readFields (limit : Nat) (ka : String) (pa : Parser α) (kb : String) (pb : Parser β) :
    Nat → Option α → Option β → Parser (α × β)
  | 0, _, _, _ => none
  | n+1, a, b, cs => do
    let (key, more) ← stringToken true cs
    let more ← expect ':' more
    let (a', b', xs) ←
      if key == ka then do
        guard a.isNone
        let (v, xs) ← pa more
        pure (some v, b, xs)
      else if key == kb then do
        guard b.isNone
        let (v, xs) ← pb more
        pure (a, some v, xs)
      else do
        let xs ← skipValue limit more
        pure (a, b, xs)
    match ws xs with
    | ',' :: rest => readFields limit ka pa kb pb n a' b' rest
    | '}' :: rest =>
      let first ← a'
      let second ← b'
      return ((first, second), rest)
    | _ => none

private def record (limit : Nat) (ka : String) (pa : Parser α) (kb : String) (pb : Parser β) :
    Parser (α × β) := fun cs =>
  match ws cs with
  | '{' :: fields => readFields limit ka pa kb pb limit none none fields
  | '[' :: cs => do
    let (a, cs) ← pa cs
    let cs ← expect ',' cs
    let (b, cs) ← pb cs
    let rest ← expect ']' cs
    return ((a, b), rest)
  | _ => none

private def readOp (limit : Nat) : Parser Op := fun cs => do
  let ((src, dst), rest) ← record limit "source" (stringToken true) "target" (stringToken true) cs
  return (⟨src, dst⟩, rest)

private def opItems (limit : Nat) : Nat → List Op → Parser (List Op)
  | 0, _, _ => none
  | n+1, rev, cs => do
    let (op, xs) ← readOp limit cs
    let rev := op :: rev
    match ws xs with
    | ',' :: rest => opItems limit n rev rest
    | ']' :: rest => some (rev.reverse, rest)
    | _ => none

private def readOps (limit : Nat) : Parser (List Op) := fun cs => do
  let xs ← expect '[' cs
  match ws xs with
  | ']' :: rest => some ([], rest)
  | items => opItems limit limit [] items

/-- Decode the operations in stored order. The date must be a string but its
contents are not interpreted. The entire input, apart from JSON whitespace,
must belong to the dump. -/
def decode (s : String) : Option (List Op) := do
  -- A field or item consumes at least one byte, and every two levels
  -- of skipValue/skipItems recursion consume at least one delimiter.
  let limit := 2 * s.utf8ByteSize + 3
  let ((_, ops), rest) ← record limit "date" (stringToken true) "operations" (readOps limit) s.toList
  guard (ws rest).isEmpty
  return ops

end Rnr.Dump
