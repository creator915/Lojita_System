import LojitaCtx.Posix.Types
import B3sum.Types
namespace B3sum.CheckLine

open LojitaCtx.Posix B3sum.Types

private def utf8 (bs : Bytes) : Except String String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => .ok s
  | none => .error "stream did not contain valid UTF-8"

-- Accept a line with or without its LF. A run of CRs at the end of the
-- content is not part of the name; all other whitespace is significant.
private def stripEol (line : Bytes) : Bytes :=
  let rev := match line.reverse with
    | 10 :: tail => tail
    | xs => xs
  (rev.dropWhile (· == 13)).reverse

-- Split at the first occurrence of a nonempty ASCII delimiter.
private def cutFirst (sep input : Bytes) : Option (Bytes × Bytes) :=
  go input []
where
  go : Bytes → Bytes → Option (Bytes × Bytes)
    | [], _ => none
    | b :: bs, rev =>
      if sep.isPrefixOf (b :: bs) then some (rev.reverse, (b :: bs).drop sep.length)
      else go bs (b :: rev)

private def fields (line : Bytes) : Option (Bytes × Bytes) :=
  if let some plain := cutFirst (bytes "  ") line then some plain
  else
    let tag := bytes "BLAKE3 ("
    if tag.isPrefixOf line then do
      -- The tagged path can itself contain ") = ". Split from the right.
      let (rh, rp) ← cutFirst (bytes ") = ").reverse (line.drop tag.length).reverse
      return (rh.reverse, rp.reverse)
    else none

private def nibble (b : UInt8) : Option UInt8 :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x61 + 10)
  else none

private def hexPairs : Bytes → Option Bytes
  | [] => some []
  | [b] => none
  | hi :: lo :: rest => do
    let h ← nibble hi
    let l ← nibble lo
    return (h * 16 + l) :: (← hexPairs rest)

private def unescape (raw : String) : Except String String :=
  go raw.toList []
where
  go : List Char → List Char → Except String String
    | [], rev => .ok (String.ofList rev.reverse)
    | '\\' :: 'n' :: cs, rev  => go cs ('\n' :: rev)
    | '\\' :: 'r' :: cs, rev  => go cs ('\r' :: rev)
    | '\\' :: '\\' :: cs, rev => go cs ('\\' :: rev)
    | '\\' :: _, _ => .error "Invalid backslash escape"
    | c :: cs, rev => go cs (c :: rev)

/-- Parse one manifest record. EOF is handled by the caller, so an empty
line is an error, not a skipped record. Errors omit the CLI's "b3sum: " prefix. -/
def parse (line : List UInt8) : Except String (Option CheckEntry) := do
  -- Validate even bytes in a field that would otherwise fail a syntax check.
  let _ ← utf8 line
  let text := stripEol line
  if text.isEmpty then throw "Empty line"
  let (marked, body) := match text with
    | 92 :: tail => (true, tail)
    | xs => (false, xs)
  let some (hash, name) := fields body | throw "Invalid check line format"
  if hash.length != 64 then throw "Invalid hash length"
  let some digest := hexPairs hash | throw "Invalid hex"
  let raw ← utf8 name
  let path ← if marked then unescape raw else pure raw
  if path.isEmpty then throw "empty file path"
  if path.contains (Char.ofNat 0) then throw "Null character in path"
  return some { path, digest, display := if marked then "\\" ++ raw else raw }

end B3sum.CheckLine
