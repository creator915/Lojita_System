import Fig.Types
import Std.Data.HashMap.Basic
namespace Fig.FontParse

open Fig.Types

-- A record separator is LF, CRLF, or CR. Empty records are significant (a
-- comment or a glyph row); a separator at EOF does not start another record.
private def foldLines {α : Type} (step : α → List UInt8 → Except String α)
    (data : List UInt8) (start : α) : Except String α :=
  go data [] start
where
  go : List UInt8 → List UInt8 → α → Except String α
    | [], _, st => .ok st
    | 13 :: 10 :: bs, rev, st
    | 10 :: bs, rev, st
    | 13 :: bs, rev, st => do
        let st' ← step st rev.reverse
        go bs [] st'
    | b :: bs, rev, st => go bs (b :: rev) st

private def byteChars (line : List UInt8) : List Char :=
  line.map fun b => Char.ofNat b.toNat

private def continuation (b : UInt8) : Bool := 128 ≤ b && b < 192

-- Convert each physical row to display cells. An invalid multibyte
-- sequence terminates its printable prefix, not the entire font.
private def decodePrefix : List UInt8 → List Char → List Char
  | [], acc => acc.reverse
  | b :: bs, acc =>
    if b == 0 then acc.reverse
    else if b < 128 then decodePrefix bs (Char.ofNat b.toNat :: acc)
    else if b < 194 then acc.reverse
    else if b < 224 then
      match bs with
      | d :: rest => if continuation d then
          decodePrefix rest (Char.ofNat ((b.toNat - 192) * 64 + d.toNat - 128) :: acc)
        else acc.reverse
      | [] => acc.reverse
    else if b < 240 then
      match bs with
      | d :: e :: rest =>
        let n := ((b.toNat - 224) * 64 + d.toNat - 128) * 64 + e.toNat - 128
        if continuation d && continuation e && n ≥ 2048 && !(n ≥ 0xd800 && n < 0xe000) then
          decodePrefix rest (Char.ofNat n :: acc)
        else acc.reverse
      | _ => acc.reverse
    else if b ≤ 244 then
      match bs with
      | d :: e :: f :: rest =>
        let n := (((b.toNat - 240) * 64 + d.toNat - 128) * 64 + e.toNat - 128) * 64 + f.toNat - 128
        if continuation d && continuation e && continuation f && n ≥ 65536 && n ≤ 0x10ffff then
          decodePrefix rest (Char.ofNat n :: acc)
        else acc.reverse
      | _ => acc.reverse
    else acc.reverse

private def white (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

private def digit (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 65 + 10
  else if 97 ≤ n && n ≤ 102 then n - 97 + 10
  else 16

-- Limit the accumulator, not just the final value: a malformed very long
-- numeral shouldn't cause repeated big-integer multiplications.
private def magnitude (base : Nat) (cs : List Char) : Option (Nat × List Char) :=
  match cs with
  | [] => none
  | c :: rest => if digit c < base then loop rest (digit c) else none
where
  loop : List Char → Nat → Option (Nat × List Char)
    | [], n => some (n, [])
    | c :: rest, n =>
        if white c then some (n, c :: rest)
        else
          let d := digit c
          let v := n * base + d
          if d < base && v ≤ 0xffffffffffffffff then loop rest v else none

private def tagBase (cs : List Char) : Nat × List Char :=
  match cs with
  | '0' :: 'x' :: ds | '0' :: 'X' :: ds => (16, ds)
  | '0' :: _ => (8, cs)
  | _ => (10, cs)

private def number (tag : Bool) (cs : List Char) : Option (Int × List Char) := do
  let (neg, ds) := match cs.dropWhile white with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  let (base, ds) := if tag then tagBase ds else (10, ds)
  let (v, rest) ← magnitude base ds
  return (if neg then -(Int.ofNat v) else Int.ofNat v, rest)

private def bad := "Not a FIGlet 2 font file"
private def wide := "character is too wide"

private def header (tlf : Bool) (line : List UInt8) : Except String (Font × Nat) := do
  let fields := byteChars (line.drop 6)
  let some (height, fields) := number false fields | throw wide
  let some (_, fields) := number false fields | throw wide
  let some (len, fields) := number false fields | throw wide
  if len > 255 then throw wide
  if line.take 4 != bytes (if tlf then "tlf2" else "flf2") then throw bad
  let some (old, fields) := number false fields | throw bad
  let some (comments, fields) := number false fields | throw bad
  if height > 4096 then throw bad
  let (dir, rest) := (number false fields).getD (0, [])
  let layout := match number false rest with
    | some (n, _) => n.toNat
    | none => if old < 0 then 0 else if old == 0 then 64 else 128 ||| old.toNat
  let hb := Char.ofNat (line.getD 5 0).toNat
  return (⟨max 1 height.toNat, hb, layout, dir != 0, tlf, {}⟩, comments.toNat)

private def removeMark (chars : List Char) : Row :=
  match chars.reverse.dropWhile white with
  | [] => #[]
  | mark :: more => (more.dropWhile (· == mark)).reverse.toArray

private def row (previous : Row) (line : List UInt8) : Row := Id.run do
  let chars := decodePrefix line []
  if (String.ofList chars).utf8ByteSize == line.length then return removeMark chars
  -- Legacy multibyte FIGfiles can have a partial row. Keep the converted
  -- prefix and use the preceding row for columns not replaced by conversion.
  let n := chars.length
  if n < previous.size then
    return removeMark (chars ++ (previous.extract n previous.size).toList)
  return chars.toArray

private def untagged : List Int :=
  (List.range 95).map (fun i => Int.ofNat (i + 32)) ++ [196, 214, 220, 228, 246, 252, 223]

private structure Reader where
  font : Font
  comments : Nat
  -- Nonempty while reading an untagged glyph or the body after a code tag.
  keys : List Int := untagged
  rows : Glyph := #[]

-- Keep actual row lengths: legacy variable-length rows are emitted as
-- written (not space-padded), especially under full-width layout.
private def finishGlyph (s : Reader) (k : Int) (next : List Int) : Except String Reader := do
  let g := s.rows ++ Array.replicate (s.font.height - s.rows.size) #[]
  return { s with font := { s.font with glyphs := s.font.glyphs.insert k g }
                  keys := next, rows := #[] }

private def bodyLine (s : Reader) (line : List UInt8) : Except String Reader := do
  if s.comments != 0 then return { s with comments := s.comments - 1 }
  match s.keys with
  | [] =>
    -- Only recognize a tag *between* glyphs. Its trailing annotation is
    -- opaque (and need not have the encoding of the glyph data).
    match number true (byteChars line) with
    | none => return s
    | some (k, _) => return { s with keys := [k] }
  | k :: more =>
    let r := row (s.rows.back?.getD #[]) line
    let s := { s with rows := s.rows.push r }
    if s.rows.size == s.font.height then finishGlyph s k more else return s

private def readLine (tlf : Bool) (s : Option Reader) (line : List UInt8) :
    Except String (Option Reader) := do
  match s with
  | some s => return some (← bodyLine s line)
  | none =>
    let (f, n) ← header tlf line
    return some { font := f, comments := n }

def parseAs (tlf : Bool) (data : List UInt8) : Except String Fig.Types.Font := do
  let some s ← foldLines (readLine tlf) data none
    | throw wide
  -- Early EOF: keep complete glyphs, and blank-pad a last partial glyph.
  -- Do not manufacture a glyph for a tag with no body or for unread codes.
  match s.keys with
  | k :: more =>
    if !s.rows.isEmpty then return (← finishGlyph s k more).font else return s.font
  | [] => return s.font

def parse (data : List UInt8) : Except String Font :=
  parseAs (data.take 4 == bytes "tlf2") data

end Fig.FontParse
