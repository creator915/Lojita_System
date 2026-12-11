import Amber.ReUnicodeData
namespace Amber.ReUnicode

private def unpack (s : String) (deltas := true) : Array Nat := Id.run do
  let mut result := #[]
  let mut acc := 0
  let mut base := 0
  if s.isEmpty then return #[]
  for c in s.toList do
    if c == '.' then
      result := result.push (base + acc)
      if deltas then base := base + acc
      acc := 0
    else
      let d := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
      acc := 36 * acc + d
  return result.push (base + acc)

-- Number of (inclusive) interval transitions at or before n.
private def upperBound (bounds : Array Nat) (n : Nat) : Nat :=
  go bounds.size 0 bounds.size
where
  go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if bounds[mid]! ≤ n then go fuel (mid + 1) hi else go fuel lo mid
      else lo

private def inTable (bounds : Array Nat) (c : Char) : Bool :=
  upperBound bounds c.toNat % 2 == 1

private def lookup (rows : ReUnicodeData.Rows) (key : String) : Option String := do
  let (_, bits) ← rows.find? (fun (names, _) => (names.splitOn "|").contains key)
  return bits

private def table (rows : ReUnicodeData.Rows) (key : String) : Array Nat :=
  unpack ((lookup rows key).getD "")

private def wordSet := unpack ReUnicodeData.wordTable
private def alphaSet := table ReUnicodeData.bin "alphabetic"
private def numSet := table ReUnicodeData.gc "n"
private def digitSet := table ReUnicodeData.gc "nd"
private def spaceSet := table ReUnicodeData.bin "whitespace"

private def letter7 (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
private def digit7 (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def word (c : Char) : Bool :=
  if c.toNat < 128 then letter7 c || digit7 c || c == '_' else inTable wordSet c
def alphabetic (c : Char) : Bool :=
  if c.toNat < 128 then letter7 c else inTable alphaSet c
def number (c : Char) : Bool :=
  if c.toNat < 128 then digit7 c else inTable numSet c
def digit (c : Char) : Bool :=
  if c.toNat < 128 then digit7 c else inTable digitSet c
def space (c : Char) : Bool :=
  if c.toNat < 128 then c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) else inTable spaceSet c

private def normalize (s : String) : String :=
  String.ofList ((s.toList.filter fun c =>
    !(c == '_' || c == '-' || c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13))).map Char.toLower)

private def noIs (s : String) : String :=
  if s.startsWith "is" && s != "isc" then String.ofList (s.toList.drop 2) else s

private def byName (key : String) : Option String :=
  lookup ReUnicodeData.gc key <|> lookup ReUnicodeData.bin key <|> lookup ReUnicodeData.sc key

private def byValue (key value : String) : Option String :=
  match key with
  | "gc" | "generalcategory" => lookup ReUnicodeData.gc value
  | "sc" | "script" => lookup ReUnicodeData.sc value
  | "scx" | "scriptextensions" => lookup ReUnicodeData.scx value
  | _ => none

-- Return the polarity separately: the caller applies simple case folding
-- before negating the class (important for, e.g., (?i)\P{Lu}).
def property? (raw : String) : Option (Bool × (Char → Bool)) := do
  let (neg, raw) := match raw.toList with
    | '^' :: cs => (true, String.ofList cs)
    | _ => (false, raw)
  let s := normalize raw
  let sep := if (s.splitOn "!=").length > 1 then "!="
             else if (s.splitOn "=").length > 1 then "=" else ":"
  let (invert, bits) ← match s.splitOn sep with
    | [key] => (byName (noIs key)).map fun v => (neg, v)
    | [key, value] => (byValue (noIs key) value).map fun v => (neg != (sep == "!="), v)
    | _ => none
  return (invert, inTable (unpack bits))

private def starts := unpack ReUnicodeData.foldStart
private def stops := unpack ReUnicodeData.foldStop
private def images := unpack ReUnicodeData.foldImage false

private def foldNext (c : Char) : Char :=
  let n := c.toNat
  match upperBound starts n with
  | 0 => c
  | i + 1 =>
    if n < stops[i]! then Char.ofNat (images[i]! + (n - starts[i]!)) else c

-- A nontrivial orbit has two, three or four members; no multi-character
-- expansions or language-dependent casing participate in regexp folding.
def folded (unicode : Bool) (p : Char → Bool) (c : Char) : Bool :=
  p c || (if c.toNat < 128 then
    letter7 c && (p (if 'Z' < c then c.toUpper else c.toLower) ||
      (unicode && ((c.toLower == 's' && p 'ſ') || (c.toLower == 'k' && p 'K'))))
  else if !unicode then false else
    let d := foldNext c
    d != c && (p d ||
      let e := foldNext d
      e != c && (p e ||
        let f := foldNext e
        f != c && p f)))

end Amber.ReUnicode
