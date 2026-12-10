import Spin.Types
namespace Spin.Lex

open Spin.Types

private def lexWord (c : Char) : Bool := c.isAlphanum || c == '_'

private def leftBoundary (s : Chars) (i : Nat) : Bool :=
  i == 0 || !lexWord (atC s (i - 1))

private def rightBoundary (s : Chars) (j : Nat) : Bool :=
  !lexWord (atC s j)

private def numberAt (o : Options) : Matcher := fun s i => do
  guard ((atC s i).isDigit && leftBoundary s i)
  let j := span Char.isDigit s i
  let endFrac :=
    if atC s j == '.' && (atC s (j+1)).isDigit then span Char.isDigit s (j+1) else j
  -- A decimal fraction followed by a word suffix is not a match, but
  -- the integer before the decimal point still has both word boundaries.
  let k := if rightBoundary s endFrac then endFrac else j
  guard (rightBoundary s k)
  return (k, [o.paint "numbers.number" "36" (sub s i k)])

def numbers (o : Options) (r : Run) : Run := pass (numberAt o) r

private def hexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def hexPiece (o : Options) (numKey letterKey : String) (c : Char) : Piece :=
  if c.isDigit then o.paint numKey "3;34" (String.singleton c)
  else o.paint letterKey "3;35" (String.singleton c)

private def pointerAt (o : Options) : Matcher := fun s i => do
  guard (atC s i == '0')
  let x := atC s (i+1)
  guard ((x == 'x' || x == 'X') && leftBoundary s i)
  let start := i + 2
  let j := span hexDigit s start
  let n := j - start
  guard ((n == 8 || n == 16) && rightBoundary s j)
  let paintHex := hexPiece o "pointers.number" "pointers.letter"
  let block (offset : Nat) := (List.range 8).map fun k => paintHex (atC s (start+offset+k))
  let high := if n == 16 then [o.paint "pointers.separator" "2" ((o.styles.lookup "pointers.separator_token").getD "•")] ++ block 8 else []
  return (j, [paintHex '0', o.paint "pointers.x" "31" (String.singleton x)] ++ block 0 ++ high)

def pointers (o : Options) (r : Run) : Run := pass (pointerAt o) r

private def dashAt (k : Nat) : Bool := k == 8 || k == 13 || k == 18 || k == 23

private def uuidAt (o : Options) : Matcher := fun s i => do
  let j := i + 36
  guard (j ≤ s.size && atC s (i+8) == '-' && hexDigit (atC s i) &&
         leftBoundary s i && rightBoundary s j)
  let offsets := List.range 36
  guard (offsets.all fun k =>
    let c := atC s (i+k)
    if dashAt k then c == '-' else hexDigit c)
  return (j, offsets.map fun k =>
    let c := atC s (i+k)
    if dashAt k then o.paint "uuids.dash" "31" "-"
    else hexPiece o "uuids.number" "uuids.letter" c)

def uuids (o : Options) (r : Run) : Run := pass (uuidAt o) r

-- Fixed-width numeric fields: no dependence on locale or a date library.
private def twoDigits (s : Chars) (i : Nat) : Option Nat := do
  let a := atC s i
  let b := atC s (i+1)
  guard (a.isDigit && b.isDigit)
  return (a.toNat - '0'.toNat) * 10 + (b.toNat - '0'.toNat)

private def yearAt (s : Chars) (i : Nat) : Bool :=
  let c := atC s i
  ((c == '1' && atC s (i+1) == '9') || (c == '2' && atC s (i+1) == '0')) &&
    (atC s (i+2)).isDigit && (atC s (i+3)).isDigit

private def dateSep (c : Char) : Bool := c == '-' || c == '/'

private def field (o : Options) (key shared code value : String) : Piece :=
  o.paint key ((o.styles.lookup shared).getD code) value

private def calendarAt (o : Options) : Matcher := fun s i => do
  guard (i+10 ≤ s.size && (atC s i).isDigit)
  -- Either YYYY-A-B or A-B-YYYY. Retain the relative order of A and B;
  -- even in the latter case the output places the year first.
  let yFirst := dateSep (atC s (i+4))
  let y := if yFirst then i else i+6
  let a := if yFirst then i+5 else i
  let b := if yFirst then i+8 else i+3
  let ys := if yFirst then i+4 else i+5
  let ab := if yFirst then i+7 else i+2
  guard (dateSep (atC s ys) && dateSep (atC s ab) && yearAt s y)
  let v ← twoDigits s a
  let w ← twoDigits s b
  guard (0 < v && v ≤ 31 && 0 < w && w ≤ 31)
  let paint := fun key start n => field o key "dates.date" "35" (sub s start (start+n))
  let sep := fun j => field o "dates.date-separator" "dates.separator" "2" (sub s j (j+1))
  let (aKey, bKey) := if v > 12 then ("dates.day", "dates.month") else ("dates.month", "dates.day")
  return (i+10, [paint "dates.year" y 4, sep (if yFirst then ys else ab), paint aKey a 2, sep (if yFirst then ab else ys), paint bKey b 2])

private def fractionSep (c : Char) : Bool := c == '.' || c == ',' || c == ':'

private def clockAt (o : Options) : Matcher := fun s i => do
  let c := atC s i
  let attached := c == 'T' || c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
  let h := if attached then i+1 else i
  let first := atC s h
  guard first.isDigit
  let hEnd := if atC s (h+1) == ':' then h+1 else h+2
  guard (atC s hEnd == ':' && atC s (hEnd+3) == ':')
  let hour ← if hEnd == h+1 then some (first.toNat - '0'.toNat) else twoDigits s h
  let min ← twoDigits s (hEnd+1)
  let sec ← twoDigits s (hEnd+4)
  guard (hour ≤ 23 && min ≤ 59 && sec ≤ 59)
  let baseEnd := hEnd+6
  let frac := fractionSep (atC s baseEnd)
  let fracStart := if frac then baseEnd+1 else baseEnd
  let fracEnd := span Char.isDigit s fracStart
  let utc := atC s fracEnd == 'Z'
  let paint := fun key a b => field o key "dates.time" "34" (sub s a b)
  let sep := fun j => field o "dates.time-separator" "dates.separator" "2" (sub s j (j+1))
  let pre := if attached then [o.paint "dates.zone" "31" (String.singleton c)] else []
  let core := [paint "dates.hour" h hEnd, sep hEnd, paint "dates.minute" (hEnd+1) (hEnd+3),
               sep (hEnd+3), paint "dates.second" (hEnd+4) baseEnd]
  -- The observed grammar accepts the fractional separator even with no digits.
  let digits := if fracStart < fracEnd then [paint "dates.subsecond" fracStart fracEnd] else []
  let tail := if frac then sep baseEnd :: digits else digits
  let zone := if utc then [o.paint "dates.zone" "31" "Z"] else []
  return (if utc then fracEnd+1 else fracEnd, pre ++ core ++ tail ++ zone)

def dates (o : Options) (r : Run) : Run :=
  pass (calendarAt o) (pass (clockAt o) r)

end Spin.Lex


