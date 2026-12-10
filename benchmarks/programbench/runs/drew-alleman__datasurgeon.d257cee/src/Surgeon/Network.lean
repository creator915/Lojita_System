import Surgeon.Types
import Surgeon.RegexChar
namespace Surgeon.Network
open Surgeon.Types

-- Token lengths and endpoints in this module are character (not byte) offsets.
private def ch (a : Chars) (i : Nat) : Char := a[i]?.getD (Char.ofNat 0)

private def literal (a : Chars) : Nat → List Char → Bool
  | _, [] => true
  | i, c :: rest => ch a i == c && literal a (i+1) rest

private abbrev decimal := Surgeon.RegexChar.decimal
private abbrev word := Surgeon.RegexChar.word true

private def boundary (a : Chars) (i : Nat) : Bool :=
  (i != 0 && word (ch a (i-1))) != word (ch a i)

private def hex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def bounded (a : Chars) (ok : Char → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => if ok (ch a i) then 1 + bounded a ok k (i+1) else 0

-- Longest prefix in a character class ending on an allowed final character.
private def markedEnd (a : Chars) (i : Nat) (part finalChar : Char → Bool) : Nat :=
  go (a.size-i) i i
where
  go : Nat → Nat → Nat → Nat
    | 0, _, best => best
    | fuel+1, j, best =>
      let c := ch a j
      if part c then go fuel (j+1) (if finalChar c then j+1 else best) else best

-- A boundary, a nonempty greedy run, then a suffix. Every possible start in
-- the same run has the same suffix candidate, so failure skips the run once.
private def scanRuns (part : Char → Bool) (suffixEnd : Chars → Nat → Option Nat)
    (s : String) : List String :=
  let a := s.toList.toArray
  let rec go : Nat → Nat → List String → List String
    | 0, _, acc => acc.reverse
    | fuel+1, i, acc =>
      if i ≥ a.size then acc.reverse
      else if part (ch a i) && boundary a i then
        let j := i + spanLen a i part
        match suffixEnd a j with
        | none => go fuel j acc
        | some stop => go fuel stop (slice a i (stop-i) :: acc)
      else go fuel (i+1) acc
  go a.size 0 []

private def mailLocal (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '%' || c == '+' || c == '-'

private def mailHost (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.'

-- The greedy domain can fall back to an earlier 2..4 letter TLD, e.g. in
-- "a@foo.co.abcdefg". Test the word boundary at each possible TLD end.
private def mailEnd (a : Chars) (atPos : Nat) : Option Nat :=
  if ch a atPos != '@' then none else go (a.size - (atPos+1)) (atPos+1) none
where
  go : Nat → Nat → Option Nat → Option Nat
    | 0, _, best => best
    | fuel+1, j, best =>
      let c := ch a j
      if !mailHost c then best
      else
        let best := if c == '.' && j > atPos+1 then
          let n := bounded a Char.isAlpha 4 (j+1)
          let stop := j+1+n
          if n ≥ 2 && !word (ch a stop) then some stop else best
        else best
        go fuel (j+1) best

private abbrev spaceChar := Surgeon.RegexChar.unicodeSpace

private def urlPart (c : Char) : Bool :=
  !spaceChar c && ![34,39,40,41,44,46,58,59,60,62,91,93,123,125].contains c.toNat

private def urlLen (a : Chars) (i : Nat) : Nat :=
  if ch a i != 'h' then 0 else
  let n := if literal a i "http://".toList then 7
           else if literal a i "https://".toList then 8 else 0
  if n == 0 then 0 else
  let j := i+n
  if j ≥ a.size || !urlPart (ch a j) then 0 else
    go (a.size-j) j - i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | fuel+1, j =>
      if urlPart (ch a j) then go fuel (j+1)
      else if ch a j == '.' && j+1 < a.size && urlPart (ch a (j+1)) then go fuel (j+1)
      else j

-- 25[0-5], 2[0-4]d, 1dd, [1-9]d, or a single decimal digit.
private def octet (a : Chars) (i : Nat) : Nat :=
  let c := ch a i
  if !decimal c then 0 else
  let b := ch a (i+1)
  if !decimal b then 1 else
  let d := ch a (i+2)
  if (c == '1' && decimal d) ||
     (c == '2' && (('0' ≤ b && b ≤ '4' && decimal d) ||
                   (b == '5' && '0' ≤ d && d ≤ '5'))) then 3
  else if '1' ≤ c && c ≤ '9' then 2 else 1

private def ipEnd (a : Chars) : Nat → Nat → Nat
  | 0, i =>
    let n := octet a i
    if n != 0 && !word (ch a (i+n)) then i+n else 0
  | k+1, i =>
    let n := octet a i
    if n != 0 && ch a (i+n) == '.' then ipEnd a k (i+n+1) else 0

-- Read up to k colon-hextet pairs. A lone trailing colon is never consumed.
private def pairsEnd (a : Chars) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i =>
    if ch a i != ':' then i else
    let n := bounded a hex 4 (i+1)
    if n == 0 then i else pairsEnd a k (i+1+n)

private def ipv6Len (a : Chars) (i : Nat) : Nat :=
  if ch a i == ':' then
    if ch a (i+1) != ':' then 0 else max 2 (pairsEnd a 7 (i+1) - i)
  else
    let n := bounded a hex 4 i
    let j := i+n
    if n == 0 || ch a j != ':' then 0 else
    -- Ordered alternatives: a plain group chain wins before compression.
    let k := pairsEnd a 7 j
    if j < k then k-i
    else if ch a (j+1) != ':' then 0
    else
      let r := bounded a hex 4 (j+2)
      if r == 0 then 0 else n+2+r

private def macPairs (a : Chars) : Nat → Nat → Bool
  | 0, i => hex (ch a i) && hex (ch a (i+1))
  | k+1, i => hex (ch a i) && hex (ch a (i+1)) &&
              ch a (i+2) == ':' && macPairs a k (i+3)

private def plusEnd (a : Chars) (i : Nat) (p : Char → Bool) : Option Nat :=
  let n := spanLen a i p
  if n == 0 then none else some (i+n)

private def numberField (a : Chars) (i : Nat) : Option Nat := do
  let j ← plusEnd a i decimal
  plusEnd a j spaceChar

private def srvTarget (a : Chars) (i : Nat) : Option Nat := do
  guard (i > 0 && ch a i == 'I' && spaceChar (ch a (i-1)) && literal a i "IN".toList)
  let typ ← plusEnd a (i+2) spaceChar
  guard (literal a typ "SRV".toList)
  let pri ← plusEnd a (typ+3) spaceChar
  let weight ← numberField a pri
  let port ← numberField a weight
  numberField a port

private def srv (s : String) : List String := Id.run do
  if !s.contains "SRV" then return []
  let a := s.toList.toArray
  let start := spanLen a 0 fun c => !word c
  let mut endPos := start
  let mut target := none
  for i in [start:a.size] do
    if word (ch a i) then endPos := i+1
    if i > start && target.isNone then target := srvTarget a i
  if let some j := target then
    if endPos > j then return [slice a start (endPos-start)]
  return []

def detectors : List Detector :=
  [⟨"e", "email", scanRuns mailLocal mailEnd⟩,
   ⟨"u", "url", scanMatches urlLen⟩,
   ⟨"i", "ip_address", scanMatches (fun a i => ipEnd a 3 i - i)⟩,
   ⟨"6", "ipv6_address", scanMatches ipv6Len⟩,
   ⟨"m", "mac_address", scanMatches (fun a i => if macPairs a 5 i then 17 else 0)⟩,
   ⟨"d", "srv_dns", srv⟩]

end Surgeon.Network
