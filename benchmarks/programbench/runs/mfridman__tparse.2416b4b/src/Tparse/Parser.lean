import Tparse.Types
import Tparse.JsonLex
namespace Tparse.Parser

open Tparse.JsonLex
open Tparse.Types (Event)

private def twoDigits? : List Char → Option (Nat × List Char)
  | a :: b :: rest =>
    if a.isDigit && b.isDigit then
      some ((a.toNat - 48) * 10 + (b.toNat - 48), rest)
    else none
  | _ => none

private def daysInMonth (year : Nat) : Nat → Nat
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
  | _ => 0

private def zoneOK : List Char → Bool
  | ['Z'] => true
  | sign :: rest =>
    if sign != '+' && sign != '-' then false else
      match twoDigits? rest with
      | some (h, ':' :: ms) =>
        match twoDigits? ms with
        | some (m, []) => h ≤ 24 && m ≤ 60
        | _ => false
      | _ => false
  | [] => false

private def timeEndOK : List Char → Bool
  | '.' :: d :: rest | ',' :: d :: rest => d.isDigit && zoneOK (rest.dropWhile Char.isDigit)
  | rest => zoneOK rest

-- Go-style RFC3339: four-digit Gregorian date, literal T, hh:mm:ss,
-- optional decimal fraction, and an explicit Z or signed hh:mm zone.
-- Preserve the timestamp text, rather than rounding its fraction.
private def timestamp? (s : String) : Option Unit := do
  let (cc, rest) ← twoDigits? s.toList
  let (yy, rest) ← twoDigits? rest
  let '-' :: rest := rest | none
  let (mo, rest) ← twoDigits? rest
  let '-' :: rest := rest | none
  let (dd, rest) ← twoDigits? rest
  let 'T' :: rest := rest | none
  let (hh, rest) ← match rest with
    | d :: ':' :: tail => if d.isDigit then some (d.toNat - 48, ':' :: tail) else none
    | _ => twoDigits? rest
  let ':' :: rest := rest | none
  let (mm, rest) ← twoDigits? rest
  let ':' :: rest := rest | none
  let (ss, rest) ← twoDigits? rest
  if dd > 0 && dd ≤ daysInMonth (cc*100 + yy) mo &&
      hh < 24 && mm < 60 && ss < 60 && timeEndOK rest then return ()
  else none

private inductive Field where
  | action | pkg | test | elapsed | output | time | failedBuild | importPath | other

-- The only non-ASCII members of ASCII letter simple-fold classes are
-- Kelvin sign and long s. No locale-dependent case conversion.
private def foldLetter (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32)
  else if c.toNat == 0x212a then 'k'
  else if c.toNat == 0x17f then 's'
  else c

private def field (name : String) : Field :=
  match name.map foldLetter with
  | "action" => .action
  | "package" => .pkg
  | "test" => .test
  | "elapsed" => .elapsed
  | "output" => .output
  | "time" => .time
  | "failedbuild" => .failedBuild
  | "importpath" => .importPath
  | _ => .other

private inductive Container where
  | obj | arr

private inductive Expect where
  | root | done | firstKey | key | colon (f : Field)
  | firstElem | value (f : Field) | delimiter

private structure Cursor where
  event : Event := {}
  stack : List Container := []
  depth : Nat := 0
  want : Expect := .root

private def enter (s : Cursor) (c : Container) : Option Cursor :=
  if s.depth >= 10000 then none else
    let want := match c with | .obj => Expect.firstKey | .arr => Expect.firstElem
    some { s with stack := c :: s.stack, depth := s.depth + 1, want := want }

private def leave (s : Cursor) : Option Cursor :=
  match s.stack with
  | [] => none
  | _ :: rest => some { s with stack := rest, depth := s.depth - 1,
                               want := if rest.isEmpty then .done else .delimiter }

private def readKey (s : Cursor) : Token → Option Cursor
  | .str k => some { s with want := .colon (if s.depth == 1 then field k else .other) }
  | _ => none

private def scalar (s : Cursor) (e : Event) : Option Cursor :=
  some { s with event := e, want := .delimiter }

private def readValue (s : Cursor) : Field → Token → Option Cursor
  -- Unmarshaling null into these fields leaves the current value alone.
  | _, .null => scalar s s.event
  | .other, .obj => enter s .obj
  | .other, .arr => enter s .arr
  | .other, .str _ | .other, .boolean | .other, .num _ => scalar s s.event
  | .action, .str v => scalar s { s.event with action := v }
  | .pkg, .str v => scalar s { s.event with pkg := v }
  | .test, .str v => scalar s { s.event with test := v }
  | .elapsed, .num n => do
    let f ← n.toFloat?
    scalar s { s.event with elapsed := f }
  | .output, .str v => scalar s { s.event with output := v }
  | .time, .str v => do
    let _ ← timestamp? v
    scalar s { s.event with time := v }
  | .failedBuild, .str v => scalar s { s.event with failedBuild := v }
  | .importPath, .str v => scalar s { s.event with importPath := v }
  | _, _ => none

-- The stack names the delimiter of each open container. Only the first
-- position in a container admits an immediate close (not after a comma).
private def advance (s : Cursor) (t : Token) : Option Cursor :=
  match s.want, t with
  | .root, .obj => enter s .obj
  | .root, .null => some { s with want := .done }
  | .firstKey, .endObj => leave s
  | .firstKey, k | .key, k => readKey s k
  | .colon f, .colon => some { s with want := .value f }
  | .firstElem, .endArr => leave s
  | .firstElem, v => readValue s .other v
  | .value f, v => readValue s f v
  | .delimiter, sep =>
    match s.stack, sep with
    | .arr :: _, .comma => some { s with want := .value .other }
    | .obj :: _, .comma => some { s with want := .key }
    | .arr :: _, .endArr | .obj :: _, .endObj => leave s
    | _, _ => none
  | _, _ => none

def event? (line : String) : Option Tparse.Types.Event := do
  let s ← foldTokens? line ({} : Cursor) advance
  match s.want with
  | .done => some s.event
  | _ => none

end Tparse.Parser
