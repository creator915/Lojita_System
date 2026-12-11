import Htmlq.Types
namespace Htmlq.CssLex

open Htmlq.Types

inductive Token where
  | gap
  | sym (c : Char)
  | name (s : String)
  | hashId (s : String)
  | fnName (s : String)
  | quoted (s : String)
  | attrOp (mark : Char)
  | num (value : Int) (signed : Bool)
  | dim (value : Int) (unitName : String)
  deriving BEq, Repr, Inhabited

-- Normalize newlines before consuming escapes (CRLF is one whitespace).
private def preprocess : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: cs => '\n' :: preprocess cs
  | c :: cs =>
    (if c == '\r' || c.toNat == 12 then '\n'
     else if c.toNat == 0 then '�' else c) :: preprocess cs

private def initial (c : Char) := c.isAlpha || c == '_' || c.toNat ≥ 128
private def nameChar (c : Char) := initial c || c.isDigit || c == '-'

private def startsName : List Char → Bool
  | '\\' :: cs => cs.head? != some '\n'
  | '-' :: '\\' :: cs => cs.head? != some '\n'
  | '-' :: c :: _ => initial c || c == '-'
  | c :: _ => initial c
  | [] => false

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if c.toLower ≥ 'a' && c.toLower ≤ 'f' then some (10 + c.toLower.toNat - 'a'.toNat)
  else none

private def hexRun : Nat → Nat → List Char → Nat × List Char
  | k+1, n, c :: cs =>
    match hexDigit c with
    | some v => hexRun k (16*n + v) cs
    | none => (n, c :: cs)
  | _, n, cs => (n, cs)

private def escape : List Char → Char × List Char
  | [] => ('�', [])
  | c :: cs =>
    match hexDigit c with
    | none => (c, cs)
    | some v =>
      let (n, rest) := hexRun 5 v cs
      let ch := if n == 0 || n > 0x10ffff || (0xd800 ≤ n && n ≤ 0xdfff) then '�' else Char.ofNat n
      (ch, match rest with | w :: ws => if asciiWhite w then ws else rest | [] => [])

private def scanName : Nat → List Char → List Char → String × List Char
  | k+1, '\\' :: cs, acc =>
    if cs.head? == some '\n' then (String.ofList acc.reverse, '\\' :: cs) else
    let (c, rest) := escape cs
    scanName k rest (c :: acc)
  | k+1, c :: cs, acc =>
    if nameChar c then scanName k cs (c :: acc) else (String.ofList acc.reverse, c :: cs)
  | _, cs, acc => (String.ofList acc.reverse, cs)

private def scanString (q : Char) : Nat → List Char → List Char → Option (String × List Char)
  | _, [], acc => some (String.ofList acc.reverse, [])
  | k+1, c :: cs, acc =>
    if c == q then some (String.ofList acc.reverse, cs)
    else if c == '\n' then none
    else if c == '\\' then
      match cs with
      | [] => some (String.ofList acc.reverse, [])
      | '\n' :: rest => scanString q k rest acc
      | _ =>
        let (ch, rest) := escape cs
        scanString q k rest (ch :: acc)
    else scanString q k cs (c :: acc)
  | 0, _ :: _, _ => none

private def skipComment : List Char → List Char
  | '*' :: '/' :: rest => rest
  | _ :: cs => skipComment cs
  | [] => []

private def decimal (n : Nat) : List Char → Nat × List Char
  | c :: cs =>
    if c.isDigit then decimal (min 2147483648 (10*n + (c.toNat - '0'.toNat))) cs
    else (n, c :: cs)
  | [] => (n, [])

private def readNumber (k : Nat) (sgn : Option Char) (cs : List Char) : Token × List Char :=
  let (n, rest) := decimal 0 cs
  let i : Int := if sgn == some '-' then -(n : Int) else (min 2147483647 n : Nat)
  if startsName rest then
    let (unitName, tail) := scanName k rest []
    (.dim i unitName, tail)
  else (.num i sgn.isSome, rest)

private def ordinary (k : Nat) (c : Char) (cs : List Char) : Token × List Char :=
  if (c == '+' || c == '-') && (cs.head?.any Char.isDigit) then readNumber k (some c) cs
  else if c.isDigit then readNumber k none (c :: cs)
  else if startsName (c :: cs) then
    let (s, rest) := scanName k (c :: cs) []
    match rest with
    | '(' :: tail => (.fnName s, tail)
    | _ => (.name s, rest)
  else (.sym c, cs)

-- Each token consumes at least one code point, so the length bound is exact
-- even if every character is a separate delimiter.
private def lexLoop (bound : Nat) : Nat → List Char → List Token → Option (List Token)
  | _, [], acc => some acc.reverse
  | k+1, '/' :: '*' :: cs, acc => lexLoop bound k (skipComment cs) acc
  | k+1, c :: cs, acc => do
    let (tok, rest) ←
      if asciiWhite c then some (.gap, cs.dropWhile asciiWhite)
      else if c == '\'' || c == '"' then do
        let (s, tail) ← scanString c bound cs []
        some (.quoted s, tail)
      else if c == '#' && startsName cs then
        let (s, tail) := scanName bound cs []
        some (.hashId s, tail)
      else if ['~', '|', '^', '$', '*'].contains c && cs.head? == some '=' then
        some (.attrOp c, cs.drop 1)
      else some (ordinary bound c cs)
    lexLoop bound k rest (tok :: acc)
  | 0, _ :: _, _ => none

def tokenize (s : String) : Option (List Token) :=
  let cs := preprocess s.toList
  let k := cs.length + 1
  lexLoop k k cs []

end Htmlq.CssLex

