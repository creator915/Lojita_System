import Yj.Types
namespace Yj.YamlResolve

open Yj.Types

-- Predicates here describe untagged plain scalars. In particular they are
-- not the grammar for JSON object keys passed through -k.
private def variants (s word : String) : Bool :=
  s == word || s == word.toUpper || s == word.capitalize

private def dropSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def digits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit

private def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' <= c.toLower && c.toLower <= 'f' then 10 + c.toLower.toNat - 97
  else 16

private def radixNumber (sign : Option Char) (base : Nat) (cs : List Char) : Bool :=
  if cs.isEmpty then false
  else
    let lim : Nat := if sign == some '-' then 9223372036854775808
      else if sign == some '+' then 9223372036854775807 else 18446744073709551615
    let val := cs.foldl (fun n c =>
      let d := digitValue c
      if n > lim || d >= base then lim+1 else n*base+d) 0
    val <= lim

private def fractionExp (cs : List Char) : Bool :=
  match cs with
  | '.' :: rest =>
    match rest.dropWhile Char.isDigit with
    | [] => true
    | 'e' :: exp | 'E' :: exp => digits (dropSign exp)
    | _ => false
  | 'e' :: exp | 'E' :: exp => digits (dropSign exp)
  | [] => true
  | _ => false

private def decimalSyntax (cs : List Char) : Bool :=
  match cs with
  | '.' :: rest => (rest.head?.any Char.isDigit) && fractionExp cs
  | d :: _ => d.isDigit && fractionExp (cs.dropWhile Char.isDigit)
  | [] => false

-- The plain resolver rejects a decimal when ParseFloat overflows (not when
-- it merely underflows to zero).
def finiteDecimal (s : String) : Bool :=
  let (_, ds, e) := decimalParts s
  if ds == "0" || e < 308 then true
  else if e > 308 then false
  else
    -- The point halfway between the largest binary64 and 2^1024 is the
    -- first positive value which rounds to infinity.
    let limit := toString ((2^54-1 : Nat) * 2^970)
    let m := ds ++ repeatChar (limit.length - ds.length) '0'
    decide (m < limit)

private def separatedDigits : List Char → Bool
  | [] => true
  | '_' :: c :: cs => c.isDigit && separatedDigits (c :: cs)
  | '_' :: [] => false
  | c :: '_' :: cs => c.isDigit && cs.head?.any Char.isDigit && separatedDigits cs
  | _ :: cs => separatedDigits cs

private def number (cs : List Char) : Bool :=
  let sign := cs.head?
  let plain := cs.filter (· != '_')
  match dropSign plain with
  | '0' :: p :: ds =>
    if p.toLower == 'x' then radixNumber sign 16 ds
    else if p.toLower == 'o' then radixNumber sign 8 ds
    else if p.toLower == 'b' then radixNumber sign 2 ds
    else decimalSyntax ('0' :: p :: ds) && finiteDecimal (String.ofList plain)
  | us =>
    (sign != some '.' || separatedDigits cs) &&
    decimalSyntax us && finiteDecimal (String.ofList plain)

private def base60 (s : String) : Bool := Id.run do
  let x := String.ofList (dropSign s.toList)
  let mant ← match x.splitOn "." with
    | [w] => pure w
    | [w, frac] => if frac.toList.all (fun c => c.isDigit || c == '_') then pure w else return false
    | _ => return false
  match mant.splitOn ":" with
  | a :: b :: more =>
    return a.toList.head?.any Char.isDigit && a.toList.all (fun c => c.isDigit || c == '_') &&
      (b :: more).all (fun t =>
        match t.toList with
        | [c] => c.isDigit
        | [c,d] => c >= '0' && c <= '5' && d.isDigit
        | _ => false)
  | _ => return false

private def dateField (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.length == 1 || ds.length == 2 then
    some ((String.ofList ds).toNat?.getD 100, cs.dropWhile Char.isDigit)
  else none

private def zone (cs : List Char) : Bool :=
  match cs with
  | ['Z'] => true
  | [sg,a,b,':',c,d] =>
    (sg == '+' || sg == '-') && [a,b,c,d].all Char.isDigit &&
    (digitValue a * 10 + digitValue b <= 24) && (digitValue c * 10 + digitValue d <= 60)
  | _ => false

private def clockPart (zoned : Bool) (cs : List Char) : Bool :=
  (do
    let (h, ':' :: r) ← dateField cs | none
    let (m, ':' :: r) ← dateField r | none
    let (s, r) ← dateField r
    guard (h < 24 && m < 60 && s < 60)
    let r ← match r with
      | '.' :: r | ',' :: r =>
        if r.head?.any Char.isDigit then some (r.dropWhile Char.isDigit) else none
      | _ => some r
    return if zoned then zone r else r.isEmpty : Option Bool).getD false

private def daysIn (y m : Nat) : Nat :=
  match m with
  | 2 => if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

private def timestamp : List Char → Bool
  | a :: b :: c :: d :: '-' :: rest =>
    (do
      let y ← (String.ofList [a,b,c,d]).toNat?
      let (m, '-' :: rest) ← dateField rest | none
      let (day, rest) ← dateField rest
      guard (1 <= m && m <= 12 && 1 <= day && day <= daysIn y m)
      return match rest with
      | [] => true
      | 'T' :: cs | 't' :: cs => clockPart true cs
      | ' ' :: cs => clockPart false cs
      | _ => false : Option Bool).getD false
  | _ => false

def stringNeedsTagProtection (s : String) : Bool :=
  if s.isEmpty || s == "~" ||
      ["true","false","y","n","yes","no","on","off","null"].any (variants s) ||
      [".inf",".Inf",".INF","+.inf","+.Inf","+.INF","-.inf","-.Inf","-.INF",
       ".nan",".NaN",".NAN"].contains s then true
  else
    let cs := s.toList
    match cs with
    | h :: _ =>
      if h.isDigit || h == '-' || h == '+' || h == '.' then
        number cs || (h.isDigit && timestamp cs) || (s.contains ':' && base60 s)
      else false
    | [] => true

end Yj.YamlResolve
