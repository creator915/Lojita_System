import Md.SelectorModel
import LojitaCtx.CharClass
namespace Md.SelectorLex
open Md.SelectorModel

abbrev Chars := List Char
abbrev Parsed (α : Type) := Except String (α × Chars)

def afterComment : Chars → Option Chars
  | '*' :: '/' :: rest => some rest
  | _ :: rest => afterComment rest
  | [] => none

def skipAux : Nat → Chars → Chars
  | 0, xs => xs
  | _+1, [] => []
  | k+1, '/' :: '*' :: rest =>
    match afterComment rest with
    | none => '/' :: '*' :: rest
    | some r => skipAux k r
  | k+1, x :: xs => if white x then skipAux k xs else x :: xs

def skip (xs : Chars) : Chars :=
  match xs with
  | [] => []
  | x :: _ =>
    if white x || (x == '/' && xs[1]? == some '*') then skipAux xs.length xs else xs

def startsIdent (c : Char) : Bool :=
  c == '_' || c == '\\' || c.isAlpha || c.toNat >= 128

def nameChar (c : Char) : Bool := startsIdent c || c.isDigit || c == '-'

def hex (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (10 + c.toLower.toNat - 'a'.toNat)
  else none

def hexDigits : Nat → Nat → Chars → Nat × Chars
  | 0, v, xs => (v,xs)
  | _+1, v, [] => (v,[])
  | k+1, v, x :: xs =>
    match hex x with
    | none => (v, x::xs)
    | some h => hexDigits k (16*v+h) xs

def lineEnd (c : Char) : Bool := c == '\r' || c == '\n' || c.toNat == 12

def eatWhite (xs : Chars) : Chars :=
  match xs with
  | '\r' :: '\n' :: rest => rest
  | x :: rest => if white x then rest else xs
  | [] => []

def escaped (inString : Bool) (xs : Chars) : Except String (Option Char × Chars) := do
  match xs with
  | [] => throw "invalid escape sequence"
  | x :: r =>
    match hex x with
    | some v =>
      let (w,tail) := hexDigits 5 v r
      let ch := if w >= 0x110000 || (w >= 0xd800 && w < 0xe000) then Char.ofNat 0xfffd else Char.ofNat w
      return (some ch, eatWhite tail)
    | none =>
      if lineEnd x then
        if inString then return (none, eatWhite xs)
        else throw "escaped line ending outside string"
      return (some x, r)

def nameAux : Nat → Chars → Chars → Except String (String × Chars)
  | 0, acc, xs => .ok (String.ofList acc.reverse,xs)
  | _+1, acc, [] => .ok (String.ofList acc.reverse,[])
  | k+1, acc, '\\' :: xs => do
    let (v,r) ← escaped false xs
    nameAux k (match v with | some c => c::acc | none => acc) r
  | k+1, acc, x :: xs => if nameChar x then nameAux k (x::acc) xs else .ok (String.ofList acc.reverse,x::xs)

def headDesc (xs : Chars) : String :=
  match xs with | [] => "EOF" | x::_ => String.singleton x

def ident (xs : Chars) : Except String (String × Chars) := do
  let (minus,tail) := xs.span (· == '-')
  let some c := tail.head? | throw "expected identifier, found EOF instead"
  if !startsIdent c then throw ("expected identifier, found " ++ String.singleton c ++ " instead")
  nameAux (tail.length+1) minus tail

def hashName (xs : Chars) : Except String (String × Chars) := do
  if !(xs.head?.any nameChar) then throw "expected name, found EOF instead"
  nameAux (xs.length+1) [] xs

def stringAux (q : Char) : Nat → Chars → Chars → Except String (String × Chars)
  | 0, _, _ | _+1, _, [] => .error "EOF in string"
  | k+1, acc, '\\' :: xs => do
    let (v,tail) ← escaped true xs
    stringAux q k (match v with | some c => c::acc | none => acc) tail
  | k+1, acc, x :: xs =>
    if x == q then .ok (String.ofList acc.reverse, xs)
    else if lineEnd x then .error "unexpected end of line in string"
    else stringAux q k (x::acc) xs

def identOrString (xs : Chars) : Except String (String × Chars) :=
  match xs with
  | '"' :: r => stringAux '"' (r.length+1) [] r
  | '\'' :: r => stringAux '\'' (r.length+1) [] r
  | _ => ident xs

def hexChar (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)

def quoteChar (c : Char) : String :=
  match c with
  | '\\' => "\\\\"
  | '"' => "\\\""
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    match c.toNat with
    | 7 => "\\a" | 8 => "\\b" | 11 => "\\v" | 12 => "\\f"
    | n =>
      if n < 32 || n == 127 then "\\x" ++ String.ofList [hexChar (n/16),hexChar (n%16)]
      else if n >= 128 && (!LojitaCtx.CharClass.printable c || wsUnicode c) then
        let width := if n < 65536 then 4 else 8
        (if width == 4 then "\\u" else "\\U") ++
          String.ofList ((List.range width).reverse.map (fun i => hexChar ((n / (16^i))%16)))
      else String.singleton c

def goQuote (s : String) : String := "\"" ++ String.join (s.toList.map quoteChar) ++ "\""

def opParen (xs : Chars) : Except String Chars :=
  match xs with
  | '(' :: r => .ok (skip r)
  | _ => .error "expected '(' but didn't find it"

def endParen (xs : Chars) : Except String Chars :=
  match skip xs with
  | ')' :: r => .ok r
  | _ => .error "expected ')' but didn't find it"

def regexSlice (xs : Chars) : Except String (String × Chars) :=
  if xs.length < 2 then .error "expected regular expression, found EOF instead"
  else go 0 [] xs
where go (level : Nat) (rev : Chars) : Chars → Except String (String × Chars)
  | [] => .error "EOF in regular expression"
  | c :: tail =>
    if c == ')' || c == ']' then
      if level == 0 then .ok (String.ofList rev.reverse,c::tail)
      else go (level-1) (c::rev) tail
    else go (if c == '(' || c == '[' then level+1 else level) (c::rev) tail

def nthEOF := "unexpected EOF while attempting to parse expression of form an+b"
def nthBad := "unexpected character while attempting to parse expression of form an+b"

def signed (neg : Bool) (n : Nat) : Int := if neg then -(Int.ofNat n) else Int.ofNat n

def readNum (digits : Chars) : Except String Nat := do
  let v := digits.foldl (fun n c => n*10 + (c.toNat - '0'.toNat)) 0
  if v > 9223372036854775807 then throw ("strconv.Atoi: parsing " ++ goQuote (String.ofList digits) ++ ": value out of range")
  return v

def nthFormula (xs : Chars) : Except String ((Int × Int) × Chars) := do
  let some c := xs.head? | throw nthEOF
  if c.toLower == 'e' || c.toLower == 'o' then
    let (w, r) ← ident xs
    let name := w.toLower
    if name == "odd" then return ((2,1), r)
    else if name == "even" then return ((2,0), r)
    else throw ("expected 'odd' or 'even', but found '" ++ name ++ "' instead")
  let (neg, tail) := match xs with | '-' :: r => (true,r) | '+' :: r => (false,r) | _ => (false,xs)
  let some c := tail.head? | throw nthEOF
  if !(c.toLower == 'n' || c.isDigit) then throw nthBad
  let (digits,r) := tail.span Char.isDigit
  let v ← if digits.isEmpty then pure 1 else readNum digits
  let k := signed neg v
  let some h := r.head? | throw nthEOF
  if h.toLower != 'n' then return ((0,k),r)
  let r := skip (r.drop 1)
  let some h := r.head? | throw nthEOF
  if h != '+' && h != '-' then return ((k,0),r)
  let (digits,r) := (skip (r.drop 1)).span Char.isDigit
  if digits.isEmpty then throw "expected integer, but didn't find it"
  let v ← readNum digits
  return ((k,signed (h == '-') v),r)

end Md.SelectorLex
