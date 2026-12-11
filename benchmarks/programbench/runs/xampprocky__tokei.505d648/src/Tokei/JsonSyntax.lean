import Std.Data.HashMap.Basic
namespace Tokei.JsonSyntax

/-- Numbers retain their lexeme: a JSON number is not necessarily a file count.
Object entries retain order and repetitions for schema-specific duplicate handling. -/
inductive Value where
  | nullV
  | boolean (v : Bool)
  | num (lexeme : String)
  | str (v : String)
  | arr (items : List Value)
  | obj (fields : List (String × Value))

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

/-- Match the compact serializer: short control escapes where available, lowercase
hex for other C0 controls and literal UTF-8 for all other scalar values. -/
def quote (s : String) : String :=
  let body := s.toList.foldl (fun (out : String) c =>
    match c with
    | '"'  => out ++ "\\\""
    | '\\' => out ++ "\\\\"
    | '\n' => out ++ "\\n"
    | '\r' => out ++ "\\r"
    | '\t' => out ++ "\\t"
    | c =>
      let n := c.toNat
      if n == 8 then out ++ "\\b"
      else if n == 12 then out ++ "\\f"
      else if n < 32 then ((out ++ "\\u00").push (hexDigit (n / 16))).push (hexDigit (n % 16))
      else out.push c) "\""
  body.push '"'

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private def quad (a b c d : Char) : Option Nat := do
  let a ← hexVal a
  let b ← hexVal b
  let c ← hexVal c
  let d ← hexVal d
  return ((a * 16 + b) * 16 + c) * 16 + d

private def escaped : Char → Option Char
  | '"'  => some '"'
  | '\\' => some '\\'
  | '/'  => some '/'
  | 'b'  => some (Char.ofNat 8)
  | 'f'  => some (Char.ofNat 12)
  | 'n'  => some '\n'
  | 'r'  => some '\r'
  | 't'  => some '\t'
  | _    => none

private def readQuoted (acc : List Char) : List Char → Option (String × List Char)
  | [] => none
  | '"' :: cs => some (String.ofList acc.reverse, cs)
  | '\\' :: 'u' :: a :: b :: c :: d :: cs => do
    let n ← quad a b c d
    if 0xd800 ≤ n && n ≤ 0xdbff then
      match cs with
      | '\\' :: 'u' :: e :: f :: g :: h :: rest =>
        let m ← quad e f g h
        if 0xdc00 ≤ m && m ≤ 0xdfff then
          let scalar := 0x10000 + (n - 0xd800) * 1024 + (m - 0xdc00)
          readQuoted (Char.ofNat scalar :: acc) rest
        else none
      | _ => none
    else if 0xdc00 ≤ n && n ≤ 0xdfff then none
    else readQuoted (Char.ofNat n :: acc) cs
  | '\\' :: e :: cs => do
    let c ← escaped e
    readQuoted (c :: acc) cs
  | c :: cs => if c == '\\' || c.toNat < 32 then none else readQuoted (c :: acc) cs

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def digits (acc : List Char) : List Char → List Char × List Char
  | [] => (acc, [])
  | c :: cs => if digit c then digits (c :: acc) cs else (acc, c :: cs)

private def digits1 (acc : List Char) : List Char → Option (List Char × List Char)
  | c :: cs => if digit c then some (digits (c :: acc) cs) else none
  | [] => none

private def readNumber (input : List Char) : Option (String × List Char) := do
  let (acc, cs) := match input with
    | '-' :: cs => (['-'], cs)
    | cs => ([], cs)
  let (acc, cs) ← match cs with
    | '0' :: xs => some ('0' :: acc, xs)
    | _ => digits1 acc cs
  let (acc, cs) ← match cs with
    | '.' :: xs => digits1 ('.' :: acc) xs
    | _ => some (acc, cs)
  let (acc, cs) ← match cs with
    | e :: xs =>
      if e == 'e' || e == 'E' then
        match xs with
        | '+' :: ys => digits1 ('+' :: e :: acc) ys
        | '-' :: ys => digits1 ('-' :: e :: acc) ys
        | _ => digits1 (e :: acc) xs
      else some (acc, cs)
    | [] => some (acc, cs)
  return (String.ofList acc.reverse, cs)

private inductive Token where
  | openObj | closeObj | openArr | closeArr | colon | comma
  | value (v : Value)

private def lexOne : List Char → Option (Token × List Char)
  | '{' :: cs => some (.openObj, cs)
  | '}' :: cs => some (.closeObj, cs)
  | '[' :: cs => some (.openArr, cs)
  | ']' :: cs => some (.closeArr, cs)
  | ':' :: cs => some (.colon, cs)
  | ',' :: cs => some (.comma, cs)
  | '"' :: cs => do
    let (v, rest) ← readQuoted [] cs
    return (.value (.str v), rest)
  | 't' :: 'r' :: 'u' :: 'e' :: cs => some (.value (.boolean true), cs)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => some (.value (.boolean false), cs)
  | 'n' :: 'u' :: 'l' :: 'l' :: cs => some (.value .nullV, cs)
  | cs => do
    let (v, rest) ← readNumber cs
    return (.value (.num v), rest)

private abbrev Fields := List (String × Value)

private inductive Frame where
  | root | finished (v : Value)
  | arrOpen | arrItem (rev : List Value) | arrMore (rev : List Value)
  | objOpen | objKey (rev : Fields) | objColon (rev : Fields) (key : String)
  | objValue (rev : Fields) (key : String) | objMore (rev : Fields)

private def acceptValue (v : Value) : List Frame → Option (List Frame)
  | [.root] => some [.finished v]
  | .arrOpen :: rest => some (.arrMore [v] :: rest)
  | .arrItem rev :: rest => some (.arrMore (v :: rev) :: rest)
  | .objValue rev key :: rest => some (.objMore ((key,v) :: rev) :: rest)
  | _ => none

private def startValue (frames : List Frame) : Token → Option (List Frame)
  | .openObj => some (.objOpen :: frames)
  | .openArr => some (.arrOpen :: frames)
  | .value v => acceptValue v frames
  | _ => none

private def step (frames : List Frame) (t : Token) : Option (List Frame) :=
  match frames, t with
  | .objOpen :: rest, .closeObj => acceptValue (.obj []) rest
  | .arrOpen :: rest, .closeArr => acceptValue (.arr []) rest
  | .objOpen :: rest, .value (.str key) => some (.objColon [] key :: rest)
  | .objKey rev :: rest, .value (.str key) => some (.objColon rev key :: rest)
  | .objColon rev key :: rest, .colon => some (.objValue rev key :: rest)
  | .objMore rev :: rest, .comma => some (.objKey rev :: rest)
  | .objMore rev :: rest, .closeObj => acceptValue (.obj rev.reverse) rest
  | .arrMore rev :: rest, .comma => some (.arrItem rev :: rest)
  | .arrMore rev :: rest, .closeArr => acceptValue (.arr rev.reverse) rest
  | .root :: _, _
  | .arrOpen :: _, _
  | .arrItem _ :: _, _
  | .objValue _ _ :: _, _ => startValue frames t
  | _, _ => none

private def ws (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

-- Each successful lexOne consumes at least one character. Frames, not calls on
-- the Lean stack, track nesting; the initial token budget cannot truncate input.
private def readTokens (input : List Char) (frames : List Frame) : Nat → Option Value
  | 0 => match input.dropWhile ws, frames with
    | [], [.finished v] => some v
    | _, _ => none
  | n+1 =>
    match input.dropWhile ws with
    | [] => match frames with | [.finished v] => some v | _ => none
    | c :: cs => do
      let (t, rest) ← lexOne (c :: cs)
      let frames ← step frames t
      readTokens rest frames n

def parse (s : String) : Option Value :=
  let cs := s.toList
  readTokens cs [.root] cs.length

end Tokei.JsonSyntax
