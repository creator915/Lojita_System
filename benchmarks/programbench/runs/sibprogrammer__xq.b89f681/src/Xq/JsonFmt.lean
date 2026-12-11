import Xq.Types
import Xq.Scan
import Xq.Json
namespace Xq.JsonFmt
open Xq.Types Xq.Scan

def hex (n len : Nat) : String :=
  let digs := "0123456789abcdef".toList.toArray
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, cs => cs
    | f+1, v, cs => go f (v/16) (atC digs (v%16)::cs)
  String.ofList (go len n [])

def escChar (c : Char) : String :=
  let n := c.toNat
  if c == '"' then "\\\"" else if c == '\\' then "\\\\"
  else if n == 7 then "\\a" else if n == 8 then "\\b" else if n == 9 then "\\t"
  else if n == 10 then "\\n" else if n == 11 then "\\v" else if n == 12 then "\\f"
  else if n == 13 then "\\r" else if n < 32 || n == 127 then "\\x" ++ hex n 2
  else if n < 32 || (n >= 128 && n <= 160) || n == 173 || n == 0xfeff ||
    (n >= 0x2000 && n <= 0x200f) || (n >= 0x2028 && n <= 0x202f) || (n >= 0x2060 && n <= 0x206f) ||
    n == 0x3000 || (n >= 0xfff9 && n <= 0xffff) then "\\u" ++ hex n 4
  else String.singleton c

def quote (s : String) : String := Xq.Json.quote s

def badChar (a : Chars) (i : Nat) (whereAt : String := "") : String :=
  if i >= a.size then "unexpected EOF" else
  let c := atC a i
  let v := if c == '\'' then "\\'" else if c == '"' then "\"" else escChar c
  "invalid character '" ++ v ++ "'" ++ whereAt

def readHex4 (a : Chars) (i : Nat) : Except String Nat := do
  let mut n := 0
  for j in [i:i+4] do
    let some d := hexVal (atC a j) | throw (badChar a j " in \\u hexadecimal character escape")
    n := n*16+d
  return n

def readJString (a : Chars) (p : Nat) : Except String (String × Nat) :=
  let rec loop : Nat → Nat → String → Except String (String × Nat)
    | 0, _, _ => .error "unexpected EOF"
    | f+1, i, acc => do
      if i >= a.size then throw "unexpected EOF"
      let c := atC a i
      if c == '"' then return (acc,i+1)
      if c != '\\' then
        if c.toNat < 32 then throw (badChar a i " in string literal")
        loop f (i+1) (acc.push c)
      else
        let q := atC a (i+1)
        if q == 'u' then
          let n ← readHex4 a (i+2)
          if n >= 0xd800 && n <= 0xdbff && has a (i+6) "\\u" then
            match readHex4 a (i+8) with
            | .ok n₂ =>
              if n₂ >= 0xdc00 && n₂ <= 0xdfff then
                loop f (i+12) (acc.push (Char.ofNat (65536 + (n-0xd800)*1024 + n₂-0xdc00)))
              else loop f (i+6) (acc.push '�')
            | .error m => throw m
          else loop f (i+6) (acc.push (if n >= 0xd800 && n <= 0xdfff then '�' else Char.ofNat n))
        else
          let c? := match q with
            | '"' | '\\' | '/' => some q | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
            | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t' | _ => none
          let some v := c? | throw (badChar a (i+1) " in string escape code")
          loop f (i+2) (acc.push v)
  loop (a.size-p) (p+1) ""

def literal (a : Chars) (p : Nat) (v : String) : Except String Nat := do
  let mut i := p
  for c in v.toList do
    if atC a i != c then throw (badChar a i (" in literal " ++ v ++ " (expecting '" ++ String.singleton c ++ "')"))
    i := i+1
  return i

def numberEnd (a : Chars) (p : Nat) : Except String Nat := do
  let k := if atC a p == '-' then p+1 else p
  if !(atC a k).isDigit then throw (badChar a k " in numeric literal")
  let mut i := if atC a k == '0' then k+1 else span a k Char.isDigit
  if atC a i == '.' then
    i := i+1
    if !(atC a i).isDigit then throw (badChar a i " after decimal point in numeric literal")
    i := span a i Char.isDigit
  if atC a i == 'e' || atC a i == 'E' then
    i := i+1
    if atC a i == '-' || atC a i == '+' then i := i+1
    if !(atC a i).isDigit then throw (badChar a i " in exponent of numeric literal")
    i := span a i Char.isDigit
  return i

def scalar (a : Chars) (p : Nat) : Except String (String × Nat) := do
  let c := atC a p
  if c == '"' then
    let (s,k) ← readJString a p
    return (quote s,k)
  let v := if c == 't' then "true" else if c == 'f' then "false" else if c == 'n' then "null" else ""
  if !v.isEmpty then return (v, ← literal a p v)
  if c == '-' || c.isDigit then
    let k ← numberEnd a p
    return (slice a p k,k)
  throw (badChar a p " looking for beginning of value")

inductive Stage where
  | key0 | key | colon | val | objDone | arr0 | arrVal | arrDone
  deriving BEq

def format (o : Opts) (s : String) : Result :=
  let a := s.toList.toArray
  let ind := if o.tab then "\t" else String.ofList (List.replicate o.indent.toNat ' ')
  let newline := if ind == "" then "" else "\n"
  let pad := fun (n : Nat) => String.join (List.replicate n ind)
  let style := fun (c v : String) => if o.color then "\x1b[" ++ c ++ "m" ++ v ++ "\x1b[0m" else v
  let err := fun (acc msg : String) => {out := acc ++ "Error: " ++ msg ++ "\n",written := acc.length,code := 1 : Result}
  let rec loop : Nat → Nat → List Stage → Nat → Bool → Bool → String → Result
    | 0, _, _, _, _, _, acc => ok (acc ++ "\n")
    | f+1, p, stages, d, topIndent, topComma, acc =>
      let i := space a p
      if i >= a.size then ok (acc ++ "\n") else
      let c := atC a i
      let h := stages.head?
      let tail := stages.drop 1
      if (c == '}' && (h == some .key0 || h == some .objDone)) ||
         (c == ']' && (h == some .arr0 || h == some .arrDone)) then
        loop f (i+1) tail (d-1) true (if d == 1 then (h == some .objDone || h == some .arrDone) else topComma)
          (acc ++ newline ++ pad (d-1) ++ style "33" (String.singleton c))
      else if h == some .objDone || h == some .arrDone then
        if c != ',' then err acc (badChar a i (if h == some .objDone then " after object key:value pair" else " after array element")) else
        loop f (i+1) ((if h == some .objDone then .key else .arrVal)::tail) d topIndent topComma acc
      else if h == some .colon then
        if c != ':' then err acc (badChar a i " after object key") else
        loop f (i+1) (.val::tail) d topIndent topComma acc
      else if h == some .key0 || h == some .key then
        if c != '"' then err acc (badChar a i (if h == some .key then " looking for beginning of object key string" else "")) else
        match readJString a i with
        | .error msg => err acc msg
        | .ok (k,j) =>
          loop f j (.colon::tail) d topIndent topComma
            (acc ++ (if h == some .key then "," ++ newline else "") ++ pad d ++ style "94" (quote k))
      else
        let pre := if h == some .val then ": " else if h == some .arr0 then pad d else if h == some .arrVal then "," ++ newline ++ pad d
                   else if topComma then "," ++ newline ++ pad 1 else if topIndent then pad 1 else ""
        let after := match h with
          | some .val => .objDone::tail | some _ => .arrDone::tail | none => []
        if c == '{' || c == '[' then
          loop f (i+1) ((if c == '{' then .key0 else .arr0)::after) (d+1) topIndent topComma
            (acc ++ pre ++ style "33" (String.singleton c) ++ newline)
        else
          match scalar a i with
          | .error msg => err acc msg
          | .ok (v,j) => loop f j after d topIndent topComma (acc ++ pre ++ style "32" v)
  loop (a.size+1) 0 [] 0 false false ""

end Xq.JsonFmt
