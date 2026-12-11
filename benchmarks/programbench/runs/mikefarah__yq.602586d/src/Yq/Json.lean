import Yq.Types
import Yq.Binary64
namespace Yq.Json
open Yq.Types

def hexDigit (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - 48)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

def hex4 (a b c d : Char) : Option Nat := do
  let x ← hexDigit a
  let y ← hexDigit b
  let z ← hexDigit c
  let w ← hexDigit d
  return ((x * 16 + y) * 16 + z) * 16 + w

def stringPart : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "json: value of string unexpected end of JSON input"
  | '"' :: rest, acc => .ok (String.ofList acc.reverse, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest, acc => do
    let x ← (hex4 a b c d).elim (.error "invalid unicode escape") Except.ok
    let y ← (hex4 e f g h).elim (.error "invalid unicode escape") Except.ok
    if x >= 55296 && x < 56320 && y >= 56320 && y < 57344 then
      stringPart rest (Char.ofNat (65536 + (x-55296)*1024 + (y-56320)) :: acc)
    else stringPart rest (Char.ofNat y :: Char.ofNat x :: acc)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, acc => do
    let x ← (hex4 a b c d).elim (.error "invalid unicode escape") Except.ok
    stringPart rest (Char.ofNat x :: acc)
  | '\\' :: c :: rest, acc =>
    let d := match c with
      | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | 'f' => Char.ofNat 12
      | 'b' => Char.ofNat 8 | _ => c
    stringPart rest (d :: acc)
  | c :: rest, acc => stringPart rest (c :: acc)

def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def zeros (n : Nat) := String.ofList (List.replicate n '0')
def hexChar (n : Nat) := ("0123456789abcdef".toList[n % 16]?).getD '0'

def escaped (c : Char) : String :=
  match c with
  | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
  | _ => if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f"
         else if c.toNat == 8232 then "\\u2028" else if c.toNat == 8233 then "\\u2029"
         else if c.toNat < 32 then "\\u00" ++ String.ofList [hexChar (c.toNat / 16), hexChar c.toNat]
         else String.singleton c

def quote (s : String) := "\"" ++ String.join (s.toList.map escaped) ++ "\""

def signed? (s : String) : Option Int :=
  if s.startsWith "+" then (s.drop 1).toString.toInt? else s.toInt?

def normalize? (s : String) : Option String := do
  let a := s.toLower.splitOn "e"
  if a.length > 2 then none else
  let exp ← signed? (a[1]?.getD "0")
  if exp.natAbs > 10000 then none else
  let raw := a.head!
  let neg := raw.startsWith "-"
  let m := if neg || raw.startsWith "+" then (raw.drop 1).toString else raw
  let dd := m.splitOn "."
  if dd.length > 2 then none else
  let left := dd.head!
  let all := (left ++ dd[1]?.getD "").toList
  if all.isEmpty || !all.all Char.isDigit then none else
  let ds := all.dropWhile (· == '0')
  if ds.isEmpty then return "0"
  let pos := (Int.ofNat left.length) + exp - Int.ofNat (all.length - ds.length)
  let digs := (ds.reverse.dropWhile (· == '0')).reverse
  let sign := if neg then "-" else ""
  if pos <= -6 || pos > 21 then
    let frac := if digs.tail.isEmpty then "" else "." ++ String.ofList digs.tail
    let e := pos - 1
    let es := toString e.natAbs
    return sign ++ String.singleton (digs.headD '0') ++ frac ++ "e" ++
      (if e < 0 then "-" else "+") ++ (if es.length == 1 then "0" else "") ++ es
  else if pos <= 0 then return sign ++ "0." ++ zeros pos.natAbs ++ String.ofList digs
  else if pos.toNat >= digs.length then
    return sign ++ String.ofList digs ++ zeros (pos.toNat - digs.length)
  else return sign ++ String.ofList (digs.take pos.toNat) ++ "." ++ String.ofList (digs.drop pos.toNat)

def ws (cs : List Char) := cs.dropWhile Char.isWhitespace

def isNumChr (c : Char) := c.isDigit || ".-+eE".toList.contains c

def pWord (word desc : String) (cs : List Char) (v : Val) : Except String (Val × List Char) :=
  if cs.take word.length == word.toList then .ok (v, cs.drop word.length) else
  match (cs.zip word.toList).find? fun (x,y) => x != y with
  | some (x,_) => .error ("json: invalid character " ++ String.singleton x ++ " as " ++ desc)
  | none => .error ("json: " ++ desc ++ " unexpected end of JSON input")

mutual
  def value : Nat → List Char → Except String (Val × List Char)
    | 0, _ => .error "json: nesting too deep"
    | n+1, input =>
      let cs := ws input
      match cs with
      | '"' :: r => do let (s,q) ← stringPart r []; return (str s,q)
      | '[' :: r => sequence n (ws r) [] false
      | '{' :: r => mapping n (ws r) []
      | 'f' :: _ => pWord "false" "bool(false)" cs (boolV false)
      | 't' :: _ => pWord "true" "bool(true)" cs (boolV true)
      | 'n' :: _ => pWord "null" "null" cs nullV
      | c :: _ =>
        if c.isDigit || c == '-' then
          let raw := String.ofList (cs.takeWhile isNumChr)
          match Binary64.read raw with
          | some f => .ok (Binary64.jsonNode f, cs.dropWhile isNumChr)
          | none => .error ("strconv.ParseFloat: parsing " ++ quote raw ++ ": invalid syntax")
        else if c == '/' then .error "invalid character '/' looking for beginning of value"
        else
          match cs.dropWhile (fun ch => !"fn{[\"-0123456789t".toList.contains ch) with
          | 'n' :: q => pWord "null" "null" ('n'::q) nullV
          | 'f' :: q => pWord "false" "bool(false)" ('f'::q) (boolV false)
          | _ => .error "json: value of object unexpected end of JSON input"
      | [] => .error "json: value of object unexpected end of JSON input"
  def sequence : Nat → List Char → List Val → Bool → Except String (Val × List Char)
    | 0, _, _, _ => .error "json: nesting too deep"
    | n+1, cs, acc, afterComma => do
      if cs.isEmpty then throw "json: array of object unexpected end of JSON input"
      if cs.head? == some ']' then
        if afterComma then throw "json: null unexpected end of JSON input"
        return (arr acc.reverse, cs.tail)
      let (v,r) ← value n cs
      match ws r with
      | ']' :: q => return (arr (v::acc).reverse,q)
      | ',' :: q => sequence n (ws q) (v::acc) true
      | c :: _ => throw ("json: invalid character " ++ String.singleton c ++ " as slice")
      | [] => throw "json: array of object unexpected end of JSON input"
  def mapping : Nat → List Char → List (Val × Val) → Except String (Val × List Char)
    | 0, _, _ => .error "json: nesting too deep"
    | n+1, cs, acc => do
      match cs with
      | '}' :: r => return (.obj acc.reverse {},r)
      | '"' :: r =>
        let (k, tail') ← stringPart r []
        let after := ws tail'
        let q := if after.head? == some ':' then ws after.tail else after
        if q.isEmpty then throw "json: object of object unexpected end of JSON input"
        let (v,q') ← value n q
        let items := (str k,v) :: acc
        match ws q' with
        | '}' :: rr => return (.obj items.reverse {},rr)
        | ',' :: rr => mapping n (ws rr) items
        | c :: _ => throw ("json: invalid character " ++ String.singleton c ++ " as token")
        | [] => throw "json: object of object unexpected end of JSON input"
      | c :: _ => if cs.contains '}' then throw ("json: invalid character " ++ String.singleton c ++ " as token")
                  else throw "json: object of object unexpected end of JSON input"
      | [] => throw "json: object of object unexpected end of JSON input"
end


def parseSeq (file data : String) : List Item × Option String :=
  let rec go : Nat → Nat → List Char → List Item → List Item × Option String
    | 0, _, _, acc => (acc.reverse, some "json: input limit exceeded")
    | f+1, i, input, acc =>
      let cs := ws input
      if cs.isEmpty then (acc.reverse,none) else
      match value (cs.length+4) cs with
      | .error msg => (acc.reverse, some ("bad file '" ++ file ++ "': " ++ msg))
      | .ok (v,r) => go f (i+1) r ({v,file,di:=i}::acc)
  go (data.length+1) 0 data.toList []

def parse (file data : String) : Except String (List Item) :=
  match parseSeq file data with
  | (ds,none) => .ok ds
  | (_,some why) => .error why

def radix? (s : String) (base : Nat) : Option Nat :=
  s.toList.foldlM (fun a c => do
    let v ← hexDigit c
    if v >= base then none else return (a * base + v)) 0

def intRep (s : String) : String := Id.run do
  let t := (s.replace "_" "").toLower
  let neg := t.startsWith "-"
  let u := if neg || t.startsWith "+" then (t.drop 1).toString else t
  let v := if u.startsWith "0x" then radix? (u.drop 2).toString 16
           else if u.startsWith "0o" then radix? (u.drop 2).toString 8 else u.toNat?
  return match v with
    | some n => (if neg && n != 0 then "-" else "") ++ toString n
    | none => s

def formatContainer (width depth : Nat) (l r : String) (parts : List String) : String :=
  if parts.isEmpty then l ++ r
  else if width == 0 then l ++ String.intercalate "," parts ++ r
  else
    let pad := spaces (width * (depth+1))
    l ++ "\n" ++ pad ++ String.intercalate (",\n" ++ pad) parts ++ "\n" ++ spaces (width * depth) ++ r


def scalarEncoded (v : Val) : Except String String := do
  let s := v.text
  let t := v.tag
  let custom := !t.startsWith "!!"
  let t := if custom then
    if s.toLower.startsWith "0x" || s.startsWith "0o" || s.startsWith "0b" then "!!int"
    else if [".inf","-.inf",".nan"].contains s.toLower then "!!float" else (plain s).tag
    else t
  match t with
  | "!!int" =>
    let raw := s.replace "_" ""
    let (digits,base) := if raw.toLower.startsWith "0x" then ((raw.drop 2).toString,16)
                         else if raw.startsWith "0o" then ((raw.drop 2).toString,8) else (raw,10)
    let sign := digits.startsWith "-"
    let ds := if sign || digits.startsWith "+" then (digits.drop 1).toString else digits
    let n := if base == 10 then ds.toNat? else if ds.isEmpty then none else radix? ds base
    let msg := "strconv.ParseInt: parsing " ++ quote digits ++ ": "
    let some n := n | throw (msg ++ "invalid syntax")
    if n >= 9223372036854775808 + (if sign then 1 else 0) then
      if n > 18446744073709551615 && v.ann.style != "tagged" then
        if let some f := Binary64.read raw then return Binary64.reprNum true f
      throw (msg ++ "value out of range")
    return (if sign && n != 0 then "-" else "") ++ toString n
  | "!!float" =>
    if let some f := Binary64.read s then return Binary64.reprNum true f
    if ["NaN","+Inf","-Inf"].contains s then throw ("json: unsupported value: " ++ s)
    throw ("strconv.ParseFloat: parsing " ++ quote s ++ ": invalid syntax")
  | "!!bool" => return if custom || ["true","y","yes","on"].contains s.toLower then "true" else "false"
  | "!!null" => return "null"
  | _ => return quote s

def encodeChecked (width : Nat) : Nat → Nat → Val → Except String String
  | 0, _, _ => .error "json value nested too deeply"
  | n+1, d, v =>
    let x := match v with
      | .scalar .. => scalarEncoded v
      | .seq xs _ => do return formatContainer width d "[" "]" (← xs.mapM (encodeChecked width n (d+1)))
      | .obj kvs _ => do
        let kv ← kvs.mapM fun (k,w) => do
          return quote (Val.text k) ++ (if width == 0 then ":" else ": ") ++ (← encodeChecked width n (d+1) w)
        return formatContainer width d "{" "}" kv
    x.mapError (fun msg => "json: error calling MarshalJSON for type *yqlib.CandidateNode: " ++ msg)

def renderChecked (cfg : Settings) (v : Val) : Except String String :=
  if v.kind == "scalar" && flag cfg "unwrapScalar" then pure v.text
  else encodeChecked (min 128 ((opt cfg "indent" "2").toInt?.getD 2).toNat) 1024 0 v

end Yq.Json
