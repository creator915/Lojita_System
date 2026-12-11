import Hush.Raw
import Hush.Types
import Hush.Runtime
import Hush.ExtraBytes
import Hush.ExtraDecimal
namespace Hush.ExtraJson
open Hush.Runtime

private def escape (s : String) : String :=
  let body := (Hush.Raw.lossy s).toList.foldl (init := "\"") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | '\x08' => acc ++ "\\b"
    | '\x0c' => acc ++ "\\f"
    | _ => if c.toNat < 32 then
        ((acc ++ "\\u00").push (ExtraBytes.hexDigit (c.toNat / 16))).push (ExtraBytes.hexDigit (c.toNat % 16))
      else acc.push c
  body.push '"'

private def container (d : Nat) (left right : String) (elems : List String) : String :=
  if elems.isEmpty then left ++ right else
  let indent := String.ofList (List.replicate (2*d) ' ')
  let sep := "\n" ++ indent ++ "  "
  left ++ sep ++ String.intercalate ("," ++ sep) elems ++ "\n" ++ indent ++ right

private def sorted (fs : List (String × Val)) :=
  fs.mergeSort fun a b => decide (a.1 ≤ b.1)

private def putField (acc : List (String × Val)) (field : String × Val) :=
  field :: acc.filter (fun kv => kv.1 != field.1)

private def encodeAt (st : St) : Nat → Nat → List Nat → Val → Except String String
  | 0, _, _, _ => .error "cyclic value"
  | n+1, d, seen, v => do
    match v with
    | .nil => return "null"
    | .bool x => return toString x
    | .int x => return toString x
    | .float x => return ExtraDecimal.toJsonNumber x
    | .byte x => return escape (String.singleton (Char.ofNat x.toNat))
    | .str x => return escape x
    | .arr i =>
      if seen.contains i then throw "cyclic value"
      let some o := st.heap[i]? | throw "invalid array"
      let parts ← o.items.mapM (encodeAt st n (d+1) (i::seen))
      return container d "[" "]" parts
    | .dict i =>
      if seen.contains i then throw "cyclic value"
      let some o := st.heap[i]? | throw "invalid dict"
      if o.keys.any (fun (_,v) => typeName v != "string") then throw "invalid dictionary key"
      let parts ← (sorted o.fields).mapM fun (k,x) => do
        return escape k ++ ": " ++ (← encodeAt st n (d+1) (i::seen) x)
      return container d "{" "}" parts
    | _ => throw ("cannot encode " ++ typeName v ++ " as JSON")

def encode (st : St) (v : Val) := encodeAt st (st.heap.size+2) 0 [] v

-- Build composite values in a private heap snapshot. Nothing is committed if
-- the last token, or even the EOF check, invalidates an otherwise good prefix.
private structure Scan where
  rest : List Char
  line : Nat := 1
  col : Nat := 0
  heap : Array Obj

private abbrev P := StateT Scan (Except String)

private def bad {α : Type} (msg : String) (next := false) : P α := do
  let s ← get
  let col := s.col + (if next && !s.rest.isEmpty then 1 else 0)
  throw (msg ++ " at line " ++ toString s.line ++ " column " ++ toString col)

private def peek : P (Option Char) := do return (← get).rest.head?

private def pop : P (Option Char) := do
  let s ← get
  match s.rest with
  | [] => return none
  | x::xs =>
    if x == '\n' then set {s with rest := xs, line := s.line+1, col := 0}
    else set {s with rest := xs, col := s.col + x.utf8Size}
    return some x

private def skipAux (line col : Nat) : List Char → Nat × Nat × List Char
  | '\n' :: xs => skipAux (line+1) 0 xs
  | ' ' :: xs | '\r' :: xs | '\t' :: xs => skipAux line (col+1) xs
  | xs => (line,col,xs)

private def space : P Unit := modify fun s =>
  let (l,c,xs) := skipAux s.line s.col s.rest
  {s with rest := xs, line := l, col := c}

private def hex4 : P Nat := do
  let mut n := 0
  for _ in [:4] do
    let some c ← pop | bad "EOF while parsing a string"
    let some x := ExtraBytes.hexVal c.toNat | bad "invalid escape"
    n := n*16+x
  return n

private def escaped : P Char := do
  let some c ← pop | bad "EOF while parsing a string"
  match c with
  | '\\' | '"' | '/' => return c
  | 'n' => return '\n'
  | 'r' => return '\r'
  | 't' => return '\t'
  | 'b' => return '\x08'
  | 'f' => return '\x0c'
  | 'u' =>
    let hi ← hex4
    if 0xdc00 ≤ hi && hi ≤ 0xdfff then return ← bad "lone leading surrogate in hex escape"
    if hi < 0xd800 || hi > 0xdbff then return Char.ofNat hi
    if (← pop) != some '\\' || (← pop) != some 'u' then return ← bad "unexpected end of hex escape"
    let lo ← hex4
    if lo < 0xdc00 || lo > 0xdfff then return ← bad "lone leading surrogate in hex escape"
    return Char.ofNat (0x10000 + (hi-0xd800)*1024 + (lo-0xdc00))
  | _ => bad "invalid escape"

private def stringBody : Nat → String → P String
  | 0, _ => bad "EOF while parsing a string"
  | n+1, acc => do
    let some c ← pop | bad "EOF while parsing a string"
    if c == '"' then return acc
    if c == '\\' then stringBody n (acc.push (← escaped))
    else if c.toNat < 32 then bad "control character (\\u0000-\\u001F) found while parsing a string"
    else stringBody n (acc.push c)

private def keyword (name : String) (v : Val) : P Val := do
  for ch in name.toList do
    let some c ← pop | bad "EOF while parsing a value"
    if c != ch then return ← bad "expected ident"
  return v

private def digits : P (List Char) := do
  let s ← get
  let xs := s.rest.takeWhile Char.isDigit
  set {s with rest := s.rest.dropWhile Char.isDigit, col := s.col + xs.length}
  return xs

private def decNat (cs : List Char) := cs.foldl (fun n c => n*10 + (c.toNat-48)) 0

private def number : P Val := do
  let neg := (← peek) == some '-'
  if neg then let _ ← pop
  let some first ← peek | bad "EOF while parsing a value"
  if !first.isDigit then return ← bad "invalid number" true
  let whole ← if first == '0' then do let _ ← pop; pure ['0'] else digits
  if first == '0' && ((← peek).any Char.isDigit) then return ← bad "invalid number" true
  let dot := (← peek) == some '.'
  let frac ← if dot then do
      let _ ← pop
      let ds ← digits
      if ds.isEmpty then bad "invalid number" true else pure ds
    else pure []
  let power := (← peek).any fun ch => ch == 'e' || ch == 'E'
  let e ← if power then do
      let _ ← pop
      let m ← peek
      let minus := m == some '-'
      if minus || m == some '+' then let _ ← pop
      let ds ← digits
      if ds.isEmpty then bad "invalid number" true else
        let v : Int := decNat ds
        pure (if minus then -v else v)
    else pure (0 : Int)
  let n := decNat (whole ++ frac)
  if !dot && !power && !(neg && n == 0) && n ≤ (if neg then 2^63 else 2^63-1) then
    return .int (if neg then -(n : Int) else n)
  let some f := ExtraDecimal.ofDecimal neg n (e-frac.length) | bad "number out of range"
  return .float f

private def pushObj (o : Obj) (ctor : Nat → Val) : P Val := do
  let s ← get
  set {s with heap := s.heap.push o}
  return ctor s.heap.size

private def arrayBody (value : P Val) : Nat → List Val → P Val
  | 0, _ => bad "EOF while parsing a list"
  | n+1, rev => do
    let rev := (← value) :: rev
    space
    match ← peek with
    | some ']' => let _ ← pop; pushObj {items := rev.reverse} .arr
    | some ',' =>
      let _ ← pop
      space
      if (← peek) == some ']' then bad "trailing comma" true else arrayBody value n rev
    | none => bad "EOF while parsing a list"
    | _ => bad "expected `,` or `]`" true

private def objectBody (value : P Val) (limit : Nat) : Nat → List (String × Val) → P Val
  | 0, _ => bad "EOF while parsing an object"
  | n+1, fields => do
    if (← peek) != some '"' then return ← bad "key must be a string" true
    let _ ← pop
    let k ← stringBody limit ""
    space
    if (← peek) != some ':' then return ← bad "expected `:`" true
    let _ ← pop
    let v ← value
    let fields := putField fields (k,v)
    space
    match ← peek with
    | some '}' => let _ ← pop; pushObj {fields := sorted fields} .dict
    | some ',' =>
      let _ ← pop
      space
      if (← peek) == some '}' then bad "trailing comma" true else objectBody value limit n fields
    | none => bad "EOF while parsing an object"
    | _ => bad "expected `,` or `}`" true

private def value : Nat → P Val
  | 0 => bad "EOF while parsing a value"
  | n+1 => do
    space
    let some c ← peek | bad "EOF while parsing a value"
    match c with
    | '[' =>
      let _ ← pop
      space
      if (← peek) == some ']' then let _ ← pop; pushObj {} .arr
      else arrayBody (value n) (n+1) []
    | '{' =>
      let _ ← pop
      space
      if (← peek) == some '}' then let _ ← pop; pushObj {} .dict
      else objectBody (value n) (n+1) (n+1) []
    | '"' => let _ ← pop; return .str (← stringBody (n+1) "")
    | 'n' => keyword "null" .nil
    | 't' => keyword "true" (.bool true)
    | 'f' => keyword "false" (.bool false)
    | _ => if c == '-' || c.isDigit then number else bad "expected value" true

def decode (st : St) (source : String) : Except String (Val × Array Obj) := do
  let cs := source.toList
  let parser : P Val := do
    let v ← value (cs.length+1)
    space
    if (← peek).isSome then bad "trailing characters" true else return v
  let (v,s) ← parser {rest := cs, heap := st.heap}
  return (v,s.heap)

end Hush.ExtraJson

