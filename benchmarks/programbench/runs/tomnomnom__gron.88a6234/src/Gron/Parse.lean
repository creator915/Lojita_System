import Gron.Types
import Std.Data.HashMap.Basic
namespace Gron.Parse
open Gron.Types

private def space (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def hexDigit? (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 65 + 10)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 97 + 10)
  else none

-- Syntax errors quote the first offending byte, not the whole Unicode scalar.
private def firstByte (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x80 then n else if n < 0x800 then 0xc0 + n / 64
  else if n < 0x10000 then 0xe0 + n / 4096 else 0xf0 + n / 262144

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 97 + (n - 10))

private def quotedByte (c : Char) : String :=
  let b := firstByte c
  let body := match b with
    | 7 => "\\a"
    | 8 => "\\b"
    | 9 => "\\t"
    | 10 => "\\n"
    | 11 => "\\v"
    | 12 => "\\f"
    | 13 => "\\r"
    | 39 => "\\'"
    | 92 => "\\\\"
    | n =>
      if n < 32 || n == 127 then ("\\x".push (hexChar (n / 16))).push (hexChar (n % 16))
      else "".push (Char.ofNat n)
  "'" ++ body ++ "'"

private def invalid {α : Type} (c : Char) (why : String) : Except String α :=
  .error ("invalid character " ++ quotedByte c ++ " " ++ why)

-- Retain one slot per decoded key. A later binding overwrites the first slot.
private structure Fields where
  entries : Array (String × J) := #[]
  indices : Std.HashMap String Nat := {}

private def Fields.put (fs : Fields) (name : String) (v : J) : Fields :=
  match fs.indices.get? name with
  | some i => { fs with entries := fs.entries.setIfInBounds i (name, v) }
  | none => ⟨fs.entries.push (name, v), fs.indices.insert name fs.entries.size⟩

-- Where to deliver a completed value. Only these frames grow with nesting.
private inductive Slot where
  | root
  | element (level : Nat) (rev : List J) (outer : Slot)
  | member (level : Nat) (fields : Fields) (key : String) (outer : Slot)

private def Slot.depth : Slot → Nat
  | .root => 0
  | .element n .. | .member n .. => n

private inductive Tail where
  | doc (value : J)
  | arr (rev : List J) (outer : Slot)
  | obj (fields : Fields) (outer : Slot)

private def deliver (slot : Slot) (v : J) : Tail :=
  match slot with
  | .root => .doc v
  | .element _ rev outer => .arr (v :: rev) outer
  | .member _ fields key outer => .obj (fields.put key v) outer

private inductive StrDest where
  | value (slot : Slot)
  | key (fields : Fields) (outer : Slot)

private structure StrBuf where
  text : String := ""
  high : Option Nat := none

private def StrBuf.flushed (b : StrBuf) : String :=
  if b.high.isSome then b.text.push '�' else b.text

private def StrBuf.addChar (b : StrBuf) (c : Char) : StrBuf :=
  ⟨b.flushed.push c, none⟩

-- A lead surrogate is pending until the next decoded unit is known.
private def StrBuf.addUnit (b : StrBuf) (u : Nat) : StrBuf :=
  if 0xdc00 ≤ u && u ≤ 0xdfff then
    match b.high with
    | some hi =>
      let scalar := 0x10000 + (hi - 0xd800) * 1024 + (u - 0xdc00)
      ⟨b.text.push (Char.ofNat scalar), none⟩
    | none => ⟨b.text.push '�', none⟩
  else if 0xd800 ≤ u && u ≤ 0xdbff then ⟨b.flushed, some u⟩
  else b.addChar (Char.ofNat u)

private inductive StrPhase where
  | plain
  | escape
  | hex (afterThis : Nat) (code : Nat)

private def simpleEscape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

private inductive NumPhase where
  | minus | zero | integer | point | fraction | expStart | expSign | expDigits

private inductive NumMove where
  | more (phase : NumPhase)
  | stop
  | bad (why : String)

private def expOrStop (c : Char) : NumMove :=
  if c == 'e' || c == 'E' then .more .expStart else .stop

private def afterInteger (c : Char) : NumMove :=
  if c == '.' then .more .point else expOrStop c

private def expDigit (c : Char) : NumMove :=
  if digit c then .more .expDigits else .bad "in exponent of numeric literal"

private def numMove (p : NumPhase) (c : Char) : NumMove :=
  match p with
  | .minus =>
    if c == '0' then .more .zero
    else if digit c then .more .integer else .bad "in numeric literal"
  | .zero => afterInteger c
  | .integer => if digit c then .more .integer else afterInteger c
  | .point => if digit c then .more .fraction else .bad "after decimal point in numeric literal"
  | .fraction => if digit c then .more .fraction else expOrStop c
  | .expStart => if c == '+' || c == '-' then .more .expSign else expDigit c
  | .expSign => expDigit c
  | .expDigits => if digit c then .more .expDigits else .stop

private inductive State where
  | value (slot : Slot)
  | arrayFirst (outer : Slot)
  | objectKey (allowClose : Bool) (fields : Fields) (outer : Slot)
  | colon (fields : Fields) (key : String) (outer : Slot)
  | after (tail : Tail)
  | word (name : String) (v : J) (want : Char) (rest : List Char) (slot : Slot)
  | number (phase : NumPhase) (raw : String) (slot : Slot)
  | stringLit (phase : StrPhase) (buf : StrBuf) (dest : StrDest)

private def beginValue (slot : Slot) (c : Char) : Except String State :=
  if space c then .ok (.value slot) else
  match c with
  | 'n' => .ok (.word "null" .null 'u' ['l','l'] slot)
  | 't' => .ok (.word "true" (.bool true) 'r' ['u','e'] slot)
  | 'f' => .ok (.word "false" (.bool false) 'a' ['l','s','e'] slot)
  | '"' => .ok (.stringLit .plain {} (.value slot))
  | '[' =>
    if slot.depth < 10000 then .ok (.arrayFirst slot) else invalid c "exceeded max depth"
  | '{' =>
    if slot.depth < 10000 then .ok (.objectKey true {} slot) else invalid c "exceeded max depth"
  | '-' => .ok (.number .minus "-" slot)
  | '0' => .ok (.number .zero "0" slot)
  | _ =>
    if digit c then .ok (.number .integer ("".push c) slot)
    else invalid c "looking for beginning of value"

private def afterStep (strict : Bool) (t : Tail) (c : Char) : Except String State :=
  if space c then .ok (.after t) else
  match t with
  | .doc _ => if strict then invalid c "after top-level value" else .ok (.after t)
  | .arr rev outer =>
    match c with
    | ',' => .ok (.value (.element (outer.depth + 1) rev outer))
    | ']' => .ok (.after (deliver outer (.arr rev.reverse)))
    | _ => invalid c "after array element"
  | .obj fs outer =>
    match c with
    | ',' => .ok (.objectKey false fs outer)
    | '}' => .ok (.after (deliver outer (.obj fs.entries.toList)))
    | _ => invalid c "after object key:value pair"

private def stringStep (phase : StrPhase) (b : StrBuf) (dest : StrDest) (c : Char) :
    Except String State :=
  match phase with
  | .plain =>
    match c with
    | '"' =>
      match dest with
      | .value slot => .ok (.after (deliver slot (.str b.flushed)))
      | .key fs outer => .ok (.colon fs b.flushed outer)
    | '\\' => .ok (.stringLit .escape b dest)
    | _ =>
      if c.toNat < 32 then invalid c "in string literal"
      else .ok (.stringLit .plain (b.addChar c) dest)
  | .escape =>
    if c == 'u' then .ok (.stringLit (.hex 3 0) b dest) else
    match simpleEscape c with
    | some s => .ok (.stringLit .plain (b.addChar s) dest)
    | none => invalid c "in string escape code"
  | .hex n acc =>
    match hexDigit? c with
    | none => invalid c "in \\u hexadecimal character escape"
    | some d =>
      let u := acc * 16 + d
      match n with
      | 0 => .ok (.stringLit .plain (b.addUnit u) dest)
      | m+1 => .ok (.stringLit (.hex m u) b dest)

private def step (strict : Bool) (s : State) (c : Char) : Except String State :=
  match s with
  | .value slot => beginValue slot c
  | .arrayFirst outer =>
    if space c then .ok s
    else if c == ']' then .ok (.after (deliver outer (.arr [])))
    else beginValue (.element (outer.depth + 1) [] outer) c
  | .objectKey allowClose fs outer =>
    if space c then .ok s
    else if c == '"' then .ok (.stringLit .plain {} (.key fs outer))
    else if allowClose && c == '}' then .ok (.after (deliver outer (.obj fs.entries.toList)))
    else invalid c "looking for beginning of object key string"
  | .colon fs key outer =>
    if space c then .ok s
    else if c == ':' then .ok (.value (.member (outer.depth + 1) fs key outer))
    else invalid c "after object key"
  | .after t => afterStep strict t c
  | .word name v want rest slot =>
    if c == want then
      match rest with
      | [] => .ok (.after (deliver slot v))
      | x :: xs => .ok (.word name v x xs slot)
    else invalid c (("in literal " ++ name ++ " (expecting '").push want ++ "')")
  | .number phase raw slot =>
    match numMove phase c with
    | .more p => .ok (.number p (raw.push c) slot)
    | .bad why => invalid c why
    -- This character terminates the number but still belongs to its container.
    | .stop => afterStep strict (deliver slot (.num raw)) c
  | .stringLit p b dest => stringStep p b dest c

-- A virtual space commits a final number. In strict mode it also diagnoses
-- an unfinished token; the streaming decoder reports an EOF instead.
private def atEnd (strict : Bool) (s : State) : Except String J :=
  let missing := if strict then "unexpected end of JSON input" else
    match s with
    | .value .root => "EOF"
    | _ => "unexpected EOF"
  match step strict s ' ' with
  | .ok (.after (.doc v)) => .ok v
  | .ok _ => .error missing
  | .error e => .error (if strict then e else missing)

private def decode (strict : Bool) (input : String) : Except String J := do
  let mut s := State.value .root
  for c in input do
    s ← step strict s c
    if !strict then
      if let .after (.doc v) := s then return v
  atEnd strict s

def parseFirst (input : String) : Except String J := decode false input

def parseStrict (input : String) : Except String J := decode true input

end Gron.Parse
