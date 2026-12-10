import Yj.Types
namespace Yj.TomlText

open Yj.Types

def bareChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c.isDigit || c == '_' || c == '-'

def escapeChar (c : Char) : String :=
  if c.toNat == 127 then "\\u007f"
  else if c.toNat == 0x2028 || c.toNat == 0x2029 then String.singleton c
  else jsonEscChar false c

def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

def keyName (s : String) : String :=
  if !s.isEmpty && s.toList.all bareChar then s else quote s

def pathName (ks : List String) : String := String.intercalate "." (ks.map keyName)

def hspace (c : Char) : Bool := c == ' ' || c == '\t'

def control (c : Char) : Bool := (c.toNat < 32 && c != '\t' && c != '\n') || c.toNat == 127

def controlError (c : Char) : String :=
  "TOML files cannot contain control characters: '0x" ++
    String.ofList [hexDigit (c.toNat / 16), hexDigit c.toNat] ++ "'"

def digitVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else 16

def showRune (c : Char) : String :=
  if c == '\n' then "'\\n'" else if c == '\r' then "'\\r'" else if c == '\t' then "'\\t'"
  else if c == '\\' then "'\\\\'" else if c == '\'' then "'\\''"
  else if c.toNat < 32 || c.toNat == 127 then
    "'\\x" ++ String.ofList [hexDigit (c.toNat/16), hexDigit c.toNat] ++ "'"
  else "'" ++ String.singleton c ++ "'"

structure Cursor where
  cs : List Char
  line : Nat := 1
  ctx : List String := []
  budget : Nat

abbrev P (α : Type) := StateT Cursor (Except String) α

def diagnostic (line : Nat) (ctx : List String) (msg : String) : String :=
  let seen := if ctx.isEmpty then "" else " (last key " ++ jsonQuote (pathName ctx) ++ ")"
  "Error parsing TOML: toml: line " ++ toString line ++ seen ++ ": " ++ msg

def failAt {α : Type} (line : Nat) (msg : String) : P α := fun s =>
  .error (diagnostic line s.ctx msg)

def failHere {α : Type} (msg : String) : P α := fun s =>
  .error (diagnostic s.line s.ctx msg)

def failEnd {α : Type} (msg : String) : P α := fun s =>
  .error (diagnostic (s.line - 1) s.ctx msg)

-- Validate controls at the point of lexical observation so the position and
-- key context belong to this token, not to a document-wide pre-scan.
def peek : P (Option Char) := fun s =>
  match s.cs with
  | c :: _ => if control c then .error (diagnostic s.line s.ctx (controlError c))
              else .ok (some c, s)
  | [] => .ok (none, s)

def starts (cs : List Char) : P Bool := fun s => .ok (cs.isPrefixOf s.cs, s)

def bump : P Unit := modify fun s =>
  match s.cs with
  | [] => s
  | c :: r => { s with cs := r, line := if c == '\n' then s.line + 1 else s.line }

-- A rejected delimiter was read, unlike a newline terminating a string.
def failRead {α : Type} (msg : String) : P α := do
  bump
  failHere msg

def eat (c : Char) : P Bool := do
  if (← peek) == some c then bump; return true
  return false

def skipH : P Unit := modify fun s => {s with cs := s.cs.dropWhile hspace}

def scanLayout (ctx : List String) (line : Nat) (comment : Bool) :
    List Char → Except String (List Char × Nat)
  | [] => .ok ([], line)
  | c :: r =>
    if c == '\n' then scanLayout ctx (line+1) false r
    else if control c then .error (diagnostic line ctx (controlError c))
    else if comment || hspace c || c == '#' then scanLayout ctx line (comment || c == '#') r
    else .ok (c :: r, line)

def skipLayout : P Unit := fun s => do
  let (cs, line) ← scanLayout s.ctx s.line false s.cs
  return ((), {s with cs, line})

def setCtx (k : List String) : P Unit := modify fun s => {s with ctx := k}

def takeFlat (p : Char → Bool) : P (List Char) := fun s =>
  .ok (s.cs.takeWhile p, {s with cs := s.cs.dropWhile p})

def continuation : P Bool := fun s =>
  match s.cs.dropWhile hspace with
  | '\n' :: r =>
    let ws := r.takeWhile (fun c => hspace c || c == '\n')
    .ok (true, {s with cs := r.dropWhile (fun c => hspace c || c == '\n'),
                       line := s.line + 1 + (ws.filter (· == '\n')).length})
  | _ => .ok (false, s)

def readUnicode (len : Nat) : P Char := do
  let s ← get
  let ds := s.cs.take len
  if let some c := ds.find? control then failHere (controlError c)
  if ds.length != len || !ds.all (fun c => digitVal c < 16) then
    failHere ("invalid Unicode escape: expected " ++ toString len ++ " hexadecimal digits")
  let val := ds.foldl (fun n c => n * 16 + digitVal c) 0
  if val > 0x10ffff || (0xd800 ≤ val && val ≤ 0xdfff) then
    let mark := if len == 4 then "\\u" else "\\U"
    failHere ("Escaped character '" ++ mark ++ String.ofList ds ++ "' is not valid UTF-8.")
  set {s with cs := s.cs.drop len}
  return Char.ofNat val

def readEscape : P Char := do
  let some c ← peek | failEnd "unexpected EOF in string"
  bump
  match c with
  | 'b' => return Char.ofNat 8
  | 'f' => return Char.ofNat 12
  | 't' => return '\t'
  | 'r' => return '\r'
  | 'n' => return '\n'
  | '"' => return '"'
  | '\\' => return '\\'
  | 'u' => readUnicode 4
  | 'U' => readUnicode 8
  | _ => failHere ("invalid escape in string '\\" ++ String.singleton c ++ "'")

def stringLoop (q : Char) (multi : Bool) : Nat → List Char → P String
  | 0, _ => failHere "unterminated string"
  | n+1, acc => do
    let some c ← peek | failEnd ("unexpected EOF; expected " ++ showRune q)
    if c == q then
      bump
      if !multi then return String.ofList acc.reverse
      if ← starts [q, q] then
        bump; bump
        let more ← eat q
        let last ← if more then eat q else pure false
        let endChars := if last then q :: q :: acc else if more then q :: acc else acc
        return String.ofList endChars.reverse
      return ← stringLoop q multi n (c :: acc)
    if c == '\\' && q == '"' then
      bump
      if multi then
        if ← continuation then return ← stringLoop q multi n acc
      let d ← readEscape
      return ← stringLoop q multi n (d :: acc)
    if c == '\n' && !multi then failHere "strings cannot contain newlines"
    bump
    stringLoop q multi n (c :: acc)

def quoted (q : Char) (allowMulti : Bool) : P String := do
  bump
  let multi := allowMulti && (← starts [q, q])
  if multi then
    bump; bump
    let _ ← eat '\n'
  stringLoop q multi (← get).budget []

def emptyHeader : String := "unexpected end of table name (table names cannot be empty)"
def blankKey : String := "unexpected '=': key name appears blank"

def keyPart (header : Bool) : P String := do
  let some c ← peek | failHere (if header then emptyHeader else blankKey)
  if header && c == ']' then failHere emptyHeader
  if !header && c == '=' then failHere blankKey
  if c == '"' || c == '\'' then return ← quoted c false
  if bareChar c then return String.ofList (← takeFlat bareChar)
  failHere ("expected a bare key or quoted key, but got " ++ showRune c ++ " instead")

def keysLoop (header : Bool) : Nat → List String → P (List String)
  | 0, _ => failHere "unterminated key"
  | n+1, rev => do
    skipH
    let k ← keyPart header
    skipH
    if ← eat '.' then keysLoop header n (k :: rev)
    else return (k :: rev).reverse

def keyPath (header : Bool := false) : P (List String) := do
  keysLoop header (← get).budget []

def equalsSign : P Unit := do
  let some c ← peek | failEnd "unexpected EOF; expected key separator '='"
  if c == '=' then bump
  else failRead ("expected '.' or '=', but got " ++ showRune c ++ " instead")

end Yj.TomlText
