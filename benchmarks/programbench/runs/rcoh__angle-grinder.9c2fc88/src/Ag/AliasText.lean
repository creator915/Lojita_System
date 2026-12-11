import Ag.Types
namespace Ag.AliasText

/-- Scanner coordinates count characters in the CRLF-normalized alias file. -/
structure Cursor where
  cs : List Char
  pos : Nat

structure Fault where
  pos : Nat
  width : Nat
  note : String

abbrev Result (α : Type) := Except Fault α

def failAt (p : Nat) (msg : String) (width : Nat := 1) : Result α :=
  .error ⟨p, width, msg⟩

def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

def skipWhile (f : Char → Bool) : List Char → Nat → Cursor
  | [], p => ⟨[], p⟩
  | c :: cs, p => if f c then skipWhile f cs (p+1) else ⟨c :: cs, p⟩

def hspace (s : Cursor) : Cursor := skipWhile horizontal s.cs s.pos

private def gap : List Char → Nat → Bool → Cursor
  | [], p, _ => ⟨[], p⟩
  | c :: cs, p, comment =>
    if c == '\n' then gap cs (p+1) false
    else if comment || c == '#' then gap cs (p+1) true
    else if horizontal c then gap cs (p+1) false
    else ⟨c :: cs, p⟩

def trivia (s : Cursor) : Cursor := gap s.cs s.pos false

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 97 + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 65 + 10)
  else none

private inductive StrMode where
  | text | escape | toEol | trimGap | hex (left total : Nat)

private def escapeCode : Char → Option Char
  | 'b' => some (Char.ofNat 8)
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'f' => some (Char.ofNat 12)
  | 'r' => some '\r'
  | '"' => some '"'
  | '\\' => some '\\'
  | _ => none

/-- A fourth or fifth quote at a multiline terminator is part of the value. -/
private def endTriple (q : Char) (tail : List Char) (pos : Nat) (acc : List Char) :
    String × Cursor :=
  match tail with
  | x :: y :: t =>
    if x == q && y == q then (String.ofList (q :: q :: acc).reverse, ⟨t, pos+2⟩)
    else if x == q then (String.ofList (q :: acc).reverse, ⟨y :: t, pos+1⟩)
    else (String.ofList acc.reverse, ⟨tail, pos⟩)
  | [x] => if x == q then (String.ofList (q :: acc).reverse, ⟨[], pos+1⟩)
           else (String.ofList acc.reverse, ⟨tail, pos⟩)
  | [] => (String.ofList acc.reverse, ⟨[], pos⟩)

private def stringBody (q : Char) (multi : Bool) :
    List Char → Nat → StrMode → List Char → Result (String × Cursor)
  | [], pos, _, _ => failAt pos "unterminated string"
  | c :: cs, pos, mode, acc => do
    match mode with
    | .escape =>
      if c == 'u' || c == 'U' then
        stringBody q multi cs (pos+1) (.hex (if c == 'u' then 4 else 8) 0) acc
      else if multi && c == '\n' then stringBody q multi cs (pos+1) .trimGap acc
      else if multi && horizontal c then stringBody q multi cs (pos+1) .toEol acc
      else match escapeCode c with
        | some x => stringBody q multi cs (pos+1) .text (x :: acc)
        | none => failAt pos "invalid escape sequence"
    | .hex n value =>
      let some k := hexDigit c | failAt pos "invalid hexadecimal escape"
      let v := 16 * value + k
      if n > 1 then stringBody q multi cs (pos+1) (.hex (n-1) v) acc
      else if v > 0x10ffff || (v ≥ 0xd800 && v ≤ 0xdfff) then
        failAt pos "invalid Unicode scalar value"
      else stringBody q multi cs (pos+1) .text (Char.ofNat v :: acc)
    | .toEol =>
      if horizontal c then stringBody q multi cs (pos+1) .toEol acc
      else if c == '\n' then stringBody q multi cs (pos+1) .trimGap acc
      else failAt pos "expected newline"
    | .text | .trimGap =>
      let skip := match mode with | .trimGap => horizontal c || c == '\n' | _ => false
      if skip then stringBody q multi cs (pos+1) .trimGap acc
      else if c == q then
        if !multi then return (String.ofList acc.reverse, ⟨cs, pos+1⟩)
        else match cs with
          | a :: b :: zs =>
            if a == q && b == q then return endTriple q zs (pos+3) acc
            else stringBody q multi cs (pos+1) .text (q :: acc)
          | _ => stringBody q multi cs (pos+1) .text (q :: acc)
      else if q == '"' && c == '\\' then stringBody q multi cs (pos+1) .escape acc
      else if c != '\t' && (c.toNat < 32 || c.toNat == 127) && !(multi && c == '\n') then
        failAt pos "invalid control character in string"
      else stringBody q multi cs (pos+1) .text (c :: acc)

def quoted (q : Char) (body : List Char) (pos : Nat) (allowMulti : Bool) :
    Result (String × Cursor) :=
  match body with
  | a :: b :: cs =>
    if allowMulti && a == q && b == q then
      match cs with
      | '\n' :: more => stringBody q true more (pos+3) .text []
      | _ => stringBody q true cs (pos+2) .text []
    else stringBody q false body pos .text []
  | _ => stringBody q false body pos .text []

def key (s : Cursor) : Result (String × Cursor) := do
  match s.cs with
  | '"' :: t => quoted '"' t (s.pos+1) false
  | '\'' :: t => quoted '\'' t (s.pos+1) false
  | _ =>
    let xs := s.cs.takeWhile fun c => c.isAlphanum || c == '-' || c == '_'
    if xs.isEmpty then failAt s.pos "invalid key"
    else return (String.ofList xs, ⟨s.cs.drop xs.length, s.pos+xs.length⟩)

def keyPath : Nat → Cursor → List String → Result (List String × Cursor)
  | 0, s, _ => failAt s.pos "invalid dotted key"
  | n+1, c, rev => do
    let (k, c) ← key (hspace c)
    let c := hspace c
    match c.cs with
    | '.' :: cs => keyPath n ⟨cs, c.pos+1⟩ (k :: rev)
    | _ => return ((k :: rev).reverse, c)

/-- Stable, path-independent TOML error block. No trailing newline. -/
def diagnostic (src : String) (e : Fault) : String :=
  let before := (src.take e.pos).toString.splitOn "\n"
  let n := before.length
  let off := (before.getLast?.getD "").length
  let row := (src.splitOn "\n")[n-1]?.getD ""
  let pad (k : Nat) := String.ofList (List.replicate k ' ')
  let tag := toString n
  let bar := pad tag.length ++ " |"
  let width := max 1 (min e.width (row.length - off))
  "TOML parse error at line " ++ tag ++ ", column " ++ toString (off+1) ++ "\n" ++
    bar ++ "\n" ++ tag ++ " | " ++ row ++ "\n" ++ bar ++ " " ++ pad off ++
    String.ofList (List.replicate width '^') ++ "\n" ++ e.note

end Ag.AliasText
