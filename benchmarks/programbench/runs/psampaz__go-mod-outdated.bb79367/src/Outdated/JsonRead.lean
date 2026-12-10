import Outdated.Types
namespace Outdated.JsonRead

open Outdated.Types (Json)

private abbrev asc (c : Char) : UInt8 := c.toNat.toUInt8

private def space (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def hexByte (b : UInt8) : Bool :=
  digit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def quoteByte (b : UInt8) : String :=
  let n := b.toNat
  let body := match n with
    | 7 => "\\a"
    | 8 => "\\b"
    | 9 => "\\t"
    | 10 => "\\n"
    | 11 => "\\v"
    | 12 => "\\f"
    | 13 => "\\r"
    | 39 => "\\'"
    | 92 => "\\\\"
    | _ =>
      if n < 32 || n == 127 then
        String.ofList ['\\', 'x', hexChar (n / 16), hexChar (n % 16)]
      else if (128 ≤ n && n ≤ 160) || n == 173 then
        String.ofList ['\\', 'u', '0', '0', hexChar (n / 16), hexChar (n % 16)]
      else String.singleton (Char.ofNat n)
  "'" ++ body ++ "'"

private def bad (b : UInt8) (context : String) : String :=
  "invalid character " ++ quoteByte b ++ " " ++ context

private def repl : Char := Char.ofNat 0xfffd

private def isCont (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xbf

/-- Return a scalar and the number of continuation bytes used. Recovery
    consumes just the leading byte (zero continuations), even on truncation. -/
private def scalar (b : UInt8) (bs : List UInt8) : Char × Nat :=
  if b < 0x80 then (Char.ofNat b.toNat, 0)
  else if 0xc2 ≤ b && b ≤ 0xdf then
    match bs with
    | a :: _ =>
      if isCont a then (Char.ofNat ((b.toNat - 0xc0) * 64 + a.toNat % 64), 1)
      else (repl, 0)
    | [] => (repl, 0)
  else if 0xe0 ≤ b && b ≤ 0xef then
    match bs with
    | a :: c :: _ =>
      let u := ((b.toNat - 0xe0) * 64 + a.toNat % 64) * 64 + c.toNat % 64
      if isCont a && isCont c && 0x800 ≤ u && !(0xd800 ≤ u && u ≤ 0xdfff) then
        (Char.ofNat u, 2)
      else (repl, 0)
    | _ => (repl, 0)
  else if 0xf0 ≤ b && b ≤ 0xf4 then
    match bs with
    | a :: c :: d :: _ =>
      let u := (((b.toNat - 0xf0) * 64 + a.toNat % 64) * 64 + c.toNat % 64) * 64 + d.toNat % 64
      if isCont a && isCont c && isCont d && 0x10000 ≤ u && u ≤ 0x10ffff then
        (Char.ofNat u, 3)
      else (repl, 0)
    | _ => (repl, 0)
  else (repl, 0)

private def repair (input : List UInt8) (skip : Nat) (s : String) : String :=
  match input with
  | [] => s
  | b :: bs =>
    match skip with
    | n+1 => repair bs n s
    | 0 =>
      let (c, n) := scalar b bs
      repair bs n (s.push c)
termination_by structural input

/-- UTF-8 repair used by ordinary Go strings (one replacement per invalid byte). -/
def repairedText (buf : ByteArray) : String :=
  match String.fromUTF8? buf with
  | some s => s
  | none => repair buf.data.toList 0 ""

private def nibble (c : Char) : Nat :=
  let n := c.toNat
  if n ≤ 57 then n - 48 else if n ≤ 70 then n - 55 else n - 87

private def unit16 (a b c d : Char) : Nat :=
  ((nibble a * 16 + nibble b) * 16 + nibble c) * 16 + nibble d

private def simpleEscape (c : Char) : Char :=
  match c with
  | 'b' => Char.ofNat 8
  | 'f' => Char.ofNat 12
  | 'n' => '\n'
  | 'r' => '\r'
  | 't' => '\t'
  | _ => c

private def flushHigh (s : String) (pending : Nat) : String :=
  if pending == 0 then s else s.push repl

/-- The lexer already validated the escapes. Buffer one high surrogate so
    only an immediately following escaped low surrogate can complete it. -/
private def unescape (input : List Char) (s : String) (pending : Nat) : String :=
  match input with
  | [] => flushHigh s pending
  | '\\' :: 'u' :: a :: b :: c :: d :: tl =>
    let u := unit16 a b c d
    if 0xd800 ≤ u && u ≤ 0xdbff then unescape tl (flushHigh s pending) u
    else if 0xdc00 ≤ u && u ≤ 0xdfff then
      let c := if pending == 0 then repl
               else Char.ofNat (0x10000 + (pending - 0xd800) * 1024 + (u - 0xdc00))
      unescape tl (s.push c) 0
    else unescape tl ((flushHigh s pending).push (Char.ofNat u)) 0
  | '\\' :: e :: tl => unescape tl ((flushHigh s pending).push (simpleEscape e)) 0
  | c :: tl => unescape tl ((flushHigh s pending).push c) 0
termination_by structural input

private abbrev Fields := List (String × Json)

/-- Where to deliver a value. Depth is cached so the depth check never walks
    the open containers. Items and fields in unfinished containers are reversed. -/
private inductive Slot where
  | root
  | elem (depth : Nat) (items : List Json) (outer : Slot)
  | field (depth : Nat) (key : String) (fields : Fields) (outer : Slot)

private def Slot.depth : Slot → Nat
  | .root => 0
  | .elem n _ _ | .field n _ _ _ => n

private inductive TextSlot where
  | value (dst : Slot)
  | key (fields : Fields) (outer : Slot)

private inductive Quoting where
  | plain (hadEscape : Bool)
  | slash
  | hex (left : Nat)

private inductive NumPhase where
  | minus | zero | intDigits | point | frac | expStart | expSign | expDigits

private inductive State where
  | value (dst : Slot)
  | arrayStart (outer : Slot)
  | key (mayClose : Bool) (fields : Fields) (outer : Slot)
  | colon (key : String) (fields : Fields) (outer : Slot)
  | afterArray (items : List Json) (outer : Slot)
  | afterObject (fields : Fields) (outer : Slot)
  | string (q : Quoting) (buf : ByteArray) (dst : TextSlot)
  | literal (word : String) (want : Char) (left : List Char) (result : Json) (dst : Slot)
  | number (phase : NumPhase) (spelling : String) (dst : Slot)

private inductive Move where
  | more (state : State)
  | emit (v : Json)
  | emitBefore (v : Json)
  | error (msg : String)

private def give (v : Json) : Slot → Move
  | .root => .emit v
  | .elem _ items outer => .more (.afterArray (v :: items) outer)
  | .field _ key fields outer => .more (.afterObject ((key, v) :: fields) outer)

private def arraySep (b : UInt8) (items : List Json) (outer : Slot) : Move :=
  if space b then .more (.afterArray items outer)
  else if b == asc ',' then .more (.value (.elem (outer.depth + 1) items outer))
  else if b == asc ']' then give (.arr items.reverse) outer
  else .error (bad b "after array element")

private def objectSep (b : UInt8) (fields : Fields) (outer : Slot) : Move :=
  if space b then .more (.afterObject fields outer)
  else if b == asc ',' then .more (.key false fields outer)
  else if b == asc '}' then give (.obj fields.reverse) outer
  else .error (bad b "after object key:value pair")

private def startValue (b : UInt8) (dst : Slot) : Move :=
  if space b then .more (.value dst)
  else if b == asc '{' then
    if dst.depth < 10000 then .more (.key true [] dst) else .error (bad b "exceeded max depth")
  else if b == asc '[' then
    if dst.depth < 10000 then .more (.arrayStart dst) else .error (bad b "exceeded max depth")
  else if b == asc '"' then .more (.string (.plain false) ByteArray.empty (.value dst))
  else if b == asc 'n' then .more (.literal "null" 'u' ['l', 'l'] .null dst)
  else if b == asc 't' then .more (.literal "true" 'r' ['u', 'e'] (.bool true) dst)
  else if b == asc 'f' then .more (.literal "false" 'a' ['l', 's', 'e'] (.bool false) dst)
  else if b == asc '-' then .more (.number .minus "-" dst)
  else if b == asc '0' then .more (.number .zero "0" dst)
  else if digit b then .more (.number .intDigits (String.singleton (Char.ofNat b.toNat)) dst)
  else .error (bad b "looking for beginning of value")

private def endString (hadEscape : Bool) (buf : ByteArray) (dst : TextSlot) : Move :=
  let raw := repairedText buf
  let v := if hadEscape then unescape raw.toList "" 0 else raw
  match dst with
  | .value slot => give (.str v buf) slot
  | .key fields outer => .more (.colon v fields outer)

private def stringByte (b : UInt8) (q : Quoting) (buf : ByteArray) (dst : TextSlot) : Move :=
  match q with
  | .plain escaped =>
    if b == asc '"' then endString escaped buf dst
    else if b == asc '\\' then .more (.string .slash (buf.push b) dst)
    else if b < 32 then .error (bad b "in string literal")
    else .more (.string (.plain escaped) (buf.push b) dst)
  | .slash =>
    if b == asc 'u' then .more (.string (.hex 4) (buf.push b) dst)
    else if b == asc '"' || b == asc '\\' || b == asc '/' || b == asc 'b' ||
        b == asc 'f' || b == asc 'n' || b == asc 'r' || b == asc 't' then
      .more (.string (.plain true) (buf.push b) dst)
    else .error (bad b "in string escape code")
  | .hex n =>
    if hexByte b then
      let q' : Quoting := if n == 1 then .plain true else .hex (n - 1)
      .more (.string q' (buf.push b) dst)
    else .error (bad b "in \\u hexadecimal character escape")

private inductive NumStep where
  | take (phase : NumPhase)
  | boundary
  | error (context : String)

private def isExp (b : UInt8) : Bool := b == asc 'e' || b == asc 'E'

private def endInt (b : UInt8) : NumStep :=
  if b == asc '.' then .take .point
  else if isExp b then .take .expStart
  else .boundary

private def expDigit (b : UInt8) : NumStep :=
  if digit b then .take .expDigits else .error "in exponent of numeric literal"

private def numStep (b : UInt8) : NumPhase → NumStep
  | .minus =>
    if b == asc '0' then .take .zero
    else if digit b then .take .intDigits
    else .error "in numeric literal"
  | .zero => endInt b
  | .intDigits => if digit b then .take .intDigits else endInt b
  | .point => if digit b then .take .frac else .error "after decimal point in numeric literal"
  | .frac => if digit b then .take .frac else if isExp b then .take .expStart else .boundary
  | .expStart => if b == asc '+' || b == asc '-' then .take .expSign else expDigit b
  | .expSign => expDigit b
  | .expDigits => if digit b then .take .expDigits else .boundary

private def numberByte (b : UInt8) (phase : NumPhase) (spelling : String) (dst : Slot) : Move :=
  match numStep b phase with
  | .take p => .more (.number p (spelling.push (Char.ofNat b.toNat)) dst)
  | .error context => .error (bad b context)
  | .boundary =>
    -- At top level the lookahead belongs to the caller. Inside a container
    -- the very same byte is its separator (or its syntax error).
    match dst with
    | .root => .emitBefore (.num spelling)
    | .elem _ items outer => arraySep b (.num spelling :: items) outer
    | .field _ key fields outer => objectSep b ((key, .num spelling) :: fields) outer

private def step (b : UInt8) : State → Move
  | .value dst => startValue b dst
  | .arrayStart outer =>
    if space b then .more (.arrayStart outer)
    else if b == asc ']' then give (.arr []) outer
    else startValue b (.elem (outer.depth + 1) [] outer)
  | .key mayClose fields outer =>
    if space b then .more (.key mayClose fields outer)
    else if b == asc '"' then .more (.string (.plain false) ByteArray.empty (.key fields outer))
    else if mayClose && b == asc '}' then give (.obj []) outer
    else .error (bad b "looking for beginning of object key string")
  | .colon key fields outer =>
    if space b then .more (.colon key fields outer)
    else if b == asc ':' then .more (.value (.field (outer.depth + 1) key fields outer))
    else .error (bad b "after object key")
  | .afterArray items outer => arraySep b items outer
  | .afterObject fields outer => objectSep b fields outer
  | .literal word want left result dst =>
    if b == asc want then
      match left with
      | [] => give result dst
      | w :: ws => .more (.literal word w ws result dst)
    else .error (bad b ("in literal " ++ word ++ " (expecting '" ++ String.singleton want ++ "')"))
  | .number phase spelling dst => numberByte b phase spelling dst
  | .string q buf dst => stringByte b q buf dst

/-- Opaque continuation across short POSIX reads. The parser retains its byte
    and container state instead of rescanning a growing incomplete value. -/
inductive Cursor where
  | scanning (phase : State)
  | scalarEnd (v : Json)

def start : Cursor := .scanning (.value .root)

inductive Scanned where
  | more (resume : Cursor)
  | value (v : Json) (rest : List UInt8)
  | stop
  | error (msg : String)

private abbrev Result := Except String (Option (Json × List UInt8))

private def atEnd : State → Result
  | .value .root => .ok none
  | .number p spelling .root =>
    match numStep 32 p with
    | .boundary => .ok (some (.num spelling, []))
    | _ => .error "unexpected EOF"
  | _ => .error "unexpected EOF"

private def primitive : Json → Bool
  | .arr _ | .obj _ => false
  | _ => true

private def scan (eof : Bool) (input : List UInt8) (s : State) : Scanned :=
  match input with
  | [] => if !eof then .more (.scanning s) else
    match atEnd s with
    | .ok none => .stop
    | .ok (some (v, rest)) => .value v rest
    | .error msg => .error msg
  | b :: bs =>
    match step b s with
    | .more s' => scan eof bs s'
    | .emit v =>
      if !eof && bs.isEmpty && primitive v then .more (.scalarEnd v)
      else .value v bs
    | .emitBefore v => .value v input
    | .error e => .error e
termination_by structural input

def feed (cursor : Cursor) (input : List UInt8) (eof : Bool) : Scanned :=
  match cursor with
  | .scanning s => scan eof input s
  | .scalarEnd v =>
    if eof || !input.isEmpty then .value v input else .more cursor

/-- Read one JSON value, skipping leading JSON whitespace. On success the
    suffix starts immediately after the value, even for adjacent scalars. -/
def next (input : List UInt8) : Except String (Option (Outdated.Types.Json × List UInt8)) :=
  match feed start input true with
  | .value v rest => .ok (some (v, rest))
  | .stop => .ok none
  | .error msg => .error msg
  | .more _ => .error "unexpected EOF"

private theorem scan_resume (a : List UInt8) (s : State) (nextCursor : Cursor)
    (h : scan false a s = .more nextCursor) (b : List UInt8) (eof : Bool) :
    scan eof (a ++ b) s = feed nextCursor b eof := by
  induction a generalizing s with
  | nil =>
    simp [scan] at h
    subst nextCursor
    rfl
  | cons x xs ih =>
    cases hs : step x s with
    | more s' =>
      simp [scan, hs] at h ⊢
      exact ih s' h
    | emitBefore v => simp [scan, hs] at h
    | error msg => simp [scan, hs] at h
    | emit v =>
      cases xs with
      | cons y ys => simp [scan, hs] at h
      | nil =>
        cases hp : primitive v <;> simp [scan, hs, hp] at h
        subst nextCursor
        cases b <;> cases eof <;> simp [scan, hs, hp, feed]

/-- Supplying additional bytes to a suspended lexical state agrees with
    reading the two fragments together, including a scalar on a read boundary. -/
theorem feed_resume (cursor nextCursor : Cursor) (a b : List UInt8) (eof : Bool)
    (h : feed cursor a false = .more nextCursor) :
    feed cursor (a ++ b) eof = feed nextCursor b eof := by
  cases cursor with
  | scanning s => exact scan_resume a s nextCursor h b eof
  | scalarEnd v =>
    cases a with
    | cons x xs => simp [feed] at h
    | nil =>
      simp [feed] at h
      subst nextCursor
      rfl

end Outdated.JsonRead
