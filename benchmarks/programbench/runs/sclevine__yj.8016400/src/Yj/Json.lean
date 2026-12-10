import Yj.Types
import Yj.Input
namespace Yj.Json
open Yj.Types

abbrev ParseResult := Except String Val

private def problem {α : Type} (msg : String) : Except String α :=
  .error ("Error parsing JSON: " ++ msg)

-- encoding/json quotes the offending byte, not the offending Unicode scalar.
-- Since the input here is a String, the first byte suffices at a character boundary.
private def quoteByte (c : Char) : String := Id.run do
  let n := c.toNat
  let b := if n < 0x80 then n else if n < 0x800 then 0xc0 + n / 64
           else if n < 0x10000 then 0xe0 + n / 4096 else 0xf0 + n / 262144
  let body := match b with
    | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n"
    | 11 => "\\v" | 12 => "\\f" | 13 => "\\r"
    | 39 => "\\'" | 92 => "\\\\"
    | _ => if b < 32 || b == 127 then "\\x" ++ String.ofList [hexDigit (b/16), hexDigit b]
           else String.singleton (Char.ofNat b)
  return "'" ++ body ++ "'"

private def invalid {α : Type} (c : Char) (why : String) : Except String α :=
  problem ("invalid character " ++ quoteByte c ++ " " ++ why)

private def space (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' <= c && c <= 'f' then some (c.toNat - 87)
  else if 'A' <= c && c <= 'F' then some (c.toNat - 55)
  else none

private inductive Escape where
  | plain
  | slash
  | hex (left value : Nat)

private structure Chars where
  rev : List Char := []
  esc : Escape := .plain
  high : Option Nat := none
  bad : Bool := false

-- Only an adjacent pair of hexadecimal escapes may encode a non-BMP scalar.
private def Chars.put (s : Chars) (c : Char) : Chars :=
  { rev := c :: s.rev, bad := s.bad || s.high.isSome }

private def Chars.unit16 (s : Chars) (n : Nat) : Chars :=
  if 0xd800 <= n && n <= 0xdbff then
    { s with esc := .plain, high := some n, bad := s.bad || s.high.isSome }
  else if 0xdc00 <= n && n <= 0xdfff then
    match s.high with
    | some h =>
      let scalar := 0x10000 + (h - 0xd800) * 1024 + (n - 0xdc00)
      { rev := Char.ofNat scalar :: s.rev, bad := s.bad }
    | none => { s with bad := true, esc := .plain }
  else s.put (Char.ofNat n)

private inductive StringStep where
  | more (s : Chars)
  | done (v : String) (bad : Bool)

private def readChar (s : Chars) (c : Char) : Except String StringStep :=
  match s.esc with
  | .plain =>
    if c == '"' then .ok (.done (String.ofList s.rev.reverse) (s.bad || s.high.isSome))
    else if c == '\\' then .ok (.more {s with esc := .slash})
    else if c.toNat < 32 then invalid c "in string literal"
    else .ok (.more (s.put c))
  | .slash =>
    match c with
    | 'u' => .ok (.more {s with esc := .hex 4 0})
    | '"' | '\\' | '/' => .ok (.more (s.put c))
    | 'b' => .ok (.more (s.put (Char.ofNat 8)))
    | 'f' => .ok (.more (s.put (Char.ofNat 12)))
    | 'r' => .ok (.more (s.put '\r'))
    | 't' => .ok (.more (s.put '\t'))
    | 'n' => .ok (.more (s.put '\n'))
    | _ => invalid c "in string escape code"
  | .hex left value =>
    match hexVal c with
    | none => invalid c "in \\u hexadecimal character escape"
    | some d =>
      let n := value * 16 + d
      if left == 1 then .ok (.more (s.unit16 n))
      else .ok (.more {s with esc := .hex (left - 1) n})

private inductive NumPhase where
  | sign | zero | whole | point | fraction | expMark | expSign | exponent

private def decimalStart (c : Char) : Option NumPhase :=
  if c == '-' then some .sign else if c == '0' then some .zero
  else if c.isDigit then some .whole else none

-- none means the number is complete and c still belongs to the outer grammar.
private def advanceNum (p : NumPhase) (c : Char) : Except String (Option NumPhase) :=
  let ee := c == 'e' || c == 'E'
  match p with
  | .sign =>
    if c == '0' then .ok (some .zero)
    else if c.isDigit then .ok (some .whole) else invalid c "in numeric literal"
  | .zero | .whole =>
    if c == '.' then .ok (some .point) else if ee then .ok (some .expMark)
    else match p with
      | .whole => .ok (if c.isDigit then some .whole else none)
      | _ => .ok none
  | .point =>
    if c.isDigit then .ok (some .fraction) else invalid c "after decimal point in numeric literal"
  | .fraction =>
    .ok (if c.isDigit then some .fraction else if ee then some .expMark else none)
  | .expMark =>
    if c == '+' || c == '-' then .ok (some .expSign)
    else if c.isDigit then .ok (some .exponent) else invalid c "in exponent of numeric literal"
  | .expSign =>
    if c.isDigit then .ok (some .exponent) else invalid c "in exponent of numeric literal"
  | .exponent => .ok (if c.isDigit then some .exponent else none)

-- The grammar has already excluded leading zeroes. Compare decimal widths first
-- so even an arbitrarily long integer lexeme needs no big-integer conversion.
private def numberVal (rev : List Char) (p : NumPhase) : Val := Id.run do
  let cs := rev.reverse
  let raw := String.ofList cs
  match p with
  | .zero => return .int "0"
  | .whole =>
    let neg := cs.head? == some '-'
    let digits := if neg then cs.drop 1 else cs
    let limit := if neg then "9223372036854775808" else "18446744073709551615"
    let n := digits.length
    if n < limit.length || (n == limit.length && String.ofList digits <= limit) then
      return .int raw
    return .float raw
  | _ => return .float raw

private abbrev Fields := List (String × Val)

-- Parent frames contain the values to the left of the hole, in reverse order.
private inductive Frame where
  | elem (rev : List Val)
  | field (rev : Fields) (key : String)

private structure Ctx where
  stack : List Frame := []
  depth : Nat := 0
  -- A decoding error does not mask a syntax error later in the document.
  badEscape : Bool := false

private inductive Need where
  | value
  | arrayStart
  | arraySep (rev : List Val)
  | key (rev : Fields) (allowEnd : Bool)
  | colon (rev : Fields) (keyName : String)
  | objectSep (rev : Fields)
  | endTop (v : Val)

private inductive Mode where
  | between (need : Need)
  | quoted (keyRev : Option Fields) (s : Chars)
  | num (p : NumPhase) (rev : List Char)
  | word (name : String) (v : Val) (next : Char) (rest : List Char)

private abbrev Machine := Ctx × Mode

private def accept (ctx : Ctx) (v : Val) : Ctx × Need :=
  match ctx.stack with
  | [] => (ctx, .endTop v)
  | .elem vs :: tail => ({ctx with stack := tail}, .arraySep (v :: vs))
  | .field pairs k :: tail => ({ctx with stack := tail}, .objectSep ((k,v) :: pairs))

private def afterValue (ctx : Ctx) (v : Val) : Machine :=
  let (ctx, need) := accept ctx v
  (ctx, .between need)

private def openGroup (ctx : Ctx) (c : Char) (need : Need) : Except String Machine :=
  if ctx.depth == 10000 then invalid c "exceeded max depth"
  else .ok ({ctx with depth := ctx.depth + 1}, .between need)

private def closeGroup (ctx : Ctx) (v : Val) : Except String Machine :=
  .ok (afterValue {ctx with depth := ctx.depth - 1} v)

private def beginValue (ctx : Ctx) (c : Char) : Except String Machine :=
  match c with
  | '{' => openGroup ctx c (.key [] true)
  | '[' => openGroup ctx c .arrayStart
  | '"' => .ok (ctx, .quoted none {})
  | 't' => .ok (ctx, .word "true" (.bool true) 'r' ['u', 'e'])
  | 'f' => .ok (ctx, .word "false" (.bool false) 'a' ['l', 's', 'e'])
  | 'n' => .ok (ctx, .word "null" .null 'u' ['l', 'l'])
  | _ =>
    match decimalStart c with
    | some p => .ok (ctx, .num p [c])
    | none => invalid c "looking for beginning of value"

private def punctuation (ctx : Ctx) (need : Need) (c : Char) : Except String Machine :=
  if space c then .ok (ctx, .between need)
  else match need with
    | .value => beginValue ctx c
    | .arrayStart =>
      if c == ']' then closeGroup ctx (.arr [])
      else beginValue {ctx with stack := .elem [] :: ctx.stack} c
    | .arraySep vs =>
      if c == ',' then .ok ({ctx with stack := .elem vs :: ctx.stack}, .between .value)
      else if c == ']' then closeGroup ctx (.arr vs.reverse)
      else invalid c "after array element"
    | .key rev allowEnd =>
      if c == '"' then .ok (ctx, .quoted (some rev) {})
      else if allowEnd && c == '}' then closeGroup ctx (.obj [])
      else invalid c "looking for beginning of object key string"
    | .colon rev k =>
      if c == ':' then .ok ({ctx with stack := .field rev k :: ctx.stack}, .between .value)
      else invalid c "after object key"
    | .objectSep rev =>
      if c == ',' then .ok (ctx, .between (.key rev false))
      else if c == '}' then closeGroup ctx (.obj rev.reverse)
      else invalid c "after object key:value pair"
    | .endTop _ => invalid c "after top-level value"

private def step (ctx : Ctx) (mode : Mode) (c : Char) : Except String Machine := do
  match mode with
  | .between need => punctuation ctx need c
  | .num p rev =>
    match ← advanceNum p c with
    | some q => return (ctx, .num q (c :: rev))
    | none =>
      let (ctx, need) := accept ctx (numberVal rev p)
      punctuation ctx need c
  | .word name v next rest =>
    if c != next then invalid c ("in literal " ++ name ++ " (expecting " ++ quoteByte next ++ ")")
    else match rest with
      | [] => return afterValue ctx v
      | n :: ns => return (ctx, .word name v n ns)
  | .quoted keyRev s =>
    match ← readChar s c with
    | .more s' => return (ctx, .quoted keyRev s')
    | .done v bad =>
      let ctx := {ctx with badEscape := ctx.badEscape || bad}
      match keyRev with
      | some rev => return (ctx, .between (.colon rev v))
      | none => return afterValue ctx (.str v)

private def finish (ctx : Ctx) (mode : Mode) : ParseResult := do
  -- At EOF the Go scanner supplies one space. This terminates a complete
  -- number but also distinguishes, for example, "1e" from "[1".
  let (ctx, m) ← step ctx mode ' '
  match m with
  | .between (.endTop v) =>
    return v
  | _ => problem "unexpected end of JSON input"

private def feed (ctx : Ctx) (m : Mode) : List Char → ParseResult
  | [] => finish ctx m
  | c :: cs =>
    match step ctx m c with
    | .error e => .error e
    | .ok (ctx', m') => feed ctx' m' cs

-- Options act at conversion/rendering boundaries, not on JSON string tokens.
private def yamlSyntax {α : Type} (line : Nat) (why : String) : Except String α :=
  problem ("yaml: " ++ (if line > 1 then "line " ++ toString line ++ ": " else "") ++ why)

private def yamlEscapes : Nat → List Char → Except String Unit
  | line, '\\' :: 'u' :: a :: b :: c :: d :: tail =>
    if a.toLower == 'd' && (hexVal b).getD 0 >= 8 then
      yamlSyntax line "found invalid Unicode character escape code"
    else yamlEscapes line tail
  | line, '\\' :: '/' :: _ => yamlSyntax line "found unknown escape character"
  | line, '\\' :: _ :: tail => yamlEscapes line tail
  | line, '\r' :: '\n' :: tail => yamlEscapes (line+1) tail
  | line, c :: tail => yamlEscapes (if [10,13,133,8232,8233].contains c.toNat then line+1 else line) tail
  | _, [] => .ok ()

private def yBreak (c : Char) := [133,8232,8233].contains c.toNat
private def foldBreaks (spacesBefore : Nat) (rev : List Char) (acc : List Char) : List Char :=
  match rev.reverse with
  | [] => List.replicate spacesBefore ' ' ++ acc
  | c :: tail =>
    let output := if c.toNat == 133 then (if tail.isEmpty then [' '] else tail) else c::tail
    (output.map (fun k => if k.toNat == 133 then '\n' else k)).reverse.foldr
      (fun ch out => if ch == '\n' then 'n'::'\\'::out else ch::out) acc

private def foldLines (spacesBefore : Nat) (rev acc : List Char) : List Char → String
  | [] => String.ofList ((foldBreaks spacesBefore rev acc).reverse)
  | c :: cs =>
    if c == ' ' then foldLines (spacesBefore+1) rev acc cs
    else if yBreak c then foldLines 0 (c::rev) acc cs
    else foldLines 0 [] (c :: foldBreaks spacesBefore rev acc) cs

-- A JSON object key is a simple key in the decoder's YAML representation:
-- its terminating colon is on the same line and at most 1024 characters away.
private structure Mark where
  line : Nat := 0
  offset : Nat := 0
  maps : List Nat := []
  keyLine : Nat := 0
  keyOffset : Nat := 0
  quoted : Bool := false
  escaped : Bool := false
  cr : Bool := false

private def checkColons (st : Mark) (cs : List Char) : Except String Unit := do
  match cs with
  | [] => pure ()
  | c :: tail =>
    let mut p := st
    if st.quoted then
      if st.escaped then p := {p with escaped := false}
      else if c == '\\' then p := {p with escaped := true}
      else if c == '"' then p := {p with quoted := false}
    else if c == '"' then
      p := {p with quoted := true, keyLine := st.line, keyOffset := st.offset}
    else if c == '{' || c == '[' then p := {p with maps := st.line::st.maps}
    else if c == '}' || c == ']' then p := {p with maps := st.maps.drop 1}
    else if c == ':' && (st.keyLine != st.line || st.offset-st.keyOffset > 1024) then
      let ln := st.maps.headD 0
      let ln := if ln != 0 then ln else st.line
      let loc := if ln == 0 then "" else "line " ++ toString ln ++ ": "
      problem ("yaml: " ++ loc ++ "did not find expected ',' or '}'")
    let br := c == '\r' || (c == '\n' && !st.cr) || yBreak c
    checkColons {p with line := st.line+(if br then 1 else 0), cr := c == '\r', offset := st.offset+1} tail

def parse (_opts : Opts) (s : String) : Except String Val := do
  let cs := s.toList
  let v ← feed {} (.between .value) cs
  if !cs.all Yj.Input.yamlChar then problem "yaml: control characters are not allowed"
  else
    if s.contains '\\' then yamlEscapes 1 cs
    if (s.utf8ByteSize > 1024 || cs.any (fun c => c == '\n' || c == '\r' || yBreak c)) && s.contains ':' then checkColons {} cs
    if cs.any yBreak then
      feed {} (.between .value) (foldLines 0 [] [] cs).toList
    else pure v

end Yj.Json
