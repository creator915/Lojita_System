import Dead.Types
namespace Dead.ParseBase

open Dead.Types

/-- Private terminal codes distinguish a literal part of a string from punctuation
    with exactly the same spelling. Braces that close interpolation are paired in
    a single pass, independent of any later parser recovery. -/
def rawKey (t : Tok) : String :=
  match t.kind with
  | "ident" => if t.val == "or" then "or" else "#id"
  | "kw" => if t.val == "true" || t.val == "false" || t.val == "null" then "#id" else t.val
  | "sym" => t.val
  | "strStart" => "#str"
  | "strEnd" => "#endStr"
  | "strPart" => "#part"
  | "path" => "#path"
  | "uri" => "#uri"
  | "num" =>
    if t.val.contains '.' || t.val.contains 'e' || t.val.contains 'E' then "#float" else "#int"
  | _ => "#bad"

def classify (ts : Array Tok) : Array String :=
  let (keys, _) := ts.foldl (init := ((#[] : Array String), ([] : List Bool))) fun (a, bs) t =>
    let k := rawKey t
    if k == "{" then (a.push k, false :: bs)
    else if k == "${" then (a.push k, true :: bs)
    else if k == "}" then (a.push (if bs.head? == some true then "#endInterp" else "}"), bs.drop 1)
    else (a.push k, bs)
  keys

structure Cursor where
  toks : Array Tok
  keys : Array String
  eofTok : Tok
  pos : Nat := 0
  revErrors : List String := []
  deriving Inhabited

def cursor (ts : Array Tok) : Cursor :=
  let e := (ts.back?.map Tok.stop).getD 0
  { toks := ts, keys := classify ts, eofTok := ⟨"", e, e, "#eof"⟩ }

abbrev P (α : Type) := StateM Cursor α

def peek (ahead : Nat := 0) : P String := fun s =>
  (s.keys[s.pos + ahead]?.getD "#eof", s)

def here : P Tok := fun s => (s.toks[s.pos]?.getD s.eofTok, s)

def remaining : P Nat := fun s => (s.toks.size - s.pos, s)

def lastEnd : P Nat := fun s =>
  (if s.pos == 0 then 0 else (s.toks[s.pos-1]?.getD s.eofTok).stop, s)

def pop : P Tok := fun s =>
  match s.toks[s.pos]? with
  | none => (s.eofTok, s)
  | some t => (t, {s with pos := s.pos + 1})

def leaf (tag : Tag) (t : Tok) : Node := .mk tag t t.stop []

def finish (tag : Tag) (t : Tok) (cs : List Node) : P Node := do
  return .mk tag t (max t.stop (← lastEnd)) cs

def note (msg : String) : P Unit := modify fun s => {s with revErrors := msg :: s.revErrors}

def eofError : P Unit := note "unexpected end of file"

def tkName : String → String
  | "#id" => "TOKEN_IDENT"
  | "#int" => "TOKEN_INTEGER"
  | "#float" => "TOKEN_FLOAT"
  | "#str" => "TOKEN_STRING_START"
  | "#part" => "TOKEN_STRING_CONTENT"
  | "#endStr" => "TOKEN_STRING_END"
  | "#endInterp" => "TOKEN_INTERPOL_END"
  | "#path" => "TOKEN_PATH"
  | "#uri" => "TOKEN_URI"
  | "#bad" => "TOKEN_ERROR"
  | "{" => "TOKEN_L_BRACE"
  | "}" => "TOKEN_R_BRACE"
  | "[" => "TOKEN_L_BRACK"
  | "]" => "TOKEN_R_BRACK"
  | "(" => "TOKEN_L_PAREN"
  | ")" => "TOKEN_R_PAREN"
  | "${" => "TOKEN_INTERPOL_START"
  | ";" => "TOKEN_SEMICOLON"
  | ":" => "TOKEN_COLON"
  | "." => "TOKEN_DOT"
  | "..." => "TOKEN_ELLIPSIS"
  | "," => "TOKEN_COMMA"
  | "@" => "TOKEN_AT"
  | "?" => "TOKEN_QUESTION"
  | "=" => "TOKEN_ASSIGN"
  | "+" => "TOKEN_ADD"
  | "-" => "TOKEN_SUB"
  | "*" => "TOKEN_MUL"
  | "/" => "TOKEN_DIV"
  | "++" => "TOKEN_CONCAT"
  | "//" => "TOKEN_UPDATE"
  | "!" => "TOKEN_INVERT"
  | "==" => "TOKEN_EQUAL"
  | "!=" => "TOKEN_NOT_EQUAL"
  | ">" => "TOKEN_MORE"
  | ">=" => "TOKEN_MORE_OR_EQ"
  | "<" => "TOKEN_LESS"
  | "<=" => "TOKEN_LESS_OR_EQ"
  | "||" => "TOKEN_OR_OR"
  | "&&" => "TOKEN_AND_AND"
  | "->" => "TOKEN_IMPLICATION"
  | "|>" => "TOKEN_PIPE_RIGHT"
  | "<|" => "TOKEN_PIPE_LEFT"
  | kw => "TOKEN_" ++ kw.toUpper

def wanted (ks : List String) : String :=
  ", wanted any of [" ++ String.intercalate ", " (ks.map tkName) ++ "]"

def spanText (a b : Nat) : String := toString a ++ ".." ++ toString b

def atomKeys : List String := ["(", "rec", "{", "[", "#str", "#id"]

def unexpected (k : String) (a b : Nat) (ks : List String) : P Unit :=
  note ("unexpected " ++ tkName k ++ " at " ++ spanText a b ++ wanted ks)

/-- Recover an erroneous atom as one error token, not as an identifier use. -/
def badAtom (ks : List String) : P Node := do
  let k ← peek
  let t ← pop
  if k == "#eof" then eofError else unexpected k t.start t.stop ks
  return leaf .group t

def nextMatch (keys : Array String) (ks : List String) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if ks.contains (keys[i]?.getD "#eof") then i else nextMatch keys ks n (i+1)

/-- Resynchronize at the first wanted terminal. Skipped input is reported as
    one contiguous byte range. Not finding a terminal also records the EOF. -/
def syncTo (ks : List String) : P Bool := do
  let k ← peek
  if ks.contains k then return true
  if k != "#eof" then
    let s ← get
    let t ← here
    let j := nextMatch s.keys ks (s.toks.size - s.pos) s.pos
    set {s with pos := j}
    unexpected k t.start (← lastEnd) ks
  if (← peek) == "#eof" then
    note ("unexpected end of file" ++ wanted ks)
    return false
  return true

def need (k : String) : P Unit := do
  if ← syncTo [k] then let _ ← pop

def closeDelim (k : String) : P Unit := do
  if (← peek) == "#eof" then eofError else need k

def idKey (k : String) : Bool := k == "#id" || k == "or"

def attrKey (k : String) : Bool := idKey k || k == "#str" || k == "${"

def ifToken (k : String) : P Bool := do
  if (← peek) != k then return false
  let _ ← pop
  return true

/-- Drive a token-consuming production with a token-count bound. The
    stationary-cursor check also protects callers in recovery paths. -/
def collectLoop (keep : P Bool) (item : P Node) : Nat → List Node → P (List Node)
  | 0, acc => pure acc.reverse
  | n+1, acc => do
    if !(← keep) then return acc.reverse
    let p := (← get).pos
    let x ← item
    if (← get).pos == p then return (x :: acc).reverse
    collectLoop keep item n (x :: acc)

def collect (keep : P Bool) (item : P Node) : P (List Node) := do
  collectLoop keep item (← remaining) []

end Dead.ParseBase

