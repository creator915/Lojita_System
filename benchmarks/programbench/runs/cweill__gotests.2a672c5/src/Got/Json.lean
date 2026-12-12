import Std.Data.HashMap.Basic
namespace Got.Json

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexByte (n : Nat) : String :=
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

private def shortEscape : Char → Option String
  | '\\' => some "\\\\"
  | '"' => some "\\\""
  | '\x08' => some "\\b"
  | '\x0c' => some "\\f"
  | '\n' => some "\\n"
  | '\r' => some "\\r"
  | '\t' => some "\\t"
  | _ => none

/-- Encode a string with the default HTML escaping of Go's json.Marshal. -/
def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if let some esc := shortEscape c then
      out := out ++ esc
    else if c.toNat < 32 || c == '<' || c == '>' || c == '&' then
      out := out ++ "\\u00" ++ hexByte c.toNat
    else if c.toNat == 0x2028 || c.toNat == 0x2029 then
      out := out ++ "\\u20" ++ hexByte (c.toNat % 256)
    else
      out := out.push c
  return out.push '"'

-- The Go scanner quotes the offending byte, not the whole Unicode scalar.
private def showByte (c : Char) : String := Id.run do
  if c == '\'' then return "\\'"
  if c == '"' then return "\""
  if c == '\x07' then return "\\a"
  if c == '\x0b' then return "\\v"
  if let some esc := shortEscape c then return esc
  if c.toNat < 32 || c.toNat == 127 then return "\\x" ++ hexByte c.toNat
  let b := (String.singleton c).toUTF8[0]!
  return String.singleton (Char.ofNat b.toNat)

private def invalid (c : Char) (context : String) : String :=
  "invalid character '" ++ showByte c ++ "' " ++ context

private def eof := "unexpected end of JSON input"

-- At EOF Go feeds a final space to incomplete escapes, numbers and literals.
private def peek (a : Array Char) (i : Nat) : Char := a[i]?.getD ' '

private def skipWhile (p : Char → Bool) (a : Array Char) (i : Nat) : Nat := Id.run do
  for j in [i:a.size] do
    if !p (peek a j) then return j
  return a.size

private def spaces := skipWhile (fun c => c == ' ' || c == '\t' || c == '\r' || c == '\n')

private def codeUnit (a : Array Char) (i : Nat) : Except String Nat := do
  let mut n := 0
  for j in [i:i+4] do
    let c := peek a j
    n := n * 16
    if c.isDigit then n := n + (c.toNat - 48)
    else if 'A' ≤ c && c ≤ 'F' then n := n + (c.toNat - 55)
    else if 'a' ≤ c && c ≤ 'f' then n := n + (c.toNat - 87)
    else throw (invalid c "in \\u hexadecimal character escape")
  return n

private def escape (a : Array Char) (i : Nat) : Except String (Char × Nat) := do
  match peek a i with
  | 'u' =>
    let hi ← codeUnit a (i + 1)
    if 0xd800 ≤ hi && hi ≤ 0xdbff && peek a (i+5) == '\\' && peek a (i+6) == 'u' then
      let lo ← codeUnit a (i+7)
      if 0xdc00 ≤ lo && lo ≤ 0xdfff then
        return (Char.ofNat (0x10000 + (hi - 0xd800) * 1024 + (lo - 0xdc00)), i+11)
    if 0xd800 ≤ hi && hi ≤ 0xdfff then return ('�', i+5)
    return (Char.ofNat hi, i+5)
  | 'b' => return ('\x08', i+1)
  | 'f' => return ('\x0c', i+1)
  | 'r' => return ('\r', i+1)
  | 'n' => return ('\n', i+1)
  | 't' => return ('\t', i+1)
  | c =>
    if c == '"' || c == '\\' || c == '/' then return (c, i+1)
    throw (invalid c "in string escape code")

private def readString (a : Array Char) (start : Nat) : Except String (String × Nat) := do
  let mut s := ""
  let mut i := start + 1
  for _ in [start+1:a.size] do
    if i ≥ a.size then break
    let c := peek a i
    if c == '"' then return (s, i+1)
    if c.toNat < 32 then throw (invalid c "in string literal")
    if c == '\\' then
      let (ch, stop) ← escape a (i+1)
      s := s.push ch
      i := stop
    else
      s := s.push c
      i := i+1
  throw eof

private def literal (a : Array Char) (start : Nat) (word : String) : Except String Nat := do
  let mut i := start
  for c in word.toList do
    if peek a i != c then
      throw (invalid (peek a i) ("in literal " ++ word ++ " (expecting '" ++ String.singleton c ++ "')"))
    i := i+1
  return i

-- A map's interface{} numbers must fit in float64 even though we keep the
-- original spelling. Only the first 309 significant digits can affect overflow.
private def overflows (a : Array Char) (first point stop : Nat) (shift : Int) : Bool := Id.run do
  let mut places := Int.ofNat (point - first) + shift
  if places < 309 then return false
  let mut mantissa := 0
  let mut count := 0
  for i in [first:stop] do
    let c := peek a i
    if c == '.' then continue
    if count == 0 && c == '0' then
      places := places - 1
    else
      mantissa := mantissa * 10 + (c.toNat - 48)
      count := count + 1
      if count == 309 then break
  if count == 0 || places < 309 then return false
  if places > 309 then return true
  -- Midpoint between the largest finite double and 2^1024.
  return decide (mantissa * 10^(309-count) ≥ (2^1024 - 2^970 : Nat))

private def readNumber (a : Array Char) (start : Nat) : Except String (Nat × Bool) := do
  let first := if peek a start == '-' then start+1 else start
  if !(peek a first).isDigit then throw (invalid (peek a first) "in numeric literal")
  let point := if peek a first == '0' then first+1 else skipWhile Char.isDigit a first
  let mut i := point
  if peek a i == '.' then
    i := i+1
    if !(peek a i).isDigit then throw (invalid (peek a i) "after decimal point in numeric literal")
    i := skipWhile Char.isDigit a i
  let stop := i
  let mut shift : Int := 0
  if peek a i == 'e' || peek a i == 'E' then
    i := i+1
    let neg := peek a i == '-'
    if neg || peek a i == '+' then i := i+1
    if !(peek a i).isDigit then throw (invalid (peek a i) "in exponent of numeric literal")
    let mut n := 0
    for j in [i:a.size] do
      let c := peek a j
      if !c.isDigit then break
      if n < a.size + 309 then n := n * 10 + (c.toNat - 48)
      i := j+1
    shift := if neg then -Int.ofNat n else Int.ofNat n
  return (i, overflows a first point stop shift)

private def typeError (first : Char) : String :=
  let kind := match first with
    | '[' => "array"
    | '"' => "string"
    | 't' | 'f' => "bool"
    | _ => "number"
  "json: cannot unmarshal " ++ kind ++ " into Go value of type map[string]interface {}"

private inductive Phase where
  | key
  | value
  | separator

private def slice (a : Array Char) (start stop : Nat) : String :=
  String.ofList (a.extract start stop).toList

/-- Decode template parameters. Null means no entries. Preserve first key order
    with last value winning; retain the exact JSON text of non-string values. -/
def parseObject (s : String) : Except String (List (String × String)) := do
  let a := s.toList.toArray
  let mut i := spaces a 0
  let root := peek a i
  let mut stack : Array Char := #[]
  let mut phase := Phase.value
  let mut key := ""
  let mut start := 0
  let mut keys : List String := []
  let mut fields : Std.HashMap String String := {}
  let mut overflow : Option String := none
  -- Each step consumes at least one character. Store expected closing
  -- delimiters explicitly so deeply nested values need no recursive calls.
  for _ in [:a.size] do
    i := spaces a i
    if i == a.size then throw eof
    let c := peek a i
    let mut decoded : Option String := none
    match phase with
    | .key =>
      if c != '"' then throw (invalid c "looking for beginning of object key string")
      let (k, stop) ← readString a i
      if stack.size == 1 then key := k
      i := spaces a stop
      if i == a.size then throw eof
      if peek a i != ':' then throw (invalid (peek a i) "after object key")
      i := i+1
      phase := .value
      continue
    | .value =>
      if stack.size == 1 then start := i
      if c == '{' || c == '[' then
        if stack.size ≥ 10000 then throw (invalid c "exceeded max depth")
        let closing := if c == '{' then '}' else ']'
        i := spaces a (i+1)
        if peek a i != closing then
          stack := stack.push closing
          phase := if c == '{' then .key else .value
          continue
        i := i+1
      else if c == '"' then
        let (str, stop) ← readString a i
        decoded := some str
        i := stop
      else if c == 't' then i ← literal a i "true"
      else if c == 'f' then i ← literal a i "false"
      else if c == 'n' then i ← literal a i "null"
      else if c == '-' || c.isDigit then
        let (stop, large) ← readNumber a i
        if large && overflow.isNone then overflow := some (slice a i stop)
        i := stop
      else throw (invalid c "looking for beginning of value")
    | .separator =>
      let some closing := stack.back? | throw eof
      if c == ',' then
        i := i+1
        phase := if closing == '}' then .key else .value
        continue
      if c != closing then
        throw (invalid c (if closing == '}' then "after object key:value pair" else "after array element"))
      stack := stack.pop
      i := i+1
    -- A scalar, empty container, or matching close has completed a value.
    if stack.isEmpty then
      i := spaces a i
      if i < a.size then throw (invalid (peek a i) "after top-level value")
      -- Go checks the entire syntax before reporting unmarshal errors.
      if root == 'n' then return []
      if root != '{' then throw (typeError root)
      if let some n := overflow then
        throw ("json: cannot unmarshal number " ++ n ++ " into Go value of type float64")
      return keys.reverse.map fun k => (k, fields.getD k "")
    if stack.size == 1 && root == '{' then
      if !fields.contains key then keys := key :: keys
      let v := match decoded with
        | some str => str
        | none => slice a start i
      fields := fields.insert key v
    phase := .separator
  throw eof

end Got.Json
