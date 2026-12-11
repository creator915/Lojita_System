import Std.Data.HashMap.Basic
namespace Nom.Maps

-- Keep first-seen key order for parsing. A repeated key changes its value, not
-- its position. In particular we never rely on hash-table iteration order.
private structure Table where
  vals : Std.HashMap String String := {}
  keysRev : List String := []

private def Table.put (t : Table) (k v : String) : Table :=
  { keysRev := if t.vals.contains k then t.keysRev else k :: t.keysRev
    vals := t.vals.insert k v }

private def Table.pairs (t : Table) : List (String × String) :=
  t.keysRev.foldl (fun acc k =>
    match t.vals[k]? with
    | some v => (k, v) :: acc
    | none => acc) []

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def appendEscaped (s : String) (c : Char) : String :=
  if c == '"' then s ++ "\\\""
  else if c == '\\' then s ++ "\\\\"
  else if c == '\n' then s ++ "\\n"
  else if c == '\r' then s ++ "\\r"
  else if c == '\t' then s ++ "\\t"
  else if c.toNat == 8 then s ++ "\\b"
  else if c.toNat == 12 then s ++ "\\f"
  else if c.toNat < 32 then
    ((s ++ "\\u00").push (hexChar (c.toNat / 16))).push (hexChar (c.toNat % 16))
  else s.push c

private def quoted (s : String) : String :=
  (s.toList.foldl appendEscaped "\"").push '"'

/-- A JSON string-to-string object, sorted by decoded keys, without a final newline. -/
def encode (pairs : List (String × String)) : String :=
  let t := pairs.foldl (fun (acc : Table) kv => acc.put kv.1 kv.2) {}
  match t.pairs.mergeSort (fun a b => decide (a.1 ≤ b.1)) with
  | [] => "{}"
  | xs =>
    let lines := xs.map (fun (k, v) => "  " ++ quoted k ++ ": " ++ quoted v)
    "{\n" ++ String.intercalate ",\n" lines ++ "\n}"

-- Locations are 1-based lines and byte counts since the last LF. There is a
-- distinction between the cursor (just before a token) and an offending byte.
private structure Loc where
  line : Nat := 1
  col : Nat := 0

private def Loc.step (p : Loc) (c : Char) : Loc :=
  if c == '\n' then ⟨p.line + 1, 0⟩ else ⟨p.line, p.col + c.utf8Size⟩

private def Loc.peek (p : Loc) (c : Char) : Loc :=
  if c == '\n' then ⟨p.line + 1, 0⟩ else ⟨p.line, p.col + 1⟩

private def atLoc (msg : String) (p : Loc) : String :=
  msg ++ " at line " ++ toString p.line ++ " column " ++ toString p.col

private def wrongType (what expected : String) (p : Loc) : String :=
  atLoc ("invalid type: " ++ what ++ ", expected " ++ expected) p

private def jsonSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def hexValue (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else none

private inductive StrMode where
  | plain
  | escape
  | hex (left acc : Nat) (high : Option Nat)
  | needSlash (high : Nat)
  | needU (high : Nat)

private inductive StrStep where
  | more (mode : StrMode) (out : String)
  | close

-- Decode one scalar of string source (or one ASCII escape byte). UTF-16
-- surrogate halves in escapes must occur as a pair; raw controls are illegal.
private def stringStep (mode : StrMode) (s : String) (c : Char) : Except String StrStep :=
  match mode with
  | .plain =>
    if c == '"' then .ok .close
    else if c == '\\' then .ok (.more .escape s)
    else if c.toNat < 32 then
      .error "control character (\\u0000-\\u001F) found while parsing a string"
    else .ok (.more .plain (s.push c))
  | .escape =>
    let esc : Option Char :=
      match c with
      | '"' => some '"'
      | '\\' => some '\\'
      | '/' => some '/'
      | 'b' => some (Char.ofNat 8)
      | 'f' => some (Char.ofNat 12)
      | 'n' => some '\n'
      | 'r' => some '\r'
      | 't' => some '\t'
      | _ => none
    match esc with
    | some d => .ok (.more .plain (s.push d))
    | none => if c == 'u' then .ok (.more (.hex 4 0 none) s) else .error "invalid escape"
  | .needSlash hi =>
    if c == '\\' then .ok (.more (.needU hi) s) else .error "unexpected end of hex escape"
  | .needU hi =>
    if c == 'u' then .ok (.more (.hex 4 0 (some hi)) s) else .error "unexpected end of hex escape"
  | .hex left acc high =>
    match hexValue c with
    | none => .error "invalid escape"
    | some n =>
      let v := 16 * acc + n
      if left > 1 then .ok (.more (.hex (left - 1) v high) s)
      else
        match high with
        | some hi =>
          if 0xDC00 ≤ v && v < 0xE000 then
            let cp := 0x10000 + (hi - 0xD800) * 1024 + (v - 0xDC00)
            .ok (.more .plain (s.push (Char.ofNat cp)))
          else .error "lone leading surrogate in hex escape"
        | none =>
          if 0xD800 ≤ v && v < 0xDC00 then .ok (.more (.needSlash v) s)
          else if 0xDC00 ≤ v && v < 0xE000 then .error "lone leading surrogate in hex escape"
          else .ok (.more .plain (s.push (Char.ofNat v)))

private def ticks (s : String) : String := "`" ++ s ++ "`"

-- Numbers are never accepted map values. To diagnose them we still have to
-- recognize the JSON number grammar and distinguish signed/unsigned integers
-- from binary64 (including -0). Do not convert a number to a filename.
private def digit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48) else none

private def takeDigits {α : Type} (add : α → Nat → α)
    (cs : List Char) (p : Loc) (acc : α) : α × List Char × Loc :=
  match cs with
  | [] => (acc, [], p)
  | c :: rest =>
    match digit c with
    | none => (acc, cs, p)
    | some n => takeDigits add rest (p.step c) (add acc n)

private def digits1 {α : Type} (add : α → Nat → α)
    (cs : List Char) (p : Loc) (acc : α) : Except String (α × List Char × Loc) :=
  match cs with
  | [] => .error (atLoc "EOF while parsing a value" p)
  | c :: rest =>
    match digit c with
    | none => .error (atLoc "invalid number" (p.peek c))
    | some n => .ok (takeDigits add rest (p.step c) (add acc n))

private structure Digits where
  coeff : Nat := 0
  seen : Nat := 0
  kept : Nat := 0
  dropped : Nat := 0
  sticky : Bool := false

private def Digits.add (d : Digits) (n : Nat) : Digits :=
  if d.kept == 0 && n == 0 then { d with seen := d.seen + 1 }
  -- Even the smallest binary64 midpoints have fewer than 800 significant
  -- decimal digits. Beyond that prefix only a nonzero sticky tail matters.
  else if d.kept < 800 then
    { d with seen := d.seen + 1, kept := d.kept + 1, coeff := 10 * d.coeff + n }
  else { d with seen := d.seen + 1, dropped := d.dropped + 1, sticky := d.sticky || n != 0 }

private def roundEven (num den : Nat) : Nat :=
  let q := num / den
  let r := (num % den) * 2
  if r > den || (r == den && q % 2 == 1) then q + 1 else q

-- Find the shortest decimal mantissa inside the binary64 rounding interval.
-- All four arguments have the same denominator, so the tests are integral.
private def shortest (fuel lo mid hi den : Nat) (closed : Bool) (scale : Int) : Nat × Int :=
  let q := roundEven mid den
  let inside (k : Nat) :=
    let x := k * den
    if closed then decide (lo ≤ x ∧ x ≤ hi) else decide (lo < x ∧ x < hi)
  if inside q then (q, scale)
  else if inside (q + 1) then (q + 1, scale)
  else if inside (q - 1) then (q - 1, scale)
  else match fuel with
    | 0 => (q, scale)
    | n + 1 => shortest n (10 * lo) (10 * mid) (10 * hi) den closed (scale - 1)

private def zeroes (n : Nat) : String := String.ofList (List.replicate n '0')

private def decimalText (q : Nat) (scale : Int) : String :=
  let raw := (toString q).toList
  let ds := (raw.reverse.dropWhile (· == '0')).reverse
  let e := scale + Int.ofNat raw.length - 1
  if e < -5 || 15 < e then
    let lead := String.ofList (ds.take 1)
    let tail := String.ofList (ds.drop 1)
    lead ++ (if tail.isEmpty then "" else "." ++ tail) ++ "e" ++ toString e
  else if e < 0 then "0." ++ zeroes ((-e - 1).toNat) ++ String.ofList ds
  else
    let k := e.toNat + 1
    if k ≥ ds.length then String.ofList ds ++ zeroes (k - ds.length) ++ ".0"
    else String.ofList (ds.take k) ++ "." ++ String.ofList (ds.drop k)

private def binText (m : Nat) (e : Int) : String :=
  if m == 0 then "0.0" else
  let f := 2 ^ (e - 2).toNat
  let d := 2 ^ (2 - e).toNat
  let lo := (4 * m - (if m == 2 ^ 52 && e > -1074 then 1 else 2)) * f
  let mid := 4 * m * f
  let hi := (4 * m + 2) * f
  let k := Int.ofNat (toString mid).length - Int.ofNat (toString d).length
  let ord := if mid * 10 ^ (-k).toNat < d * 10 ^ k.toNat then k - 1 else k
  let mult := 10 ^ (-ord).toNat
  let (q, s) := shortest 16 (lo * mult) (mid * mult) (hi * mult) (d * 10 ^ ord.toNat)
    (m % 2 == 0) ord
  decimalText q s

-- Round a decimal rational to nearest-even binary64. Check the order before
-- exponentiation, even if the input exponent has thousands of digits.
private def asFloatText (d : Digits) (scale : Int) : Option String :=
  if d.kept == 0 then some "0.0" else
  let ord := scale + Int.ofNat (d.kept + d.dropped) - 1
  if ord > 308 then none else if ord < -324 then some "0.0" else
  let coeff := if d.sticky then 10 * d.coeff + 1 else d.coeff
  let sc := scale + Int.ofNat d.dropped - (if d.sticky then 1 else 0)
  let n := coeff * 10 ^ sc.toNat
  let den := 10 ^ (-sc).toNat
  let k := Int.ofNat n.log2 - Int.ofNat den.log2
  let k := if n * 2 ^ (-k).toNat < den * 2 ^ k.toNat then k - 1 else k
  let e := max (-1074 : Int) (k - 52)
  let m := roundEven (n * 2 ^ (-e).toNat) (den * 2 ^ e.toNat)
  let (m, e) := if m == 2 ^ 53 then (m / 2, e + 1) else (m, e)
  if e > 971 then none else some (binText m e)

private def numberInfo (negative : Bool) (cs : List Char) (p : Loc) :
    Except String (String × Loc) := do
  let (whole, cs, p) ←
    match cs with
    | '0' :: rest =>
      let p' := p.step '0'
      match rest with
      | c :: _ =>
        if (digit c).isSome then throw (atLoc "invalid number" (p'.peek c))
        else pure (({} : Digits).add 0, rest, p')
      | [] => pure (({} : Digits).add 0, [], p')
    | _ => digits1 Digits.add cs p {}
  let (d, cs, p) ←
    match cs with
    | '.' :: rest => digits1 Digits.add rest (p.step '.') whole
    | _ => pure (whole, cs, p)
  let frac := d.seen - whole.seen
  let hasExp := match cs with | c :: _ => c == 'e' || c == 'E' | [] => false
  let (exp, p) ←
    match cs with
    | c :: rest =>
      if hasExp then do
        let p' := p.step c
        let (negExp, rest, p') := match rest with
          | '+' :: ds => (false, ds, p'.step '+')
          | '-' :: ds => (true, ds, p'.step '-')
          | _ => (false, rest, p')
        let bound := d.seen + 2048
        let (n, _, p'') ← digits1 (fun a b => min bound (10 * a + b)) rest p' 0
        pure ((if negExp then -(Int.ofNat n) else Int.ofNat n), p'')
      else pure (0, p)
    | [] => pure (0, p)
  let sign := if negative then "-" else ""
  if frac == 0 && !hasExp && d.dropped == 0 &&
      (if negative then 0 < d.coeff && d.coeff ≤ 9223372036854775808
       else d.coeff ≤ 18446744073709551615) then
    return ("integer " ++ ticks (sign ++ toString d.coeff), p)
  match asFloatText d (exp - Int.ofNat frac) with
  | none => throw (atLoc "number out of range" p)
  | some f => return ("floating point " ++ ticks (sign ++ f), p)

private def debugHex (n : Nat) : String :=
  let ns := [n / 1048576, n / 65536 % 16, n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16]
  String.ofList ((ns.dropWhile (· == 0)).map hexChar)

-- Unexpected strings use a debug quotation, not a second JSON serialization.
private def debugQuote (s : String) : String :=
  let appendOne (acc : String) (c : Char) :=
    let n := c.toNat
    if n == 0 then acc ++ "\\0"
    else if c == '"' || c == '\\' || c == '\r' || c == '\n' || c == '\t' then
      appendEscaped acc c
    else if n < 32 || (127 ≤ n && n ≤ 160) || n == 173 ||
        (0x200b ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202e) || n == 0xfeff then
      acc ++ "\\u{" ++ debugHex n ++ "}"
    else acc.push c
  (s.toList.foldl appendOne "\"").push '"'

private def identError (want cs : List Char) (p : Loc) (descr expected : String) : String :=
  match want with
  | [] => wrongType descr expected p
  | a :: as =>
    match cs with
    | [] => atLoc "EOF while parsing a value" p
    | c :: rest => if a == c then identError as rest (p.step c) descr expected
                   else atLoc "expected ident" (p.peek c)

-- A scalar of the wrong type is consumed; for a sequence/map the opening
-- delimiter is enough to diagnose the type, and is not consumed.
private def otherValue (expected : String) (p : Loc) (c : Char) (rest : List Char) : String :=
  match c with
  | '[' => wrongType "sequence" expected p
  | '{' => wrongType "map" expected p
  | 't' => identError "rue".toList rest (p.step c) ("boolean " ++ ticks "true") expected
  | 'f' => identError "alse".toList rest (p.step c) ("boolean " ++ ticks "false") expected
  | 'n' => identError "ull".toList rest (p.step c) "null" expected
  | _ =>
    if c == '-' || (digit c).isSome then
      let r := if c == '-' then numberInfo true rest (p.step c)
               else numberInfo false (c :: rest) p
      match r with
      | .ok (what, pos) => wrongType what expected pos
      | .error msg => msg
    else atLoc "expected value" (p.peek c)

private inductive StringRole where
  | key
  | value (key : String)
  | top

private inductive Phase where
  | root
  | key (afterComma : Bool)
  | colon (key : String)
  | value (key : String)
  | reading (role : StringRole) (mode : StrMode) (out : String)
  | commaOrEnd
  | done

private def Phase.inString : Phase → Bool
  | .reading .. => true
  | _ => false

private def atEnd (ph : Phase) (p : Loc) (t : Table) : Except String (List (String × String)) :=
  match ph with
  | .done => .ok t.pairs
  | .root | .value _ | .key true => .error (atLoc "EOF while parsing a value" p)
  | .reading .. => .error (atLoc "EOF while parsing a string" p)
  | .key false | .colon _ | .commaOrEnd => .error (atLoc "EOF while parsing an object" p)

private def scan (cs : List Char) (p : Loc) (t : Table) (ph : Phase) :
    Except String (List (String × String)) :=
  match cs with
  | [] => atEnd ph p t
  | c :: rest =>
    let p' := p.step c
    if !ph.inString && jsonSpace c then scan rest p' t ph else
    match ph with
    | .root =>
      if c == '{' then scan rest p' t (.key false)
      else if c == '"' then scan rest p' t (.reading .top .plain "")
      else .error (otherValue "a map" p c rest)
    | .key afterComma =>
      if c == '"' then scan rest p' t (.reading .key .plain "")
      else if c == '}' then
        if afterComma then .error (atLoc "trailing comma" p')
        else scan rest p' t .done
      else .error (atLoc "key must be a string" (p.peek c))
    | .colon k =>
      if c == ':' then scan rest p' t (.value k)
      else .error (atLoc ("expected " ++ ticks ":") (p.peek c))
    | .value k =>
      if c == '"' then scan rest p' t (.reading (.value k) .plain "")
      else .error (otherValue "a string" p c rest)
    | .reading role mode out =>
      match stringStep mode out c with
      | .error msg => .error (atLoc msg (p.peek c))
      | .ok (.more mode' out') => scan rest p' t (.reading role mode' out')
      | .ok .close =>
        match role with
        | .key => scan rest p' t (.colon out)
        | .value k => scan rest p' (t.put k out) .commaOrEnd
        | .top => .error (wrongType ("string " ++ debugQuote out) "a map" p')
    | .commaOrEnd =>
      if c == ',' then scan rest p' t (.key true)
      else if c == '}' then scan rest p' t .done
      else .error (atLoc ("expected " ++ ticks "," ++ " or " ++ ticks "}") (p.peek c))
    | .done => .error (atLoc "trailing characters" (p.peek c))

/-- Parse a single JSON object of string keys and string values. The list
retains first-seen key order; on duplicates the last value wins. -/
def parse (s : String) : Except String (List (String × String)) :=
  scan s.toList {} {} .root

end Nom.Maps
