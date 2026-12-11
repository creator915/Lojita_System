import Eth.Types
namespace Eth.Json

open Eth.Types (R nybble)

structure Pos where
  line : Nat := 1
  column : Nat := 0
  deriving Inhabited

structure Cursor where
  rest : List Char
  pos : Pos
  budget : Nat
  deriving Inhabited

/-- A byte cursor keeps offsets and syntax errors precise even in files with ill-formed UTF-8. -/
def startBytes (bs : Eth.Types.Bytes) : Cursor := ⟨bs.map (fun b => Char.ofNat b.toNat), {}, bs.length⟩
def start (s : String) : Cursor := startBytes s.toUTF8.data.toList

def advance (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.line+1, 0⟩ else ⟨p.line, p.column+1⟩

def uncons (c : Cursor) : Option (Char × Cursor) :=
  match c.rest with
  | [] => none
  | h :: t => some (h, ⟨t, advance c.pos h, c.budget-1⟩)

def look (c : Cursor) : Option Char := c.rest.head?

def lookPos (c : Cursor) : Pos :=
  match look c with
  | none => c.pos
  | some h => if h.toNat > 127 then ⟨c.pos.line, c.pos.column+1⟩ else advance c.pos h

def located (p : Pos) (msg : String) : String :=
  msg ++ " at line " ++ toString p.line ++ " column " ++ toString p.column

def failAt {α : Type} (p : Pos) (msg : String) : R α := .error (located p msg)

def ws (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def skipAux : Nat → Cursor → Cursor
  | 0, s => s
  | n+1, s =>
    match uncons s with
    | some (c, t) => if ws c then skipAux n t else s
    | none => s

def skip (s : Cursor) : Cursor := skipAux s.budget s

-- Numerical values are retained in display form. The ABI never uses a JSON number
-- as an integer type width; this retains integer/float distinctions for diagnostics.
inductive Value where
  | null
  | bool (b : Bool)
  | integer (s : String)
  | real (s : String)
  | str (s : String)
  | seq (xs : List Value)
  | obj (xs : List (String × Value))
  deriving Inhabited

def debugChar (c : Char) : String :=
  if c == '\\' then "\\\\" else if c == '"' then "\\\"" else
  if c == '\n' then "\\n" else if c == '\t' then "\\t" else if c == '\r' then "\\r" else
  if c == Char.ofNat 0 then "\\0" else if c.toNat < 32 || c.toNat == 127 then
    let n := c.toNat
    let ds := if n < 16 then [Eth.Types.hexDigit n]
      else [Eth.Types.hexDigit (n/16), Eth.Types.hexDigit (n%16)]
    "\\u{" ++ String.ofList ds ++ "}"
  else String.singleton c

def quoted (s : String) : String :=
  "\"" ++ String.join (s.toList.map debugChar) ++ "\""

def Value.unexpected : Value → String
  | .null => "null"
  | .bool b => "boolean `" ++ toString b ++ "`"
  | .integer s => "integer `" ++ s ++ "`"
  | .real s => "floating point `" ++ s ++ "`"
  | .str s => "string " ++ quoted s
  | .seq _ => "sequence"
  | .obj _ => "map"

def invalid (v : Value) (want : String) : String :=
  "invalid type: " ++ v.unexpected ++ ", expected " ++ want

abbrev Read (α : Type) := Cursor → R (α × Cursor)

def hex4 : Nat → Nat → Read Nat
  | 0, k, s => return (k, s)
  | n+1, k, s =>
    match uncons s with
    | none => failAt s.pos "EOF while parsing a string"
    | some (c, t) =>
      match nybble c with
      | none => failAt (lookPos s) "invalid escape"
      | some d => hex4 n (k*16+d) t

def unicodeEscape (s : Cursor) : R (Char × Cursor) := do
  let (u, t) ← hex4 4 0 s
  if u < 0xd800 || 0xdfff < u then return (Char.ofNat u, t)
  if u >= 0xdc00 then failAt t.pos "lone leading surrogate in hex escape"
  let some ('\\', t') := uncons t | failAt (lookPos t) "unexpected end of hex escape"
  let some ('u', t'') := uncons t' | failAt (lookPos t') "unexpected end of hex escape"
  let (v, e) ← hex4 4 0 t''
  if v < 0xdc00 || v > 0xdfff then failAt e.pos "lone leading surrogate in hex escape"
  return (Char.ofNat (65536+(u-0xd800)*1024+(v-0xdc00)), e)

def escape : Read Char := fun s =>
  match uncons s with
  | none => failAt s.pos "EOF while parsing a string"
  | some (c, t) =>
    match c with
    | '\\' | '"' | '/' => return (c, t)
    | 'n' => return ('\n', t)
    | 'r' => return ('\r', t)
    | 't' => return ('\t', t)
    | 'b' => return (Char.ofNat 8, t)
    | 'f' => return (Char.ofNat 12, t)
    | 'u' => unicodeEscape t
    | _ => failAt (lookPos s) "invalid escape"

def stringAux : Nat → List UInt8 → Read String
  | 0, _, s => failAt s.pos "EOF while parsing a string"
  | n+1, acc, s => do
    match uncons s with
    | none => failAt s.pos "EOF while parsing a string"
    | some ('"', t) =>
      if let some str := String.fromUTF8? acc.reverse.toByteArray then return (str, t)
      else failAt t.pos "invalid unicode code point"
    | some ('\\', t) =>
      let (c, e) ← escape t
      stringAux n (((String.singleton c).toUTF8.data.toList).reverse ++ acc) e
    | some (c, t) =>
      if c.toNat < 32 then
        failAt t.pos "control character (\\u0000-\\u001F) found while parsing a string"
      else stringAux n (UInt8.ofNat c.toNat :: acc) t

-- The opening quote has already been consumed.
def readString (s : Cursor) := stringAux (s.budget+1) [] s

def ident : List Char → Cursor → R Cursor
  | [], s => return s
  | c :: cs, s =>
    match uncons s with
    | none => failAt s.pos "EOF while parsing a value"
    | some (h, t) => if h == c then ident cs t else failAt (lookPos s) "expected ident"

def digit (c : Char) : Bool := c >= '0' && c <= '9'

def digits : Nat → List Char → Read (List Char)
  | 0, a, s => return (a.reverse, s)
  | k+1, a, s =>
    match uncons s with
    | some (c, t) => if digit c then digits k (c :: a) t else return (a.reverse, s)
    | none => return (a.reverse, s)

def unsigned : Read (List Char) := fun s =>
  match uncons s with
  | none => failAt s.pos "EOF while parsing a value"
  | some ('0', t) =>
    if (look t).any digit then failAt (lookPos t) "invalid number" else return (['0'], t)
  | some (c, t) => if digit c then digits t.budget [c] t else failAt (lookPos s) "invalid number"

def someDigits : Read (List Char) := fun s =>
  match uncons s with
  | none => failAt s.pos "EOF while parsing a value"
  | some (c, t) => if digit c then digits t.budget [c] t else failAt (lookPos s) "invalid number"

def optionalSign (s : Cursor) : Bool × Cursor :=
  match uncons s with
  | some ('-', t) => (true, t)
  | some ('+', t) => (false, t)
  | _ => (false, s)

def readFraction : Read (List Char) := fun s =>
  match uncons s with
  | some ('.', t) => someDigits t
  | _ => return ([], s)

def readExponent : Read (Option Int) := fun s => do
  match uncons s with
  | some (c, t) =>
    if c != 'e' && c != 'E' then return (none, s)
    let (neg, v) := optionalSign t
    let (ds, w) ← someDigits v
    let n := ds.foldl (fun k d => min 1000000 (k*10 + (d.toNat - 48))) 0
    return (some (if neg then -(Int.ofNat n) else Int.ofNat n), w)
  | none => return (none, s)

def zeros (n : Nat) := String.ofList (List.replicate n '0')

-- Normalize decimal notation for small numbers without converting through a
-- machine integer or imposing a length bound on the JSON token.
def displayReal (whole frac : List Char) (e : Int) (neg : Bool) : Option String := Id.run do
  let ds := whole ++ frac
  let sig := ds.dropWhile (· == '0')
  let sign := if neg then "-" else ""
  if sig.isEmpty then return some (sign ++ "0.0")
  let k := Int.ofNat whole.length + e - Int.ofNat (ds.length-sig.length)
  if k > 309 then return none
  if k < -323 then return some (sign ++ "0.0")
  let ds := (sig.reverse.dropWhile (· == '0')).reverse
  if k ≤ 0 then return some (sign ++ "0." ++ zeros (-k).toNat ++ String.ofList ds)
  let i := k.toNat
  if ds.length <= i then
    return some (sign ++ String.ofList ds ++ zeros (i-ds.length) ++ ".0")
  return some (sign ++ String.ofList (ds.take i) ++ "." ++ String.ofList (ds.drop i))

def readNumber : Read Value := fun s => do
  let (neg, t) := optionalSign s
  let (ints, u) ← unsigned t
  let (frac, v) ← readFraction u
  let (exp, w) ← readExponent v
  let lim := if neg then "9223372036854775808" else "18446744073709551615"
  let m := String.ofList ints
  if frac.isEmpty && exp.isNone && !(neg && m == "0") &&
      (ints.length < lim.length || (ints.length == lim.length && m <= lim)) then
    return (.integer ((if neg then "-" else "") ++ m), w)
  let some f := displayReal ints frac (exp.getD 0) neg | failAt (lookPos w) "number out of range"
  return (.real f, w)

def scalar : Read Value := fun s => do
  match uncons s with
  | none => failAt s.pos "EOF while parsing a value"
  | some ('"', t) =>
    let (v, e) ← readString t
    return (.str v, e)
  | some ('n', t) => return (.null, ← ident ['u','l','l'] t)
  | some ('t', t) => return (.bool true, ← ident ['r','u','e'] t)
  | some ('f', t) => return (.bool false, ← ident ['a','l','s','e'] t)
  | some (c, _) =>
    if c == '-' || digit c then readNumber s else failAt (lookPos s) "expected value"

def valueEnd (v : Value) (e : Cursor) : Pos :=
  match v with
  | .integer _ | .real _ => lookPos e
  | _ => e.pos

def arrayLoop {σ : Type} (step : σ → Read σ) : Nat → σ → Read σ
  | 0, _, s => failAt s.pos "EOF while parsing a list"
  | n+1, a, s => do
    let (acc, e) ← step a s
    let u := skip e
    match uncons u with
    | some (']', t) => return (acc, t)
    | some (',', t) =>
      let v := skip t
      match look v with
      | some ']' => failAt (lookPos v) "trailing comma"
      | none => failAt v.pos "EOF while parsing a value"
      | _ => arrayLoop step n acc v
    | some _ => failAt (lookPos u) "expected `,` or `]`"
    | none => failAt u.pos "EOF while parsing a list"

def arrayFold {σ : Type} (step : σ → Read σ) (init : σ) : Read σ := fun s =>
  let u := skip s
  match uncons u with
  | some (']', t) => return (init, t)
  | none => failAt u.pos "EOF while parsing a list"
  | _ => arrayLoop step (u.budget+1) init u

def arrayOf {α : Type} (read : Read α) : Read (List α) := fun s => do
  let (rev, t) ← arrayFold (fun acc u => do
    let (v, e) ← read u
    return (v :: acc, e)) [] s
  return (rev.reverse, t)

def objectLoop {σ : Type} (step : σ → String → Read σ) : Nat → σ → Read σ
  | 0, _, s => failAt s.pos "EOF while parsing an object"
  | n+1, a, s => do
    let some ('"', t) := uncons s | failAt (lookPos s) "key must be a string"
    let (k, e) ← readString t
    let u := skip e
    let some (':', v) := uncons u |
      if u.rest.isEmpty then failAt u.pos "EOF while parsing an object" else failAt (lookPos u) "expected `:`"
    let (acc, z) ← step a k v
    let z := skip z
    match uncons z with
    | some ('}', w) => return (acc, w)
    | some (',', w) =>
      let w := skip w
      match look w with
      | some '}' => failAt (lookPos w) "trailing comma"
      | none => failAt w.pos "EOF while parsing a value"
      | _ => objectLoop step n acc w
    | some _ => failAt (lookPos z) "expected `,` or `}`"
    | none => failAt z.pos "EOF while parsing an object"

def objectFold {σ : Type} (step : σ → String → Read σ) (init : σ) : Read σ := fun s =>
  let u := skip s
  match uncons u with
  | some ('}', t) => return (init, t)
  | none => failAt u.pos "EOF while parsing an object"
  | _ => objectLoop step (u.budget+1) init u

-- A JSON nesting allowance, independent of the number of members in an object or list.
def value : Nat → Read Value
  | 0, s =>
    let u := skip s
    if look u == some '[' || look u == some '{' then failAt (lookPos u) "recursion limit exceeded"
    else scalar u
  | n+1, s => do
    let u := skip s
    match uncons u with
    | some ('[', t) =>
      let (xs, e) ← arrayOf (value n) t
      return (.seq xs, e)
    | some ('{', t) =>
      let (xs, e) ← objectFold (fun a k v => do
        let (x, z) ← value n v
        return ((k,x) :: a,z)) [] t
      return (.obj xs.reverse, e)
    | _ => scalar u

-- Rejecting an unexpected compound value does not deserialize its contents.
-- The reader observes the next non-whitespace byte when ending the container.
def reject {α : Type} (s : Cursor) (expected : String) : R α := do
  let u := skip s
  match uncons u with
  | some ('{', t) => failAt (lookPos (skip t)) (invalid (.obj []) expected)
  | some ('[', t) => failAt (lookPos (skip t)) (invalid (.seq []) expected)
  | _ =>
    let (v, e) ← scalar u
    failAt (valueEnd v e) (invalid v expected)

end Eth.Json
