import Melody.Types
namespace Melody.Atoms
open Melody.Types

-- An atom's body does not include the terminating semicolon. Remember failed
-- prefix alternatives too, for diagnostics should that semicolon be absent.
private structure Body where
  found : Option (Fragment × Nat) := none
  diag : Option (Nat × List String) := none
  deriving Inhabited

private def found (f : Fragment) (j : Nat) : Body := { found := some (f, j) }

private def wanted (j : Nat) (what : String) : Body := { diag := some (j, [what]) }

private def further : Option (Nat × List String) → Option (Nat × List String) →
    Option (Nat × List String)
  | none, y => y
  | x, none => x
  | some (i, a), some (j, b) =>
    if i < j then some (j, b)
    else if j < i then some (i, a)
    else some (i, a ++ b)

private def orTry (x : Body) (y : Unit → Body) : Body :=
  if x.found.isSome then x
  else
    let z := y ()
    { z with diag := further x.diag z.diag }

private def inClass (neg : Bool) (inner : String) : Fragment :=
  { regex := (if neg then "[^" else "[") ++ inner ++ "]" }

private def rangeFrag (neg : Bool) (l r : Char) : Fragment :=
  inClass neg (String.ofList [l, '-', r])

-- The numeric and ASCII productions differ: a numeric endpoint consumes a
-- whole run of digits, though the printed character is just its first digit.
private def numericRange (s : Source) (i : Nat) (neg : Bool) : Body := Id.run do
  if !(peek s i).isDigit then return {}
  let t := skip s (span s Char.isDigit i)
  if !(starts s t "to") then return {}
  let j := skip s (t + 2)
  if !(peek s j).isDigit then return wanted j "amount"
  return found (rangeFrag neg (peek s i) (peek s j)) (span s Char.isDigit j)

private def asciiAt (s : Source) (i : Nat) : Bool := i < s.size && (peek s i).toNat < 128

private def asciiRange (s : Source) (i : Nat) (neg : Bool) : Body := Id.run do
  if !(asciiAt s i) then return {}
  let t := skip s (i + 1)
  if !(starts s t "to") then return {}
  let j := skip s (t + 2)
  if !(asciiAt s j) then return wanted j "ascii_range_end"
  return found (rangeFrag neg (peek s i) (peek s j)) (j+1)

private def ranges (s : Source) (i : Nat) (neg : Bool) : Body :=
  orTry (numericRange s i neg) (fun _ => asciiRange s i neg)

private def semError (msg : String) : Fragment :=
  { error := some msg, quantError := some msg }

private def categoryCode : String → String
  | "letter" => "L"
  | "cased_letter" => "L&"
  | "uppercase_letter" => "Lu"
  | "lowercase_letter" => "Ll"
  | "titlecase_letter" => "Lt"
  | "modifier_letter" => "Lm"
  | "other_letter" => "Lo"
  | "mark" => "M"
  | "non_spacing_mark" => "Mn"
  | "spacing_combining_mark" => "Mc"
  | "enclosing_mark" => "Me"
  | "number" => "N"
  | "decimal_digit_number" => "Nd"
  | "letter_number" => "Nl"
  | "other_number" => "No"
  | "punctuation" => "P"
  | "connector_punctuation" => "Pc"
  | "dash_punctuation" => "Pd"
  | "open_punctuation" => "Ps"
  | "close_punctuation" => "Pe"
  | "initial_punctuation" => "Pi"
  | "final_punctuation" => "Pf"
  | "other_punctuation" => "Po"
  | "symbol" => "S"
  | "math_symbol" => "Sm"
  | "currency_symbol" => "Sc"
  | "modifier_symbol" => "Sk"
  | "other_symbol" => "So"
  | "separator" => "Z"
  | "space_separator" => "Zs"
  | "line_separator" => "Zl"
  | "paragraph_separator" => "Zp"
  | "other" => "C"
  | "control" => "Cc"
  | "format" => "Cf"
  | "surrogate" => "Cs"
  | "private_use" => "Co"
  | "unassigned" => "Cn"
  | _ => ""

private def qualifiedSymbol (neg : Bool) (name : String) : Fragment :=
  match name.splitOn "::" with
  | "category" :: key :: [] =>
    let code := categoryCode key
    if code == "" then semError "usage of an unrecognized unicode category"
    else { regex := (if neg then "\\P{" else "\\p{") ++ code ++ "}" }
  | _ :: [] => semError "usage of an unrecognized symbol"
  | "category" :: _ => semError "usage of an unrecognized unicode category"
  | _ => semError "usage of an unrecognized symbol namespace"

private def symbolFrag (neg : Bool) (name : String) : Fragment :=
  match name with
  | "start" | "end" =>
    if neg then semError ("negative " ++ name ++ " not allowed")
    else { regex := if name == "start" then "^" else "$",
           quantError := some "unexpected special symbol in quantifier" }
  | "char" =>
    if neg then semError "negative char not allowed" else { regex := "." }
  | "alphabetic" => inClass neg "a-zA-Z"
  | "alphanumeric" => inClass neg "a-zA-Z0-9"
  | "backspace" => inClass neg "\\b"
  | "digit" => { regex := if neg then "\\D" else "\\d" }
  | "word" => { regex := if neg then "\\W" else "\\w" }
  | "boundary" => { regex := if neg then "\\B" else "\\b" }
  | "whitespace" => { regex := if neg then "\\S" else "\\s" }
  | _ =>
    let v := match name with
      | "space" => " "
      | "newline" => "\\n"
      | "tab" => "\\t"
      | "return" => "\\r"
      | "feed" => "\\f"
      | "vertical" => "\\v"
      | "null" => "\\0"
      | _ => ""
    if v == "" then qualifiedSymbol neg name
    else if neg then inClass true v
    else { regex := v }

-- Between repeated characters the grammar skips whitespace and block
-- comments. Intervening trivia remains part of the original spelling.
private def repeatedEnd (s : Source) (i : Nat) (p : Char → Bool) : Nat := Id.run do
  let mut j := i + 1
  for _ in [j:s.size] do
    let k := skip s j
    if k >= s.size || !(p (peek s k)) then break
    j := k + 1
  return j

private def symbol (s : Source) (i : Nat) (neg : Bool) : Body := Id.run do
  if peek s i != '<' then return {}
  let j := skip s (i + 1)
  let idChar := fun (c : Char) => c.isAlpha || c == '_' || c == ':'
  if !(idChar (peek s j)) then return wanted j "symbol_identifier"
  let e := repeatedEnd s j idChar
  let k := skip s e
  if peek s k != '>' then return {}
  return found (symbolFrag neg (slice s j e)) (k+1)

private def textClassChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || "!#$%&*@\\^_".contains c

private def textClass (s : Source) (i : Nat) : Body := Id.run do
  if !(textClassChar (peek s i)) then return {}
  let e := repeatedEnd s i textClassChar
  -- A singleton includes the implicit whitespace before its (empty) tail.
  let k := if e == i+1 then skip s e else e
  return found (inClass true (slice s i k)) k

private def needsWrap (r : String) : Bool :=
  !(r.length == 1 || (r.length == 2 && r.startsWith "\\") ||
    (r.startsWith "(" && r.endsWith ")") || (r.startsWith "[" && r.endsWith "]"))

private def hexDigit (c : Char) : Bool :=
  c.isDigit || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')

private def quoted (s : Source) (i : Nat) (raw : Bool) : Body := Id.run do
  let q := peek s i
  if raw then
    if q != '`' then return {}
  else if q != '\'' && q != '"' then return {}
  let mut j := i + 1
  let mut r := ""
  for _ in [i:s.size] do
    if j >= s.size then break
    let c := peek s j
    if c == q then return found { regex := r, wrap := needsWrap r } (j+1)
    if c == '\\' then
      let d := peek s (j+1)
      if d == q then
        r := r.push q
        j := j + 2
      else if d == '\\' || (!raw && "bfnrt/".contains d) then
        r := (r.push '\\').push d
        j := j + 2
      else if !raw && d == 'u' && j + 6 <= s.size &&
          [2, 3, 4, 5].all (fun k => hexDigit (peek s (j+k))) then
        r := r ++ slice s j (j+6)
        j := j + 6
      else return {}
    else
      if !raw && ".$^*+?[]{}()|".contains c then r := r.push '\\'
      r := r.push c
      j := j + 1
  return {}

private def terminate (s : Source) (body : Body) : AtomScan :=
  match body.found with
  | some (f, j) =>
    let k := skip s j
    if peek s k == ';' then .hit f (k+1)
    else match body.diag with
      | some (p, exp) => .fault p exp
      | none => .incomplete
  | none =>
    match body.diag with
    | some (p, exp) => .fault p exp
    | none => .miss

private def negative (s : Source) (i : Nat) : AtomScan :=
  let j := skip s (i+3)
  let b := orTry (ranges s j true) fun _ =>
    orTry (symbol s j true) fun _ => textClass s j
  let exp := (if (peek s j).isDigit then [] else ["amount"]) ++
    (if b.found.isSome then [] else ["class_content"]) ++
    (if asciiAt s j then [] else ["ascii_range_start"])
  terminate s { b with diag := further b.diag (some (j, exp)) }

/-- Scan a literal, raw expression, range, symbol or negated class at i.
    A hit includes its terminating semicolon. Fault positions use character
    offsets in the input array; assertion alternatives are left to the caller. -/
def parse (s : Source) (i : Nat) : AtomScan :=
  if starts s i "not" then negative s i
  else terminate s (orTry (quoted s i false) fun _ =>
    orTry (ranges s i false) fun _ =>
      orTry (symbol s i false) fun _ => quoted s i true)

end Melody.Atoms
