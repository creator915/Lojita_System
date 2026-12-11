import Nom.RegexChar
namespace Nom.RegexRead
open Nom.RegexChar

abbrev Span := Nat × Nat

structure Cursor where
  source : String
  rest : List Char
  pos : Nat := 0
  flags : Flags := {}
  groups : Array (Option String) := #[none]
  named : List (String × Span) := []
  deriving Inhabited

abbrev P (α : Type) := StateT Cursor (Except String) α

def chars (n : Nat) (c : Char) := String.ofList (List.replicate n c)

def underline (off lineLen : Nat) (spans : List Span) : String :=
  let endCol := spans.foldl (fun m r => max m (min (off+lineLen+1) (max (r.1+1) r.2))) off
  String.ofList ((List.range (endCol-off)).map fun i =>
    if spans.any (fun r => r.1 ≤ off+i && off+i < max (r.1+1) r.2) then '^' else ' ')

def message (source : String) (spans : List Span) (msg : String) : String := Id.run do
  let ls := source.splitOn "\n"
  if ls.length ≤ 1 then
    return "regex parse error:\n    " ++ source ++ "\n    " ++
      underline 0 source.length spans ++ "\nerror: " ++ msg
  let border := chars 79 '~'
  let width := (toString ls.length).length
  let mut n := 1
  let mut off := 0
  let mut out := "regex parse error:\n" ++ border ++ "\n"
  for ln in ls do
    let label := toString n
    let stop := off + ln.length
    out := out ++ chars (width-label.length) ' ' ++ label ++ ": " ++ ln ++ "\n"
    let here := spans.filter (fun r => r.1 ≤ stop && off < max r.2 (r.1+1))
    if !here.isEmpty then
      out := out ++ chars (width+2) ' ' ++ underline off ln.length here ++ "\n"
    off := stop+1
    n := n+1
  return out ++ border ++ "\nerror: " ++ msg

def badMany {α : Type} (spans : List Span) (msg : String) : P α := do
  throw (message (← get).source spans msg)

def bad {α : Type} (a b : Nat) (msg : String) : P α := badMany [(a,b)] msg

def here {α : Type} (msg : String) : P α := do
  let p := (← get).pos
  bad p (p+1) msg

def advance (n : Nat := 1) : P Unit :=
  modify fun s => { s with rest := s.rest.drop n, pos := s.pos+n }

def raw : P (Option Char) := do return (← get).rest.head?

def ignored : List Char → Bool → Nat → Nat × List Char
  | [], _, n => (n, [])
  | c::cs, comment, n =>
    if comment then ignored cs (c != '\n') (n+1)
    else if c == '#' then ignored cs true (n+1)
    else if space c then ignored cs false (n+1)
    else (n, c::cs)

def skip : P Unit := modify fun s =>
  if s.flags.extended then
    let (n,cs) := ignored s.rest false 0
    {s with rest := cs, pos := s.pos+n}
  else s

def peek : P (Option Char) := do
  skip
  raw

def eat (c : Char) : P Bool := do
  if (← raw) == some c then
    advance
    return true
  return false

def setFlags (f : Flags) : P Unit := modify fun s => {s with flags := f}

def invalidUtf := "pattern can match invalid UTF-8"

inductive Item where
  | literal (c : Char)
  | charSet (s : CSet)
  | check (k : Check)
  deriving Inhabited

def Item.rx (f : Flags) : Item → Rx
  | .literal c => .charSet (leaf f (.span c c))
  | .charSet s => .charSet s
  | .check k => .look k f

def hexVal (c : Char) : Option Nat :=
  if asciiDigit c then some (c.toNat-48)
  else if between c.toNat 65 70 then some (c.toNat-55)
  else if between c.toNat 97 102 then some (c.toNat-87)
  else none

def scalar (a value : Nat) : P Char := do
  if value > 0x10FFFF || between value 0xD800 0xDFFF then
    bad a (← get).pos "hexadecimal literal is not a Unicode scalar value"
  else return Char.ofNat value

def readHexFixed (a : Nat) : Nat → Nat → P Nat
  | 0, v => return v
  | n+1, v => do
    let some c ← peek | here "incomplete escape sequence, reached end of pattern prematurely"
    let some d := hexVal c | here "invalid hexadecimal digit"
    advance
    readHexFixed a n (16*v+d)

def readHexBrace (a : Nat) : Nat → Nat → Bool → P Char
  | 0, _, _ => bad a a "unclosed hexadecimal literal"
  | n+1, v, any => do
    let some c ← peek | bad a (← get).pos "incomplete escape sequence, reached end of pattern prematurely"
    if c == '}' then
      advance
      if !any then bad a (← get).pos "hexadecimal literal empty"
      else if v > 0x10FFFF || between v 0xD800 0xDFFF then
        bad (a+1) ((← get).pos-1) "hexadecimal literal is not a Unicode scalar value"
      else return Char.ofNat v
    else
      let some d := hexVal c | here "invalid hexadecimal digit"
      advance
      readHexBrace a n (min 0x110000 (16*v+d)) true

def hexEscape (a digits : Nat) : P Char := do
  skip
  if ← eat '{' then readHexBrace ((← get).pos - 1) ((← get).rest.length+1) 0 false
  else
    let start := (← get).pos
    let n ← readHexFixed a digits 0
    if digits == 2 && !(← get).flags.unicode && n ≥ 128 then
      bad a (← get).pos invalidUtf
    else scalar start n

def propEscape (a : Nat) (neg : Bool) : P Item := do
  let key ← if ← eat '{' then do
    let cs := (← get).rest.takeWhile (· != '}')
    advance cs.length
    if !(← eat '}') then here "incomplete escape sequence, reached end of pattern prematurely"
    pure (String.ofList cs)
  else do
    let some c ← raw | here "incomplete escape sequence, reached end of pattern prematurely"
    advance
    pure (String.singleton c)
  let v := propKey key
  if !(← get).flags.unicode then bad a (← get).pos "Unicode not allowed here"
  else if !propKnown v then bad a (← get).pos (propProblem v)
  else
    let s := leaf (← get).flags (.unicodeProp v)
    return .charSet (if neg then .neg s else s)

def wordBrace (a : Nat) : P Item := do
  match (← get).rest with
  | ['{'] => bad a (a+3) "found either the beginning of a special word boundary or a bounded repetition on a \\b with an opening brace, but no closing brace"
  | '{'::c::cs =>
    if !(asciiLetter c || c == '-') then return .check .wb
    let name := (c::cs).takeWhile (fun x => asciiLetter x || x == '-')
    advance (1+name.length)
    if !(← eat '}') then
      bad (a+2) (← get).pos "special word boundary assertion is either unclosed or contains an invalid character"
    match String.ofList name with
    | "start" => return .check .wordStart
    | "end" => return .check .wordEnd
    | "start-half" => return .check .wordStartHalf
    | "end-half" => return .check .wordEndHalf
    | _ => bad (a+3) ((← get).pos-1) "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
  | _ => return .check .wb

-- The caller has consumed the backslash; escapes themselves read the next raw character.
def escaped (a : Nat) (inClass : Bool) : P Item := do
  let some c ← raw | bad a (← get).pos "incomplete escape sequence, reached end of pattern prematurely"
  advance
  let f := (← get).flags
  if asciiDigit c then bad a (a+2) "backreferences are not supported"
  else if "dDsSwW".toList.contains c then
    let v := leaf f (.perl c.toLower f.unicode)
    let neg := asciiUpper c
    if !inClass && neg && !f.unicode then bad a (a+2) invalidUtf
    else return .charSet (if neg then .neg v else v)
  else if c == 'p' || c == 'P' then propEscape a (c == 'P')
  else if c == 'x' || c == 'u' || c == 'U' then
    return .literal (← hexEscape a (if c == 'x' then 2 else if c == 'u' then 4 else 8))
  else if "AbBz<>".toList.contains c then
    if inClass then bad a (a+2) "invalid escape sequence found in character class"
    else match c with
      | 'A' => return .check .textStart
      | 'z' => return .check .textEnd
      | '<' => return .check .wordStart
      | '>' => return .check .wordEnd
      | 'B' => return .check .nwb
      | _ => wordBrace a
  else match c with
    | 'a' => return .literal (Char.ofNat 7)
    | 'f' => return .literal (Char.ofNat 12)
    | 't' => return .literal '\t'
    | 'n' => return .literal '\n'
    | 'r' => return .literal '\r'
    | 'v' => return .literal (Char.ofNat 11)
    | _ => if c.toNat < 128 && !asciiLetter c then return .literal c
           else bad a (a+2) "unrecognized escape sequence"

end Nom.RegexRead
