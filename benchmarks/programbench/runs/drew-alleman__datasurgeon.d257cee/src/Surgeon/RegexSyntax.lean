import Std.Data.HashSet.Basic
import Surgeon.RegexChar
namespace Surgeon.RegexSyntax
open Surgeon.RegexChar

inductive Expr where
  | empty
  | eat (p : Pred)
  | assertion (t : Guard)
  | cat (a b : Expr)
  | alt (a b : Expr)
  | rep (a : Expr) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  deriving Inhabited

inductive Item where
  | literal (c : Char)
  | chars (p : Pred)
  | check (t : Guard)

structure Fault where
  pos : Nat
  reason : String
  width : Nat := 1

def diagnostic (pat : String) (e : Fault) : String :=
  let cs := pat.toList
  let back := ((cs.take e.pos).reverse.takeWhile (· != '\n')).reverse
  let ahead := (cs.drop e.pos).takeWhile (· != '\n')
  let indent := back.map (fun c => if c == '\t' then '\t' else ' ')
  let mark := String.ofList indent ++ String.ofList (List.replicate (max 1 e.width) '^')
  if pat.contains '\n' then
    let bar := String.ofList (List.replicate 79 '~')
    let which := (cs.take e.pos).count '\n'
    let lines := pat.splitOn "\n"
    let listing := String.intercalate "\n" (lines.zipIdx.map fun (line,idx) =>
      let label := toString (idx+1) ++ ": "
      label ++ line ++ (if idx == which then "\n" ++ String.ofList (List.replicate label.length ' ') ++ mark else ""))
    "regex parse error:\n" ++ bar ++ "\n" ++ listing ++ "\n" ++ bar ++ "\nerror: " ++ e.reason
  else "regex parse error:\n    " ++ String.ofList (back ++ ahead) ++ "\n    " ++
    mark ++ "\nerror: " ++ e.reason

structure ParseState where
  chars : Array Char
  i : Nat := 0
  flags : Flags := {}
  names : Std.HashSet String := {}

abbrev M := StateT ParseState (Except Fault)

def bad {α : Type} (i : Nat) (reason : String) : M α :=
  throw {pos := i, reason}

def badSpan {α : Type} (i stop : Nat) (reason : String) : M α :=
  throw {pos := i, width := max 1 (stop-i), reason}

def pos : M Nat := do return (← get).i
def flags : M Flags := do return (← get).flags

def peek (offset : Nat := 0) : M (Option Char) := do
  let s ← get
  return s.chars[s.i + offset]?

def advance (n : Nat := 1) : M Unit := modify (fun s => {s with i := s.i + n})

-- Extended-mode whitespace and comments, including inside bracket classes.
private def skipX (xs : Array Char) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | n+1, i, comment =>
    match xs[i]? with
    | none => i
    | some c =>
      if comment then skipX xs n (i+1) (c != '\n')
      else if c == '#' then skipX xs n (i+1) true
      else if unicodeSpace c then skipX xs n (i+1) false
      else i

def trivia : M Unit := do
  let s ← get
  if s.flags.verbose then set {s with i := skipX s.chars (s.chars.size - s.i) s.i false}

def whileEnd (xs : Array Char) (p : Pred) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    if xs[i]?.any p then whileEnd xs p n (i+1) else i

def takeWhileP (p : Pred) : M String := do
  let s ← get
  let j := whileEnd s.chars p (s.chars.size - s.i) s.i
  set {s with i := j}
  return String.ofList (s.chars.extract s.i j).toList

def markSet (neg : Bool) (p : Pred) : Pred := if neg then fun c => !(p c) else p

def hexValue (c : Char) : Nat :=
  if asciiDigit c then c.toNat - 48 else c.toLower.toNat - 97 + 10

private def hexChar (_i digits : Nat) : M Char := do
  let openPos ← pos
  let braced := (← peek) == some '{'
  if braced then advance
  let j ← pos
  let s ← get
  let limit := if braced then s.chars.size-j else digits
  let stop := whileEnd s.chars asciiHex limit j
  let xs := s.chars.extract j stop
  let incomplete := "incomplete escape sequence, reached end of pattern prematurely"
  if braced then
    if stop ≥ s.chars.size then return ← badSpan openPos stop incomplete
    if s.chars[stop]? != some '}' then return ← bad stop "invalid hexadecimal digit"
    if xs.isEmpty then return ← badSpan openPos (stop+1) "hexadecimal literal empty"
  else if xs.size != digits then
    if stop ≥ s.chars.size then return ← bad stop incomplete
    else return ← bad stop "invalid hexadecimal digit"
  let v := xs.foldl (fun n c => min 0x110000 (n * 16 + hexValue c)) 0
  set {s with i := if braced then stop+1 else stop}
  if v > 0x10FFFF || (0xD800 <= v && v <= 0xDFFF) then
    badSpan j stop "hexadecimal literal is not a Unicode scalar value"
  else return Char.ofNat v

private def propertyItem (i : Nat) (neg : Bool) : M Item := do
  let f ← flags
  let (name, invert) ← if (← peek) == some '{' then do
    advance
    let inv := (← peek) == some '^'
    if inv then advance
    let n ← takeWhileP (· != '}')
    if (← peek) != some '}' then bad (← pos) "incomplete escape sequence, reached end of pattern prematurely" else advance
    pure (n, inv)
  else do
    match ← peek with
    | none => bad (← pos) "incomplete escape sequence, reached end of pattern prematurely"
    | some c => advance; pure (String.singleton c, false)
  if !f.unicode then return ← badSpan i (← pos) "Unicode not allowed here"
  match property name with
  | some p => return .chars (markSet (neg != invert) (folded f p))
  | none => badSpan i (← pos) "Unicode property not found"

private def boundaryItem (i : Nat) (c : Char) : M Item := do
  let f ← flags
  if c == 'b' && (← peek) == some '{' && (← peek 1).any asciiAlpha then
    advance
    let name ← takeWhileP (· != '}')
    if (← peek) != some '}' then return ← bad i "unclosed word boundary assertion"
    advance
    let k ← match name with
      | "start" => pure Edge.startWord
      | "end" => pure Edge.endWord
      | "start-half" => pure Edge.startHalf
      | "end-half" => pure Edge.endHalf
      | _ => badSpan (i+3) (i+3+name.length) "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
    return .check (wordTest k f)
  else
    let k := match c with
      | 'b' => Edge.boundary
      | 'B' => Edge.nonBoundary
      | '<' => Edge.startWord
      | _ => Edge.endWord
    return .check (wordTest k f)

-- The backslash at i has already been consumed. Keep literal escapes as
-- characters so ranges like [\x41-\u005A] have genuine scalar endpoints.
def escape (i : Nat) (inClass : Bool) : M Item := do
  let some c ← peek | bad i "incomplete escape sequence, reached end of pattern prematurely"
  advance
  let f ← flags
  match c with
  | 'a' => return .literal (Char.ofNat 7)
  | 'f' => return .literal (Char.ofNat 12)
  | 'v' => return .literal (Char.ofNat 11)
  | 't' => return .literal '\t'
  | 'r' => return .literal '\r'
  | 'n' => return .literal '\n'
  | 'x' | 'u' | 'U' =>
    let fixed := (← peek) != some '{'
    let d ← hexChar i (if c == 'x' then 2 else if c == 'u' then 4 else 8)
    if !f.unicode && d.toNat ≥ 128 then
      if c == 'x' && fixed then return ← badSpan i (← pos) "pattern can match invalid UTF-8"
      if inClass then return ← badSpan i (← pos) "Unicode not allowed here"
    return .literal d
  | 'p' | 'P' => propertyItem i (c == 'P')
  | 'A' | 'z' =>
    if inClass then bad i "invalid escape sequence found in character class"
    else return .check (if c == 'A' then fun a _ => a.isNone else fun _ b => b.isNone)
  | 'b' | 'B' | '<' | '>' =>
    if inClass then bad i "invalid escape sequence found in character class" else boundaryItem i c
  | _ =>
    if let some p := perl f.unicode c.toLower then
      if !f.unicode && asciiUpper c then return ← badSpan i (i+2) "pattern can match invalid UTF-8"
      return .chars (markSet (asciiUpper c) (folded f p))
    if asciiDigit c then badSpan i (i+2) "backreferences are not supported"
    else if c.toNat < 128 && !asciiAlpha c then return .literal c
    else badSpan i (i+2) "unrecognized escape sequence"

def asExpr (f : Flags) : Item → Expr
  | .literal c => .eat (folded f (· == c))
  | .chars p => .eat p
  | .check t => .assertion t

end Surgeon.RegexSyntax
