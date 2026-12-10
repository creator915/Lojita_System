import Std.Data.HashSet.Basic
import Surgeon.RegexChar
import Surgeon.RegexSyntax
import Surgeon.RegexBracket
namespace Surgeon.RegexParse
open Surgeon.RegexChar Surgeon.RegexSyntax

private structure Frame where
  seqRev : List Expr := []
  altsRev : List Expr := []
  canRepeat : Bool := false

private def joinExpr (op : Expr → Expr → Expr) : List Expr → Expr
  | [] => .empty
  | z :: xs => xs.foldl (fun acc e => op e acc) z

private def Frame.finish (f : Frame) : Expr :=
  joinExpr .alt (joinExpr .cat f.seqRev :: f.altsRev)

private def Frame.push (f : Frame) (e : Expr) : Frame :=
  {f with seqRev := e :: f.seqRev, canRepeat := true}

private structure Group where
  parent : Frame
  previous : Flags
  startPos : Nat

private def flagValue (f : Flags) (bit : Char) (b : Bool) : Option Flags :=
  match bit with
  | 'i' => some {f with icase := b}
  | 'm' => some {f with multi := b}
  | 's' => some {f with dotNL := b}
  | 'U' => some {f with swapGreed := b}
  | 'x' => some {f with verbose := b}
  | 'R' => some {f with crlf := b}
  | 'u' => some {f with unicode := b}
  | _ => none

-- Returns true for a group with a body, false for a flag-setting directive.
private def flagLoop (startPos : Nat) : Nat → Flags → List Char → Bool → Bool → M Bool
  | 0, _, _, _, _ => bad startPos "unclosed group"
  | n+1, f, seen, neg, needFlag => do
    let i ← pos
    let some c ← peek | bad startPos "unclosed group"
    advance
    if c == ':' || c == ')' then
      if needFlag then return ← bad i "expected flag"
      modify fun s => {s with flags := f}
      return c == ':'
    if c == '-' then
      if neg then return ← bad i "flag negation operator repeated"
      return ← flagLoop startPos n f seen true true
    let some g := flagValue f c (!neg) | bad i "unrecognized flag"
    if seen.contains c then return ← bad i "duplicate flag"
    flagLoop startPos n g (c :: seen) neg false

private def captureName (startPos : Nat) : M Unit := do
  let name ← takeWhileP (· != '>')
  if (← peek) != some '>' then return ← bad startPos "unclosed capture group name"
  advance
  let cs := name.toList
  let letter := fun c => c == '_' || bit c 32
  if !cs.head?.any letter || !cs.all (fun c => word true c || c == '.' || c == '[' || c == ']') then
    return ← bad startPos "invalid capture group name"
  let s ← get
  if s.names.contains name then return ← bad startPos "duplicate capture group name"
  set {s with names := s.names.insert name}

private def lookaround := "look-around, including look-ahead and look-behind, is not supported"

private def header (i : Nat) : M Bool := do
  if (← peek) != some '?' then return true
  advance
  let c ← peek
  if c == some ':' then advance; return true
  if c == some '=' || c == some '!' then return ← badSpan i (i+3) lookaround
  if c == some '<' then
    advance
    if (← peek) == some '=' || (← peek) == some '!' then return ← badSpan i (i+4) lookaround
    captureName i
    return true
  if c == some 'P' && (← peek 1) == some '<' then
    advance 2; captureName i; return true
  let s ← get
  flagLoop i (s.chars.size - s.i + 1) s.flags [] false true

private def decimal : M Nat := do
  let i ← pos
  let s ← takeWhileP asciiDigit
  if s.isEmpty then return ← bad i "repetition quantifier expects a valid decimal"
  let v := s.toList.foldl (fun n c => min 4294967296 (10*n + (c.toNat - 48))) 0
  if v > 4294967295 then badSpan i (i+s.length) "decimal literal invalid" else return v

private def countGap : M Unit := do
  trivia
  let _ ← takeWhileP unicodeSpace
  trivia

private def counted (i : Nat) : M (Nat × Option Nat) := do
  countGap
  if (← peek).isNone then return ← badSpan i (← pos) "unclosed counted repetition"
  let lo ← decimal
  countGap
  if (← peek) == some '}' then advance; return (lo, some lo)
  if (← peek) != some ',' then return ← badSpan i (← pos) "unclosed counted repetition"
  advance; countGap
  if (← peek) == some '}' then advance; return (lo, none)
  if (← peek).isNone then return ← badSpan i (← pos) "unclosed counted repetition"
  let hi ← decimal
  countGap
  if (← peek) != some '}' then return ← badSpan i (← pos) "unclosed counted repetition"
  advance
  if hi < lo then badSpan i (← pos) "invalid repetition count range, the start must be <= the end"
  else return (lo, some hi)

private def quantify (f : Frame) (i : Nat) (c : Char) : M Frame := do
  if !f.canRepeat then return ← bad i "repetition operator missing expression"
  let a :: rest := f.seqRev | bad i "repetition operator missing expression"
  let (lo, hi) ← match c with
    | '*' => pure (0, none)
    | '+' => pure (1, none)
    | '?' => pure (0, some 1)
    | _ => counted i
  trivia
  let lazyQ := (← peek) == some '?'
  if lazyQ then advance
  let greedy := lazyQ == (← flags).swapGreed
  return {f with seqRev := .rep a lo hi greedy :: rest}

private def parseLoop : Nat → Frame → List Group → Nat → M Expr
  | 0, _, _, _ => bad 0 "pattern exceeds parser limit"
  | n+1, f, stack, depth => do
    trivia
    let i ← pos
    let some c ← peek | match stack with
      | [] => pure f.finish
      | g :: _ => bad g.startPos "unclosed group"
    advance
    let fl ← flags
    match c with
    | '|' =>
      let g : Frame := {altsRev := joinExpr .cat f.seqRev :: f.altsRev}
      parseLoop n g stack depth
    | '(' =>
      let body ← header i
      if !body then return ← parseLoop n {f with canRepeat := false} stack depth
      if depth >= 250 then return ← bad i "group nesting limit exceeded"
      parseLoop n {} (⟨f, fl, i⟩ :: stack) (depth+1)
    | ')' =>
      let g :: parents := stack | bad i "unopened group"
      modify fun s => {s with flags := g.previous}
      parseLoop n (g.parent.push f.finish) parents (depth-1)
    | '*' | '+' | '?' | '{' => parseLoop n (← quantify f i c) stack depth
    | _ =>
      let e ← match c with
        | '.' => if fl.unicode then pure (Expr.eat (dot fl)) else bad i "pattern can match invalid UTF-8"
        | '^' => pure (.assertion (lineStart fl))
        | '$' => pure (.assertion (lineEnd fl))
        | '[' => do pure (.eat (← Surgeon.RegexBracket.parseClass i))
        | '\\' => do pure (asExpr fl (← escape i false))
        | _ => pure (asExpr fl (.literal c))
      parseLoop n (f.push e) stack depth

def parse (pat : String) : Except String Expr :=
  let xs := pat.toList.toArray
  match (parseLoop (xs.size+1) {} [] 0).run {chars := xs} with
  | .ok (e, _) => .ok e
  | .error e => .error (diagnostic pat e)

end Surgeon.RegexParse
