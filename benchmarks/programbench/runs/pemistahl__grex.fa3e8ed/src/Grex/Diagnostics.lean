import Grex.Types
import Grex.Render
namespace Grex.Diagnostics

open Grex.Types

private def pieceHasAstral : Piece → Bool
  | .lit s => s.toList.any (fun c => c.toNat > 0xffff)
  | .cls _ => false
  | .cluster p | .rep p .. => pieceHasAstral p
  | .cat a b => pieceHasAstral a || pieceHasAstral b

private def hasAstral : Regex → Bool
  | .eps => false
  | .atom p => pieceHasAstral p
  | .word ps => ps.any pieceHasAstral
  | .chars cs => cs.any (fun c => c.toNat > 0xffff)
  | .seq a b | .alt a b => hasAstral a || hasAstral b
  | .opt a | .wrap a => hasAstral a

private def rootChoice : Regex → Bool
  | .alt .. => true
  | _ => false

private def endsInOption (s : String) : Bool :=
  match s.toList.reverse with
  | '?' :: cs => (cs.takeWhile (· == '\\')).length % 2 == 0
  | _ => false

/-- Before CLI indentation, each structural group or bar contributes its own
    surrounding newlines. They are not coalesced: e.g. a close followed by a
    bar has an empty line between them. A postfix option ends its line too. -/
private def rawRow (s : String) : String :=
  if s == "(" || s == "(?:" || s == "|" || s.startsWith ")" then
    "\n" ++ s ++ "\n"
  else if endsInOption s then s ++ "\n" else s

private def parsePattern (cfg : Config) (r : Regex) : String :=
  let s := Grex.Render.render
    { cfg with colorize := false, ignoreCase := false, startAnchor := false, endAnchor := false } r
  if cfg.verbose then
    -- No mode declaration in the expression passed to the parser. Leading
    -- ASCII spaces here are layout only: verbose literal spaces spell "\ ".
    let rows := ((s.splitOn "\n").drop 1).map fun l =>
      String.ofList (l.toList.dropWhile (· == ' '))
    let rows := if rootChoice r then (rows.drop 1).dropLast else rows
    String.join (rows.map rawRow)
  else if rootChoice r then
    String.ofList ((s.toList.drop (if cfg.captureGroups then 1 else 3)).dropLast)
  else s

private def hexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def surrogateBody : List Char → Bool
  | '{' :: 'd' :: b :: c :: d :: '}' :: _ =>
    (('8' ≤ b && b ≤ '9') || ('a' ≤ b && b ≤ 'f')) && hexDigit c && hexDigit d
  | _ => false

/-- Column of the first bad hex digit. Consume every backslash with its
    escaped character, so a pair of literal backslashes cannot start a match. -/
private def badColumn : List Char → Nat → Option Nat
  | '\\' :: c :: cs, col =>
    if c == 'u' && surrogateBody cs then some (col + 3)
    else badColumn cs (col + 2)
  | _ :: cs, col => badColumn cs (col + 1)
  | [], _ => none

private def badSpan : List String → Nat → Option (Nat × Nat)
  | l :: ls, i =>
    match badColumn l.toList 0 with
    | some col => some (i, col)
    | none => badSpan ls (i + 1)
  | [], _ => none

private def rule := String.ofList (List.replicate 79 '~')
private def blanks (n : Nat) := String.ofList (List.replicate n ' ')

private def numbered (lines : List String) (line col : Nat) : String :=
  let w := (toString lines.length).length
  let rows := lines.zipIdx.map fun (s, i) =>
    let n := toString (i + 1)
    let row := blanks (w - n.length) ++ n ++ ": " ++ s
    if i == line then row ++ "\n" ++ blanks (w + 2 + col) ++ "^^^^" else row
  rule ++ "\n" ++ "\n".intercalate rows ++ "\n" ++ rule ++ "\n"

/-- Panic body starting at the Rust source location; the process/thread
    prefix is the caller's responsibility. -/
def syntaxPanic? (cfg : Config) (r : Regex) : Option String := do
  if cfg.startAnchor || cfg.endAnchor || !cfg.escape || !cfg.surrogates || !hasAstral r then
    none
  else
    let pat := parsePattern cfg r
    let parts := pat.splitOn "\n"
    let lines := if pat.endsWith "\n" then parts.dropLast else parts
    let (line, col) ← badSpan lines 0
    let excerpt := if parts.length > 1 then numbered lines line col
      else "    " ++ pat ++ "\n" ++ blanks (4 + col) ++ "^^^^\n"
    let loc := if cfg.colorize then "91:81" else "93:43"
    return "src/regexp.rs:" ++ loc ++ ":\ncalled `Result::unwrap()` on an `Err` value: Syntax(\n" ++
      rule ++ "\nregex parse error:\n" ++ excerpt ++
      "error: hexadecimal literal is not a Unicode scalar value\n" ++ rule ++
      "\n)\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

end Grex.Diagnostics
