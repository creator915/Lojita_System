import Ag.Types
namespace Ag.Filter

open Ag.Types

private inductive Token where
  | word (text : String)
  | lit (text : String)
  | left (pos : Nat)
  | right

private inductive Mode where
  | bare
  | quoted (quote : Char) (start : Nat) (escaped : Bool)

private def invalid : Diag := Diag.plain "Failed to parse query"

private def quoteError (q : Char) (frag : String) : Diag :=
  let kind := if q == '"' then "double" else "single"
  { msg := "unterminated " ++ kind ++ " quoted string", frag := frag,
    helps := ["Insert a " ++ kind ++ " quote (" ++ String.singleton q ++ ") to terminate this string"] }

private def parenError (frag : String) : Diag :=
  { msg := "unterminated parenthesized filter", frag := frag,
    label := "unterminated parenthesized filter",
    helps := ["Insert a right parenthesis to terminate this filter"] }

private def endWord (acc : List Char) (out : List Token) : List Token :=
  if acc.isEmpty then out else .word (String.ofList acc.reverse) :: out

private def wordChar (c : Char) : Bool :=
  (Char.ofNat (c.toNat % 256)).isAlphanum || c == '#' || c == '$' || c == '%' || c == '^' || c == '*' || c == '-' || c == '_' || c == '.' || c == '/' || c == ':' ||
    c == '@' || c == '+'

private def escapedChar (q c : Char) (acc : List Char) : List Char :=
  if c == q || c == '\\' then c :: acc
  else if c == 'n' then '\n' :: acc
  else if c == 't' then '\t' :: acc
  else if c == 'r' then '\r' :: acc
  else c :: '\\' :: acc

private def lex (s : String) : List Char → Nat → Mode → List Char → List Token → Except Diag (List Token)
  | [], _, .bare, acc, out => .ok (endWord acc out).reverse
  | [], _, .quoted q start _, _, _ => .error (quoteError q (s.drop start).toString)
  | c :: cs, n, mode, acc, out =>
    match mode with
    | .bare =>
      if c.isWhitespace then lex s cs (n+1) .bare [] (endWord acc out)
      else if c == '"' || c == '\'' then lex s cs (n+1) (.quoted c n false) [] (endWord acc out)
      else if c == '(' then lex s cs (n+1) .bare [] (.left n :: endWord acc out)
      else if c == ')' then lex s cs (n+1) .bare [] (.right :: endWord acc out)
      -- The pipeline splitter preserves || for expressions in later stages.
      -- In the initial filter it denotes an empty operator, not Boolean OR.
      else if c == '|' && cs.head? == some '|' then
        .error { msg := "expecting an expression", frag := "|" }
      else if wordChar c then lex s cs (n+1) .bare (c :: acc) out
      else .error invalid
    | .quoted q start esc =>
      if esc then lex s cs (n+1) (.quoted q start false) (escapedChar q c acc) out
      else if c == '\\' then lex s cs (n+1) (.quoted q start true) acc out
      else if c == q then lex s cs (n+1) .bare [] (.lit (String.ofList acc.reverse) :: out)
      else lex s cs (n+1) (.quoted q start false) (c :: acc) out

/-- On success, return the suffix immediately after the prefix. -/
private def pastPrefix : List Char → List Char → Option (List Char)
  | [], xs => some xs
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p == x then pastPrefix ps xs else none

/-- Consume through the first occurrence; consuming the earliest match leaves
    the longest possible suffix for the remaining wildcard-separated pieces. -/
private def pastPiece (p : List Char) : List Char → Option (List Char)
  | [] => none
  | x :: xs =>
    match pastPrefix p (x :: xs) with
    | some rest => some rest
    | none => pastPiece p xs

private def inOrder : List (List Char) → List Char → Bool
  | [], _ => true
  | p :: ps, xs =>
    match pastPiece p xs with
    | none => false
    | some rest => inOrder ps rest

private structure Line where
  raw : String
  folded : Thunk (List Char)

private abbrev Pred := Line → Bool

private def wildcard (s : String) : Pred :=
  let pieces := ((s.toLower.splitOn "*").filter (· != "")).map String.toList
  if pieces.isEmpty then fun _ => true else fun line => inOrder pieces line.folded.get

private inductive Op where
  | implicitAnd | disj | conj | neg | mark (pos : Nat)

private def strength : Op → Nat
  | .mark _ => 0
  | .implicitAnd => 1
  | .disj => 2
  | .conj => 3
  | .neg => 4

private abbrev Stack := List Pred × List Op

private def runOp : Op → List Pred → Except Diag (List Pred)
  | .neg, p :: ps => .ok ((fun x => !p x) :: ps)
  | .disj, r :: l :: ps => .ok ((fun x => l x || r x) :: ps)
  | .conj, r :: l :: ps | .implicitAnd, r :: l :: ps => .ok ((fun x => l x && r x) :: ps)
  | _, _ => .error invalid

private def reduceBefore (op : Op) (vals : List Pred) : List Op → Except Diag Stack
  | [] => .ok (vals, [op])
  | h :: t => do
    if strength op > strength h then return (vals, op :: h :: t)
    let vals ← runOp h vals
    reduceBefore op vals t

private def beforeTerm (need : Bool) (st : Stack) : Except Diag Stack :=
  if need then .ok st else reduceBefore .implicitAnd st.1 st.2

private def closeGroup (vals : List Pred) : List Op → Except Diag Stack
  | [] => .error invalid
  | .mark _ :: t => .ok (vals, t)
  | h :: t => do closeGroup (← runOp h vals) t

private def finish (s : String) (vals : List Pred) : List Op → Except Diag Pred
  | [] => match vals with | [v] => .ok v | _ => .error invalid
  | .mark pos :: _ => .error (parenError (s.drop pos).toString)
  | h :: t => do finish s (← runOp h vals) t

private def hasRight : List Token → Bool
  | [] | .right :: _ => false
  | _ => true

/-- Explicit operators form expressions; juxtaposition conjoins those complete
    expressions. An isolated or trailing operator word is a search word. -/
private def white (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 11 || n == 12 || n == 0x85 || n == 0xA0 ||
    (0x2000 ≤ n && n ≤ 0x200a) || [0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains n

private def litPrefix : List Char → List Char → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps,c::cs => (if p == ' ' then white c else p == c) && litPrefix ps cs

private def containsLit (ps : List Char) : List Char → Bool
  | [] => ps.isEmpty
  | c::cs => litPrefix ps (c::cs) || containsLit ps cs

private def litMatch (p : String) (s : String) : Bool :=
  if p.contains " " then containsLit p.toList s.toList else s.contains p

private def parseTokens (s : String) : List Token → Bool → Stack → Except Diag Pred
  | [], _, (vs, ops) => finish s vs ops
  | .left n :: ts, need, st => do
    let (vs, ops) ← beforeTerm need st
    parseTokens s ts true (vs, .mark n :: ops)
  | .right :: ts, need, (vs, ops) => do
    if need then throw invalid
    let st ← closeGroup vs ops
    parseTokens s ts false st
  | .lit pat :: ts, need, st => do
    let (vs, ops) ← beforeTerm need st
    parseTokens s ts false ((fun x => litMatch pat x.raw) :: vs, ops)
  | .word w :: ts, need, st => do
    if !need && hasRight ts && (w == "AND" || w == "OR") then
      let st' ← reduceBefore (if w == "AND" then .conj else .disj) st.1 st.2
      parseTokens s ts true st'
    else
      let (vs, ops) ← beforeTerm need st
      if w == "NOT" && hasRight ts then parseTokens s ts true (vs, .neg :: ops)
      else parseTokens s ts false (wildcard w :: vs, ops)

/-- Compile the filter portion of a query (before the first unquoted pipe).
    An empty filter and a bare wildcard both accept every line. -/
def compile (s : String) : Except Diag (String → Bool) := do
  let ts ← lex s s.toList 0 .bare [] []
  if ts.isEmpty then return fun _ => true
  let pred ← parseTokens s ts true ([], [])
  return fun line => pred ⟨line, Thunk.mk fun _ => line.toLower.toList⟩

end Ag.Filter
