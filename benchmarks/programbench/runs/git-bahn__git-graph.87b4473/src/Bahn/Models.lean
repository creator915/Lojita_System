import Bahn.Types
namespace Bahn.Models
open Bahn.Types

-- Model TOML. Comments are recognized only between tokens.
abbrev Chars := List Char
abbrev Parser (α : Type) := Chars → Except String (α × Chars)

def space : Chars → Bool → Chars
  | [], _ => []
  | c :: cs, comment =>
    if c == '\n' then space cs false
    else if comment || c == '#' then space cs true
    else if c.isWhitespace then space cs false
    else c :: cs

def horizontal (cs : Chars) := cs.dropWhile fun c => c == ' ' || c == '\t'

def endLine (cs : Chars) : Except String Chars :=
  match horizontal cs with
  | [] => .ok []
  | '\n' :: rest | '\r' :: '\n' :: rest => .ok rest
  | '#' :: rest => .ok (rest.dropWhile (· != '\n'))
  | _ => .error "expected newline"

def unicodeChar (n : Nat) : Parser Char := fun cs => do
  let digits := cs.take n
  if digits.length != n then throw "short unicode escape"
  let mut v := 0
  for c in digits do
    let x := c.toLower.toNat
    if c.isDigit then v := v * 16 + (x - 48)
    else if x >= 97 && x <= 102 then v := v * 16 + (x - 87)
    else throw "invalid unicode escape"
  if v > 0x10ffff || (v >= 0xd800 && v <= 0xdfff) then throw "invalid unicode scalar"
  return (Char.ofNat v, cs.drop n)

def escaped : Parser Char
  | 'u' :: cs => unicodeChar 4 cs
  | 'U' :: cs => unicodeChar 8 cs
  | c :: cs => do
    let x ← match c with
      | '"' | '\\' => pure c
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | 'b' => pure '\x08'
      | 'f' => pure '\x0c'
      | _ => throw "invalid escape in string"
    return (x, cs)
  | [] => .error "incomplete escape"

def quoted (q : Char) : Nat → String → Parser String
  | fuel+1, acc, c :: cs => do
    if c == q then return (acc, cs)
    if c == '\n' || c == '\r' then throw "newline in string"
    if q == '"' && c == '\\' then
      let (x, rest) ← escaped cs
      quoted q fuel (acc.push x) rest
    else quoted q fuel (acc.push c) cs
  | _, _, _ => .error "unterminated string"

def strVal : Parser String
  | q :: cs => if q == '"' || q == '\'' then quoted q (cs.length+1) "" cs
               else .error "expected string"
  | [] => .error "expected string"

def key : Parser String := fun cs =>
  let k := cs.takeWhile fun c => c.isAlphanum || c == '_' || c == '-'
  if k.isEmpty then strVal cs else .ok (String.ofList k, cs.drop k.length)

def elements {α : Type} (p : Parser α) : Nat → List α → Parser (List α)
  | 0, _, _ => .error "unterminated array"
  | fuel+1, acc, cs => do
    match space cs false with
    | ']' :: rest => return (acc.reverse, rest)
    | xs =>
      let (a, ys) ← p xs
      match space ys false with
      | ',' :: rest => elements p fuel (a :: acc) rest
      | ']' :: rest => return ((a :: acc).reverse, rest)
      | _ => throw "expected ',' or ']'"

def arrayOf {α : Type} (p : Parser α) : Parser (List α)
  | '[' :: cs => elements p (cs.length+1) [] cs
  | _ => .error "expected array"

def rule : Parser (String × List String)
  | '[' :: cs => do
    let (pat, xs) ← strVal (space cs false)
    let ',' :: ys := space xs false | throw "expected ',' after pattern"
    let (colors, zs) ← arrayOf strVal (space ys false)
    let tail := match space zs false with
      | ',' :: rest => space rest false
      | rest => rest
    let ']' :: rest := tail | throw "expected ']' after colors"
    return ((pat, colors), rest)
  | _ => .error "expected [pattern, colors]"

def extra (m : Model) (cs : Chars) : Except String (Model × Chars) := do
  let token := cs.takeWhile (fun x => !x.isWhitespace && x != '#')
  let v := String.ofList token
  if v.startsWith "\"" || v.startsWith "'" then
    let (_,rest) ← strVal cs
    return (m,rest)
  if v == "true" || v == "false" || v.toInt?.isSome || v.startsWith "[" || v.startsWith "{" then
    return (m,cs.dropWhile (· != '\n'))
  throw "string values must be quoted, expected literal string"

def assign (m : Model) (k : String) : Parser Model := fun cs => do
  if k == "terminal_colors.matches" || k == "svg_colors.matches" then
    let (rs, rest) ← arrayOf rule cs
    if k == "terminal_colors.matches" then
      return ({m with term := {m.term with matchesList := rs}}, rest)
    return ({m with svg := {m.svg with matchesList := rs}}, rest)
  if !["persistence","order","terminal_colors.unknown","svg_colors.unknown"].contains k then
    return ← extra m cs
  let (xs, rest) ← arrayOf strVal cs
  match k with
  | "persistence" => return ({m with persistence := xs}, rest)
  | "order" => return ({m with order := xs}, rest)
  | "terminal_colors.unknown" => return ({m with term := {m.term with unknown := xs}}, rest)
  | "svg_colors.unknown" => return ({m with svg := {m.svg with unknown := xs}}, rest)
  | _ => throw ("unknown field " ++ k)

def fields : Nat → Chars → String → List String → Model → Except String Model
  | 0, _, _, _, _ => .error "invalid model"
  | fuel+1, cs, table, seen, m => do
    match space cs false with
    | [] =>
      for k in ["persistence", "order", "terminal_colors", "terminal_colors.matches",
                "terminal_colors.unknown", "svg_colors", "svg_colors.matches", "svg_colors.unknown"] do
        if !seen.contains k then
          throw ("missing field `" ++ ((k.splitOn ".").getLast?.getD k) ++ "`")
      return m
    | '[' :: xs =>
      let (k, ys) ← key (horizontal xs)
      let ']' :: zs := horizontal ys | throw "expected ']' after table name"
      if seen.contains k then throw ("duplicate table " ++ k)
      fields fuel (← endLine zs) (k ++ ".") (k :: seen) m
    | xs =>
      let (first, tail) ← key xs
      let (name,ys,headers) ← match horizontal tail with
        | '.'::more => do
          let (second,rest) ← key (horizontal more)
          pure (first ++ "." ++ second,rest,first::seen)
        | _ => pure (first,tail,seen)
      let '=' :: zs := horizontal ys | throw "expected '=' after field name"
      let k := table ++ name
      if seen.contains k then throw ("duplicate field " ++ k)
      let (m', rest) ← assign m k (horizontal zs)
      fields fuel (← endLine rest) table (k :: headers) m'

def parse (s : String) : Except String Model :=
  fields (s.length+1) s.toList "" [] {}

-- Regex search. A matcher advances a set of candidate character offsets.
-- Alternatives union their endpoints; repetition visits each offset once,
-- so even nullable nested groups terminate.
abbrev Matcher := List Nat → List Nat
abbrev Pred := Char → Bool

def unionM (a b : Matcher) : Matcher := fun ps => (a ps ++ b ps).eraseDups

def closure (step : Matcher) : Nat → List Nat → Matcher
  | 0, _, seen => seen
  | n+1, front, seen =>
    let more := (step front).filter fun i => !seen.contains i
    if more.isEmpty then seen else closure step n more (more ++ seen)

def quantify (n : Nat) (f : Matcher) (cs : Chars) : Matcher × Chars :=
  let star : Matcher := fun ps => closure f (n+1) ps ps
  let tail := fun xs : Chars => if xs.head? == some '?' then xs.drop 1 else xs
  match cs with
  | '*' :: rest => (star, tail rest)
  | '+' :: rest => (star ∘ f, tail rest)
  | '?' :: rest => (unionM id f, tail rest)
  | _ => (f, cs)

def word (c : Char) := c.isAlphanum || c == '_'

def foldCase (ic : Bool) (c : Char) := if ic then c.toLower else c

def literal (ic : Bool) (c : Char) : Pred := fun x => foldCase ic x == foldCase ic c

def escapePred (ic : Bool) : Char → Pred
  | 'w' => word
  | 'W' => fun x => !word x
  | 'd' => Char.isDigit
  | 'D' => fun x => !x.isDigit
  | 's' => Char.isWhitespace
  | 'S' => fun x => !x.isWhitespace
  | 'n' => (· == '\n')
  | 't' => (· == '\t')
  | 'r' => (· == '\r')
  | c => literal ic c

def classBody (ic : Bool) : Chars → List Pred → Option (Pred × Chars)
  | [], _ => none
  | ']' :: cs, preds =>
    if preds.isEmpty then classBody ic cs [literal ic ']']
    else some (fun x => preds.any (· x), cs)
  | '\\' :: c :: cs, preds => classBody ic cs (escapePred ic c :: preds)
  | a :: '-' :: b :: cs, preds =>
    if b == ']' then some (fun x => literal ic a x || x == '-' || preds.any (· x), cs)
    else
      let between := fun x => foldCase ic a <= foldCase ic x && foldCase ic x <= foldCase ic b
      classBody ic cs (between :: preds)
  | c :: cs, preds => classBody ic cs (literal ic c :: preds)

def charClass (ic : Bool) (cs : Chars) : Option (Pred × Chars) := do
  if cs.head? == some '^' then
    let (p, rest) ← classBody ic (cs.drop 1) []
    return (fun c => !p c, rest)
  classBody ic cs []

def advance (s : Array Char) (p : Pred) : Matcher :=
  fun ps => ps.filterMap fun i =>
    match s[i]? with
    | some c => if p c then some (i+1) else none
    | none => none

def atom (s : Array Char) (ic : Bool) : Chars → Option (Matcher × Chars)
  | [] | ['\\'] | '*' :: _ | '+' :: _ | '?' :: _ => none
  | '^' :: cs | '\\' :: 'A' :: cs => some (fun ps => ps.filter (· == 0), cs)
  | '$' :: cs | '\\' :: 'z' :: cs => some (fun ps => ps.filter (· == s.size), cs)
  | '\\' :: c :: cs =>
    if c == 'b' || c == 'B' then
      let isWord := fun i : Nat => (s[i]?).any word
      some (fun ps => ps.filter fun i =>
        (((i > 0 && isWord (i-1)) != isWord i) == (c == 'b')), cs)
    else some (advance s (escapePred ic c), cs)
  | '[' :: cs => do
    let (p, rest) ← charClass ic cs
    return (advance s p, rest)
  | '.' :: cs => some (advance s (· != '\n'), cs)
  | c :: cs => some (advance s (literal ic c), cs)

def noMatch : Matcher := fun _ => []

def compile (s : Array Char) :
    Nat → Bool → Bool → Chars → Matcher → Matcher → Option (Matcher × Chars)
  | 0, _, _, _, _, _ => none
  | n+1, nested, ic, cs, alts, seqM => do
    match cs with
    | [] => if nested then none else some (unionM alts seqM, [])
    | ')' :: rest => if nested then some (unionM alts seqM, rest) else none
    | '|' :: rest => compile s n nested ic rest (unionM alts seqM) id
    | '(' :: '?' :: 'i' :: ')' :: rest => compile s n nested true rest alts seqM
    | _ =>
      let (f, after) ← match cs with
        | '(' :: '?' :: ':' :: rest => compile s n true ic rest noMatch id
        | '(' :: '?' :: 'i' :: ':' :: rest => compile s n true true rest noMatch id
        | '(' :: rest => compile s n true ic rest noMatch id
        | rest => atom s ic rest
      let (g, rest) := quantify s.size f after
      compile s n nested ic rest alts (g ∘ seqM)

def test (pattern name : String) : Bool :=
  let chars := name.toList.toArray
  match compile chars (pattern.length+1) false false pattern.toList noMatch id with
  | some (run, _) => !(run (List.range (chars.size+1))).isEmpty
  | none => false

end Bahn.Models
