import Rich.Types
namespace Rich.Summary

open Rich.Types

private abbrev Chars := List Char

private def hspace (c : Char) : Bool := c == ' ' || c == '\t'

private def field (s : Chars) : Chars × Chars :=
  s.span (fun c => !hspace c)

-- Leave the separator after the package untouched: each marker renders it differently.
private def packageField (tail : Chars) : Option (Chars × Chars) := do
  guard (tail.head?.any hspace)
  let (pkg, rest) := field (tail.dropWhile hspace)
  guard (!pkg.isEmpty)
  return (pkg, rest)

private def noTests (s : Chars) : Bool :=
  s == "[no test files]".toList || s == "[no tests to run]".toList

-- A time field need not end in "s" (e.g. "234" and "1haha").
private def timeField (cs : Chars) : Bool :=
  let numeric := fun c : Char => c.isDigit || c == '.'
  let (pre, tail) := cs.span numeric
  if pre.isEmpty then false
  else if tail.isEmpty then pre.length ≥ 2 && pre.getLast?.any Char.isDigit
  else tail.all (fun c => c.isAlphanum || c == '_')

private def literal (p : String) (s : Chars) : Option Chars :=
  if p.toList.isPrefixOf s then some (s.drop p.length) else none

-- Keep both sides of the decimal as written, including leading zeros.
private def coverageFields (s : Chars) : Option (String × String × Chars) := do
  let s ← literal "coverage: " s
  let (w, rest) := s.span Char.isDigit
  let '.' :: s := rest | none
  let (f, rest) := s.span Char.isDigit
  guard (!w.isEmpty && !f.isEmpty)
  let rest ← literal "% of statements" rest
  return (String.ofList w, String.ofList f, rest)

private def okBody (pkg tail : Chars) : Option String := do
  let name := String.ofList pkg
  if tail.isEmpty then return name ++ "\n "
  if (tail.getLast?.any hspace) && (tail.contains ']') then return ← none
  let s := (tail.reverse.dropWhile hspace).reverse.dropWhile hspace
  let (first, rest) := field s
  let s := if timeField first || first == "(cached)".toList then rest.dropWhile hspace else s
  if let some nums := literal "coverage:" s then
    let (space,t) := nums.span hspace
    guard (!space.isEmpty)
    let (w, f, rest) ← coverageFields ("coverage: ".toList ++ t)
    guard (rest.isEmpty || (rest.head?.any hspace && noTests (rest.dropWhile hspace)))
    return name ++ " coverage:" ++ String.ofList space ++ w ++ "." ++ f ++ "% of statements"
  guard (s.isEmpty || noTests s)
  return name ++ " "

private def standalone (c : Config) (s : Chars) : Option (Kind × String) := do
  let s := if " of statement".toList.isSuffixOf s then s ++ ['s'] else s
  let (w, f, rest) ← coverageFields s
  guard (rest.isEmpty && f.length == 1)
  let whole ← w.toNat?
  let digit ← f.toNat?
  let pct : Float := OfScientific.ofScientific (whole * 10 + digit) true 1
  let filled := min 10 (whole / 10)
  let bar := String.ofList (List.replicate filled '#' ++ List.replicate (10 - filled) '_')
  return (if pct >= c.coverThreshold then .covered else .uncovered, w ++ "." ++ f ++ "% [" ++ bar ++ "]")

def summary (c : Config) (ln : String) : Option (Kind × String) :=
  match ln.toList with
  | 'o' :: 'k' :: tail => do
    if !tail.isEmpty && tail.all hspace then return (.pass, "\n ")
    let (pkg, rest) ← packageField tail
    return (.pass, ← okBody pkg rest)
  | 'F' :: 'A' :: 'I' :: 'L' :: tail => do
    let (_, rest) ← packageField tail
    let s := rest.dropWhile hspace
    let (t, extra) := field s
    guard (s == "[build failed]".toList || (timeField t && extra.isEmpty))
    return (.fail, String.ofList tail)
  | '?' :: tail => do
    let (pkg, rest) ← packageField tail
    guard (noTests (rest.dropWhile hspace))
    return (.skip, String.ofList (pkg ++ rest))
  | s => standalone c s

end Rich.Summary
