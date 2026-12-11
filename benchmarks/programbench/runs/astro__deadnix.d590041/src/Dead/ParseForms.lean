import Dead.Types
import Dead.ParseBase
namespace Dead.ParseForms

open Dead.Types Dead.ParseBase

/-- At an interpolation opener, read its expression and consume *its* closer.
    The embedded expression keeps its own range, not the surrounding braces. -/
def interpolation (expr : P Node) : P Node := do
  let _ ← pop
  let e ← expr
  need "#endInterp"
  return e

def stringParts (expr : P Node) : Nat → List Node → P (List Node)
  | 0, cs => pure cs.reverse
  | n+1, cs => do
    let k ← peek
    if k == "#part" then
      let _ ← pop
      stringParts expr n cs
    else if k == "${" then
      let e ← interpolation expr
      stringParts expr n (e :: cs)
    else return cs.reverse

def quoted (expr : P Node) : P Node := do
  let t ← pop
  let cs ← stringParts expr (← remaining) []
  if (← peek) != "#endStr" then
    let _ ← syncTo ["#endStr", "#part", "${"]
  need "#endStr"
  finish .group t cs

/-- Unlike a string, a path has no end token. A whitespace gap before a
    second path starts a new expression (e.g. in a list or application). -/
def pathTail (expr : P Node) : Nat → List Node → P (List Node)
  | 0, cs => pure cs.reverse
  | n+1, cs => do
    if (← here).start != (← lastEnd) then return cs.reverse
    let k ← peek
    if k == "${" then
      let e ← interpolation expr
      pathTail expr n (e :: cs)
    else if k == "#path" then
      let _ ← pop
      pathTail expr n cs
    else return cs.reverse

def pathLiteral (expr : P Node) : P Node := do
  let t ← pop
  let cs ← pathTail expr (← remaining) []
  finish .group t cs

def attrName (expr : P Node) : P Node := do
  let k ← peek
  if idKey k then return leaf .attr (← pop)
  if k == "#str" then return ← quoted expr
  if k == "${" then
    let t ← here
    let e ← interpolation expr
    return ← finish .group t [e]
  if ← syncTo ["#id", "or"] then return leaf .attr (← pop)
  return leaf .group (← here)

def attrPath (expr : P Node) : P (List Node) := do
  let a ← attrName expr
  let bs ← collect (do return (← peek) == ".") (do let _ ← pop; attrName expr)
  return a :: bs

def inheritance (expr : P Node) : P Node := do
  let t ← pop
  let src ← if (← peek) == "(" then do
    let par ← pop
    let e ← expr
    need ")"
    let f ← finish .fromExpr par [e]
    pure [f]
  else pure []
  let ns ← collect (do let k ← peek; return k != ";" && k != "#eof") (attrName expr)
  if (← peek) == "#eof" then eofError
  need ";"
  finish .inheritB t (src ++ ns)

def binding (expr : P Node) : P Node := do
  if (← peek) == "inherit" then return ← inheritance expr
  let t ← here
  let ns ← attrPath expr
  need "="
  let rhs ← expr
  need ";"
  finish .bind t (ns ++ [rhs])

/-- Consume through the matching `in` or `}`. The set loop itself reports
    an unexpected EOF if a preceding recovery swallowed its delimiter. -/
def entries (expr : P Node) (endKey : String) : P (List Node) := do
  let xs ← collect (do let k ← peek; return k != "#eof" && k != endKey) (binding expr)
  closeDelim endKey
  return xs

def isPattern : P Bool := do
  let k₁ ← peek 1
  let k₂ ← peek 2
  return (k₁ == "..." && k₂ == "}") || (k₁ == "}" && (k₂ == ":" || k₂ == "@")) ||
    (k₁ == "#id" && (k₂ == "," || k₂ == "?" || k₂ == "}"))

def isLambda : P Bool := do
  let k ← peek
  if k == "{" then return ← isPattern
  let k₁ ← peek 1
  return k == "#id" && (k₁ == ":" || k₁ == "@")

def formal (expr : P Node) : P Node := do
  let t ← pop
  if ← ifToken "?" then
    let e ← expr
    return ← finish .field t [e]
  return leaf .field t

def formals (expr : P Node) : Nat → List Node → P (List Node)
  | 0, xs => do eofError; return xs.reverse
  | n+1, xs => do
    let k ← peek
    if k == "#eof" then eofError; return xs.reverse
    if ← ifToken "}" then return xs.reverse
    if ← ifToken "..." then need "}"; return xs.reverse
    if k != "#id" then
      if !(← syncTo ["}", "...", "#id"]) then return xs.reverse
      formals expr n xs
    else
      let f ← formal expr
      if ← ifToken "," then
        if !(← syncTo ["}", "...", "#id"]) then return (f :: xs).reverse
        formals expr n (f :: xs)
      else need "}"; return (f :: xs).reverse

def lambda (expr : P Node) : P Node := do
  let t ← here
  let firstId := idKey (← peek)
  if firstId && (← peek 1) == ":" then
    let a := leaf .arg (← pop)
    let _ ← pop
    let body ← expr
    return ← finish .lambda t [a, body]
  let before ← if firstId then do
    let a := leaf .alias (← pop)
    need "@"
    pure [a]
  else pure []
  need "{"
  let fs ← formals expr (← remaining) []
  let afterArg ← if (← peek) == "@" then do
    let atTok ← pop
    let _ ← syncTo ["#id"]
    let a := leaf .alias (← pop)
    if firstId then note ("unexpected double bind at " ++ spanText atTok.start (← lastEnd))
    pure [a]
  else pure []
  need ":"
  let body ← expr
  finish .lambda t (before ++ fs ++ afterArg ++ [body])

end Dead.ParseForms

