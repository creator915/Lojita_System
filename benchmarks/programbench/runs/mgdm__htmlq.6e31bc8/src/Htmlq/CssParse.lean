import Htmlq.Types
import Htmlq.CssLex
namespace Htmlq.CssParse

open Htmlq.Types Htmlq.CssLex

inductive AttrOp where
  | present | eq | includes | dash | starts | ends | contains
  deriving BEq, Repr, Inhabited

inductive CaseMode where
  | auto | sensitive | insensitive
  deriving BEq, Repr, Inhabited

inductive Atom where
  | tag (emptyNS : Bool) (key : Option String)
  | id (value : String)
  | cls (value : String)
  | attr (anyNS : Bool) (key : String) (op : AttrOp) (value : String) (mode : CaseMode)
  | root | empty | link | never
  | nth (ofType fromEnd : Bool) (a b : Int)
  | only (ofType : Bool)
  deriving Repr, Inhabited

structure TestAtom where
  atom : Atom
  negated : Bool := false
  deriving Repr, Inhabited

abbrev Compound := List TestAtom

inductive Rel where
  | descendant | child | adjacent | sibling
  deriving Repr, Inhabited

structure Complex where
  subject : Compound
  -- From the subject toward the left, each hop names its required compound.
  left : List (Rel × Compound)
  deriving Repr, Inhabited

abbrev Selectors := List Complex
private abbrev Tokens := List Token

private def skip (ts : Tokens) := ts.dropWhile (· == .gap)

-- EOF implicitly closes blocks, but an unexpected token never does.
private def close (mark : Char) (ts : Tokens) : Option Tokens :=
  match skip ts with
  | [] => some []
  | .sym c :: xs => if c == mark then some xs else none
  | _ => none

private def startsType : Tokens → Bool
  | .name _ :: _ | .sym '*' :: _ | .sym '|' :: _ => true
  | _ => false

private def localTag (emptyNS : Bool) : Tokens → Option (Atom × Tokens)
  | .sym '*' :: xs => some (.tag emptyNS none, xs)
  | .name s :: xs => some (.tag emptyNS (some s), xs)
  | _ => none

private def parseTag : Tokens → Option (Atom × Tokens)
  | .sym '|' :: xs => localTag true xs
  | .sym '*' :: .sym '|' :: xs => localTag false xs
  | .name _ :: .sym '|' :: _ => none -- no prefix bindings in a query
  | ts => localTag false ts

private def attrKey : Tokens → Option (Bool × String × Tokens)
  | .sym '*' :: .sym '|' :: .name s :: xs => some (true, s, xs)
  | .sym '|' :: .name s :: xs => some (false, s, xs)
  | .name s :: xs => some (false, s, xs)
  | _ => none

private def attrOperator : Tokens → Option (AttrOp × Tokens)
  | .sym '=' :: xs => some (.eq, xs)
  | .attrOp '~' :: xs => some (.includes, xs)
  | .attrOp '|' :: xs => some (.dash, xs)
  | .attrOp '^' :: xs => some (.starts, xs)
  | .attrOp '$' :: xs => some (.ends, xs)
  | .attrOp '*' :: xs => some (.contains, xs)
  | _ => none

private def attrMode : Tokens → Option (CaseMode × Tokens)
  | .name m :: xs =>
    match lower m with
    | "i" => some (.insensitive, xs)
    | "s" => some (.sensitive, xs)
    | _ => none
  | xs => some (.auto, xs)

private def parseAttr (ts : Tokens) : Option (Atom × Tokens) := do
  let (anyNS, key, rest) ← attrKey (skip ts)
  if let some tail := close ']' rest then
    return (.attr anyNS key .present "" .auto, tail)
  let (op, rhs) ← attrOperator (skip rest)
  let (value, xs) ← match skip rhs with
    | .name s :: xs | .quoted s :: xs => some (s, xs)
    | _ => none
  let (mode, tail) ← attrMode (skip xs)
  let more ← close ']' tail
  return (.attr anyNS key op value mode, more)

private def pseudo (s : String) : Option Atom :=
  match lower s with
  | "root" | "scope" => some .root
  | "empty" => some .empty
  | "any-link" | "link" => some .link
  | "hover" | "active" | "focus" | "enabled" | "disabled" | "checked" |
    "visited" | "indeterminate" => some .never
  | "first-child" => some (.nth false false 0 1)
  | "last-child" => some (.nth false true 0 1)
  | "only-child" => some (.only false)
  | "first-of-type" => some (.nth true false 0 1)
  | "last-of-type" => some (.nth true true 0 1)
  | "only-of-type" => some (.only true)
  | _ => none

-- The signs and whitespace in An+B are significant at token boundaries:
-- +n and n + 2 are valid, but + n and n + -2 are not.
private def nthOffset : Tokens → Option Int
  | [] => some 0
  | [.num v true] => some v
  | [.sym '+', .num v false] => some v
  | [.sym '-', .num v false] => some (-v)
  | _ => none

private def nthUnit (a : Int) (u : String) (tail : Tokens) : Option (Int × Int) := do
  let xs := tail.filter (· != .gap)
  match (lower u).toList with
  | ['n'] => return (a, ← nthOffset xs)
  | ['n', '-'] =>
    let [.num b false] := xs | none
    return (a, -b)
  | 'n' :: '-' :: ds =>
    guard xs.isEmpty
    let b ← (String.ofList ds).toNat?
    return (a, -(b : Int))
  | _ => none

private def nthFormula (ts : Tokens) : Option (Int × Int) :=
  match skip ts with
  | .num b _ :: xs => if (skip xs).isEmpty then some (0, b) else none
  | .dim a u :: xs => nthUnit a u xs
  | .sym '+' :: .name u :: xs => nthUnit 1 u xs
  | .name s :: xs =>
    match lower s with
    | "odd" => if (skip xs).isEmpty then some (2, 1) else none
    | "even" => if (skip xs).isEmpty then some (2, 0) else none
    | u => match u.toList with
      | '-' :: cs => nthUnit (-1) (String.ofList cs) xs
      | _ => nthUnit 1 u xs
  | _ => none

private def parseNth (s : String) (ts : Tokens) : Option (Atom × Tokens) := do
  let (ofType, fromEnd) ← match lower s with
    | "nth-child" => some (false, false)
    | "nth-last-child" => some (false, true)
    | "nth-of-type" => some (true, false)
    | "nth-last-of-type" => some (true, true)
    | _ => none
  let (args, tail) := ts.span (· != .sym ')')
  let (a, b) ← nthFormula args
  return (.nth ofType fromEnd a b, tail.drop 1)

-- Non-type simple selectors except negation. Keeping this separate makes
-- nested :not and compound/list/combinator arguments unrepresentable.
private def qualifier : Tokens → Option (Atom × Tokens)
  | .hashId s :: xs => some (.id s, xs)
  | .sym '.' :: .name s :: xs => some (.cls s, xs)
  | .sym '[' :: xs => parseAttr xs
  | .sym ':' :: .name s :: xs => do return (← pseudo s, xs)
  | .sym ':' :: .fnName s :: xs => parseNth s xs
  | _ => none

private def testQualifier (ts : Tokens) : Option (TestAtom × Tokens) := do
  if let .sym ':' :: .fnName s :: xs := ts then
    if lower s == "not" then
      let arg := skip xs
      let (a, tail) ← if startsType arg then parseTag arg else qualifier arg
      let more ← close ')' tail
      return (⟨a, true⟩, more)
  let (a, xs) ← qualifier ts
  return (⟨a, false⟩, xs)

private def startsQualifier : Tokens → Bool
  | .hashId _ :: _ | .sym '.' :: _ | .sym '[' :: _ | .sym ':' :: _ => true
  | _ => false

private def quals : Nat → Tokens → Compound → Option (Compound × Tokens)
  | 0, _, _ => none
  | k+1, ts, acc => do
    if startsQualifier ts then
      let (q, xs) ← testQualifier ts
      quals k xs (q :: acc)
    else
      guard (!acc.isEmpty)
      return (acc.reverse, ts)

private def compound (limit : Nat) (ts : Tokens) : Option (Compound × Tokens) := do
  if startsType ts then
    let (a, xs) ← parseTag ts
    quals limit xs [⟨a, false⟩]
  else quals limit ts []

private def chain (limit : Nat) : Nat → Tokens → List (Rel × Compound) → Selectors → Option Selectors
  | 0, _, _, _ => none
  | k+1, ts, left, done_ => do
    let (c, raw) ← compound limit ts
    match skip raw with
    | [] => return (⟨c, left⟩ :: done_).reverse
    | .sym ',' :: xs => chain limit k (skip xs) [] (⟨c, left⟩ :: done_)
    | .sym '>' :: xs => chain limit k (skip xs) ((.child, c) :: left) done_
    | .sym '+' :: xs => chain limit k (skip xs) ((.adjacent, c) :: left) done_
    | .sym '~' :: xs => chain limit k (skip xs) ((.sibling, c) :: left) done_
    | xs =>
      guard (raw.head? == some .gap)
      chain limit k xs ((.descendant, c) :: left) done_

def parse (s : String) : Option Selectors := do
  let ts ← tokenize s
  let limit := ts.length + 1
  chain limit limit (skip ts) [] []

end Htmlq.CssParse

