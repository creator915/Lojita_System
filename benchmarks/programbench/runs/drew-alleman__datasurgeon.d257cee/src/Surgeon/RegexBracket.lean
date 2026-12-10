import Surgeon.RegexChar
import Surgeon.RegexSyntax
namespace Surgeon.RegexBracket
open Surgeon.RegexChar Surgeon.RegexSyntax

private inductive SetOp | union | intersect | minus | xor

private def combine (op : SetOp) (p : Pred) (c : Char) (acc : Bool) : Bool :=
  match op with
  | .union => acc || p c
  | .intersect => acc && p c
  | .minus => acc && !(p c)
  | .xor => acc != p c

private structure Frame where
  startPos : Nat
  neg : Bool
  first : Bool := true
  atoms : List Pred := []
  op : SetOp := .union
  doneRev : List (SetOp × Pred) := []

private def Frame.operand (f : Frame) : Pred :=
  match f.atoms with
  | [] => fun _ => false
  | [p] => p
  | ps => fun c => ps.any (fun p => p c)

private def Frame.finish (f : Frame) : Pred :=
  if f.doneRev.isEmpty then markSet f.neg f.operand
  else
    let ops := ((f.op, f.operand) :: f.doneRev).reverse
    markSet f.neg (fun c => ops.foldl (fun acc ⟨op, p⟩ => combine op p c acc) false)

private def enter (i : Nat) : M Frame := do
  trivia
  let neg := (← peek) == some '^'
  if neg then advance
  return {startPos := i, neg}

private def atomPred (i : Nat) (item : Item) : M Pred := do
  match item with
  | .literal c => return folded (← flags) (· == c)
  | .chars p => return p
  | .check _ => bad i "invalid assertion in character class"

private def posixItem (i : Nat) : M Item := do
  advance 2
  let neg := (← peek) == some '^'
  if neg then advance
  let name ← takeWhileP asciiAlpha
  if (← peek) != some ':' || (← peek 1) != some ']' then
    return ← bad i "invalid ASCII character class"
  advance 2
  let some p := posix name | bad i "unrecognized ASCII character class"
  if neg && !(← flags).unicode then return ← badSpan i (← pos) "pattern can match invalid UTF-8"
  return .chars (markSet neg (folded (← flags) p))

private def ordinary : M Item := do
  let i ← pos
  let some c ← peek | bad i "unclosed character class"
  advance
  if c == '\\' then escape i true else
    if !(← flags).unicode && c.toNat ≥ 128 then return ← bad i "Unicode not allowed here"
    return .literal c

-- The left operand has already been read. A single trailing '-' is literal;
-- a doubled '--' belongs to the enclosing difference expression.
private def pushItem (f : Frame) (startPos : Nat) (item : Item) : M Frame := do
  trivia
  let i ← pos
  if (← peek) == some '-' && (← peek 1) != some '-' then
    advance
    trivia
    let stop ← peek
    if stop.isSome && stop != some ']' then
      let .literal a := item | badSpan startPos i "invalid range boundary, must be a literal"
      if stop == some '[' then return ← bad i "invalid range boundary, must be a literal"
      let endpoint ← pos
      let .literal b ← ordinary | badSpan endpoint (← pos) "invalid range boundary, must be a literal"
      if b < a then return ← badSpan startPos (← pos) "invalid character class range, the start must be <= the end"
      let p := folded (← flags) (fun c => a <= c && c <= b)
      return {f with first := false, atoms := p :: f.atoms}
    else modify fun s => {s with i}
  let p ← atomPred i item
  return {f with first := false, atoms := p :: f.atoms}

private def setOp : Option Char → Option SetOp
  | some '&' => some .intersect
  | some '-' => some .minus
  | some '~' => some .xor
  | _ => none

private def parseLoop : Nat → Frame → List Frame → Nat → M Pred
  | 0, f, _, _ => bad f.startPos "unclosed character class"
  | fuel+1, f, stack, depth => do
    trivia
    let i ← pos
    let c ← peek
    if c.isNone then return ← bad f.startPos "unclosed character class"
    if c == some ']' && !f.first then
      advance
      let p := f.finish
      if !(← flags).unicode && p (Char.ofNat 255) then
        return ← badSpan f.startPos (← pos) "pattern can match invalid UTF-8"
      match stack with
      | [] => return p
      | parent :: rest => return ← parseLoop fuel (← pushItem parent f.startPos (.chars p)) rest (depth-1)
    if !f.first && c == (← peek 1) then
      if let some op := setOp c then
        advance 2
        let g := {f with atoms := [], op, doneRev := (f.op, f.operand) :: f.doneRev}
        return ← parseLoop fuel g stack depth
    if c == some '[' then
      if (← peek 1) == some ':' then
        return ← parseLoop fuel (← pushItem f i (← posixItem i)) stack depth
      if depth >= 250 then return ← bad i "character class nesting limit exceeded"
      advance
      return ← parseLoop fuel (← enter i) (f :: stack) (depth+1)
    parseLoop fuel (← pushItem f i (← ordinary)) stack depth

-- Called immediately after '['.
def parseClass (i : Nat) : M Pred := do
  let f ← enter i
  parseLoop ((← get).chars.size - i + 1) f [] 1

end Surgeon.RegexBracket
