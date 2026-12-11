import Amber.Pattern
import Amber.ReSyntax
namespace Amber.ReClass
open ReSyntax

private inductive Bin where
  | inter | diff | sym

private def applyBin (op : Bin) (p q : Pred) : Pred :=
  match op with
  | .inter => fun c => p c && q c
  | .diff => fun c => p c && !(q c)
  | .sym => fun c => p c != q c

private structure Item where
  test : Pred
  ch : Option Char := none

-- A class level is a left-associative chain of binary operations on
-- unions. Hold back the last item of the current union until it is
-- clear whether the next token starts a character range.
private structure Level where
  invert : Bool := false
  first : Bool := true
  lhs : Option (Bin × Pred) := none
  pieces : List Pred := []
  last : Option Item := none
  lo : Option Char := none

private def unionPred : List Pred → Pred
  | [] => fun _ => false
  | [p] => p
  | ps => fun c => ps.any (· c)

private def pieces (l : Level) : List Pred :=
  match l.last with
  | none => l.pieces
  | some i => i.test :: l.pieces

private def finish (l : Level) : Pred :=
  let rhs := unionPred (pieces l)
  match l.lhs with
  | none => rhs
  | some (op, p) => applyBin op p rhs

private def pushOp (l : Level) (op : Bin) : Option Level :=
  if l.lo.isSome then none else
  some { invert := l.invert, first := false, lhs := some (op, finish l) }

private def pushItem (f : Flags) (l : Level) (i : Item) : Option Level := do
  match l.lo with
  | some low =>
    let high ← i.ch
    if low > high then none else
      let p := foldPred f (fun c => low ≤ c && c ≤ high)
      return { l with first := false, lo := none, last := none, pieces := p :: l.pieces }
  | none =>
    return { l with first := false, last := some i, pieces := pieces l }

private def charItem (f : Flags) (c : Char) (byte := false) : Option Item := do
  if !f.unicode && !byte && c.toNat ≥ 128 then none
  else return ⟨literal f c, some c⟩

private def posixPred : String → Option Pred
  | "alnum" => some fun c => asciiAlpha c || asciiDigit c
  | "alpha" => some asciiAlpha
  | "ascii" => some fun c => c.toNat < 128
  | "blank" => some fun c => c == ' ' || c == '\t'
  | "cntrl" => some fun c => c.toNat < 32 || c.toNat == 127
  | "digit" => some asciiDigit
  | "graph" => some fun c => '!' ≤ c && c ≤ '~'
  | "lower" => some fun c => 'a' ≤ c && c ≤ 'z'
  | "print" => some fun c => ' ' ≤ c && c ≤ '~'
  | "punct" => some fun c => '!' ≤ c && c ≤ '~' && !asciiAlpha c && !asciiDigit c
  | "space" => some asciiSpace
  | "upper" => some fun c => 'A' ≤ c && c ≤ 'Z'
  | "word" => some fun c => asciiAlpha c || asciiDigit c || c == '_'
  | "xdigit" => some fun c => asciiDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  | _ => none

private def posix? (f : Flags) (cs : List Char) : Option (Item × List Char) := do
  let ':' :: cs := cs | none
  let (name, rest) ← through ':' cs
  let ']' :: tail := rest | none
  let (neg, name) := match name with
    | '^' :: xs => (true, xs)
    | xs => (false, xs)
  let p ← posixPred (String.ofList name)
  return (⟨polar neg (foldPred f p), none⟩, tail)

private def openLevel (f : Flags) (cs : List Char) : Level × List Char :=
  let (inv, rest) := match skip f cs with
    | '^' :: tail => (true, skip f tail)
    | rest => (false, rest)
  match rest with
  | '-' :: tail =>
    ({ invert := inv, first := false, pieces := [literal f '-'] }, tail.dropWhile (· == '-'))
  | _ => ({ invert := inv }, rest)

private def binAt : Char → List Char → Option Bin
  | '&', '&' :: _ => some .inter
  | '-', '-' :: _ => some .diff
  | '~', '~' :: _ => some .sym
  | _, _ => none

private def run (f : Flags) : Nat → List Char → Level → List Level → Option (Pred × List Char)
  | 0, _, _, _ => none
  | fuel + 1, cs, l, stack => do
    let c :: rest := skip f cs | none
    if c == ']' && !l.first then
      if l.lo.isSome then none else
        let p := polar l.invert (finish l)
        match stack with
        | [] => return (p, rest)
        | outer :: ss =>
          let outer ← pushItem f outer ⟨p, none⟩
          run f fuel rest outer ss
    else if let some op := binAt c rest then
      let l ← pushOp l op
      run f fuel (rest.drop 1) l stack
    else if c == '-' && l.last.isSome && (skip f rest).head? != some ']' then
      let low ← l.last.bind Item.ch
      run f fuel rest { l with lo := some low, last := none } stack
    else if c == '[' then
      if let some (i, tail) := posix? f rest then
        let l ← pushItem f l i
        run f fuel tail l stack
      else
        let (inner, tail) := openLevel f rest
        run f fuel tail inner (l :: stack)
    else
      let (i, tail) ← if c == '\\' then do
        let (esc, tail) ← escape f rest
        match esc with
        | .cls p => pure (⟨p, none⟩, tail)
        | .lit ch byte => do
          let i ← charItem f ch byte
          pure (i, tail)
        | .anchor _ => none
      else do
        let i ← charItem f c
        pure (i, rest)
      let l ← pushItem f l i
      run f fuel tail l stack

-- Input begins after the opening bracket. Every iteration consumes at
-- least one character; an outer parse's remaining step budget suffices.
def parseClass (f : Flags) (fuel : Nat) (cs : List Char) : Option (Pattern.Expr × List Char) := do
  let (inner, rest) := openLevel f cs
  let (p, tail) ← run f fuel rest inner []
  let e ← safeAtom f p
  return (e, tail)

end Amber.ReClass
