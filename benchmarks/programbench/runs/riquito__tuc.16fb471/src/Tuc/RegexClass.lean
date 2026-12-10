import Tuc.RegexSyntax
namespace Tuc.RegexClass
open Tuc.RegexSyntax

private inductive SetOp where
  | intersect | difference | symdiff

private def combine : SetOp → Pred → Pred → Pred
  | .intersect, a, b => fun n => a n && b n
  | .difference, a, b => fun n => a n && !b n
  | .symdiff, a, b => fun n => a n != b n

private structure Acc where
  items : List Pred := []
  lhs : Option (Pred × SetOp) := none

private def Acc.value (a : Acc) : Pred :=
  let rhs := match a.items with
    | [only] => only
    | xs => fun n => xs.any (fun p => p n)
  match a.lhs with
  | none => rhs
  | some (l, op) => combine op l rhs

private def setOp? (cs : Chars) (i : Nat) : Option SetOp :=
  if atC cs i != atC cs (i+1) then none else
  match atC cs i with
  | '&' => some .intersect
  | '-' => some .difference
  | '~' => some .symdiff
  | _ => none

private structure Item where
  test : Pred
  literal : Option Nat
  stop : Nat

private def asciiItem (cs : Chars) (f : Flags) (i : Nat) : Option Item := do
  if atC cs (i+1) != ':' then none else
    let j := i+2
    let neg := atC cs j == '^'
    let start := if neg then j+1 else j
    let e := skipWhile cs Char.isAlpha start
    if atC cs e != ':' || atC cs (e+1) != ']' then none else
      let p ← posix (slice cs start e)
      return ⟨negated neg (folded f p), none, e+2⟩

private def scalar (f : Flags) (n : Nat) (raw : Bool) (i stop : Nat) : Result Item :=
  if !f.unicode && n >= 128 && !raw then err i stop "Unicode not allowed here"
  else .ok ⟨folded f (· == n), some n, stop⟩

private def unclosed {α : Type} (i : Nat) : Result α := err i (i+1) "unclosed character class"

mutual
  private def bracket (cs : Chars) (f : Flags) : Nat → Nat → Result (Pred × Nat)
    | 0, i => unclosed i
    | fuel+1, i =>
      let j := skip cs f (i+1)
      let neg := atC cs j == '^'
      scan cs f fuel i (if neg then j+1 else j) neg true {}

  private def item (cs : Chars) (f : Flags) : Nat → Nat → Result Item
    | 0, i => unclosed i
    | fuel+1, i => do
      let c := atC cs i
      if c == '[' then
        if let some p := asciiItem cs f i then return p
        let (p, j) ← bracket cs f fuel i
        return ⟨p, none, j⟩
      else if c == '\\' then
        let (l, j) ← escape cs f i
        match l with
        | .literal cp raw => scalar f cp raw i j
        | .cls p => return ⟨p, none, j⟩
        | .assertion _ => err i j "invalid escape sequence found in character class"
      else scalar f c.toNat false i (i+1)

  private def scan (cs : Chars) (f : Flags) :
      Nat → Nat → Nat → Bool → Bool → Acc → Result (Pred × Nat)
    | 0, start, _, _, _, _ => unclosed start
    | fuel+1, start, pos, neg, first, acc => do
      let i := skip cs f pos
      if i >= cs.size then
        let j := skip cs f (start+1)
        let k := if neg then skip cs f (j+1) else j
        let q := skipWhile cs (· == '-') k
        let stop := if atC cs k == ']' then k+1
          else if q > k && q == cs.size then start+1 else q
        return ← err start stop "unclosed character class"
      if atC cs i == ']' && !first then
        return (negated neg acc.value, i+1)
      if !first then
        if let some op := setOp? cs i then
          return ← scan cs f fuel start (i+2) neg false {lhs := some (acc.value, op)}
      let a ← item cs f fuel i
      let j := skip cs f a.stop
      let k := skip cs f (j+1)
      if atC cs j == '-' && atC cs (j+1) != '-' && k < cs.size && atC cs k != ']' &&
          !(first && atC cs i == '-') then
        let b ← item cs f fuel k
        let msg := "invalid range boundary, must be a literal"
        let some lo := a.literal | err i a.stop msg
        let some hi := b.literal | err k b.stop msg
        if hi < lo then
          return ← err i b.stop "invalid character class range, the start must be <= the end"
        let p := folded f fun n => lo <= n && n <= hi
        scan cs f fuel start b.stop neg false {acc with items := p::acc.items}
      else scan cs f fuel start a.stop neg false {acc with items := a.test::acc.items}
end

def parse (cs : Chars) (f : Flags) (i : Nat) : Result (Pred × Nat) :=
  bracket cs f (4*(cs.size-i+1)+4) i

end Tuc.RegexClass
