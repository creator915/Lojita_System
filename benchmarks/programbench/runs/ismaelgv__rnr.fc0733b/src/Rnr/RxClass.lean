import Rnr.RxBase
import Rnr.RxEscape
namespace Rnr.RxClass

open Rnr.RxBase Rnr.RxEscape

inductive SetOp where | inter | minus | xor

structure Frame where
  start : Nat
  headEnd : Nat
  negate : Bool
  parts : List Pred := []
  pending : Option (Pred × SetOp) := none

def result (fr : Frame) : Pred :=
  let u := fun c => fr.parts.any (fun p => p c)
  match fr.pending with
  | none => u
  | some (p, .inter) => fun c => p c && u c
  | some (p, .minus) => fun c => p c && !(u c)
  | some (p, .xor) => fun c => p c != u c

def startFrame (s : Input) (f : Flags) (i : Nat) : Frame × Nat := Id.run do
  let a := skip f.verbose s (i+1)
  let neg := atChar s a == '^'
  let b := if neg then skip f.verbose s (a+1) else a
  let mut j := b
  let mut ps : List Pred := []
  if atChar s b == '-' then
    for _ in [:s.size - b] do
      if atChar s j != '-' then break
      j := skip f.verbose s (j+1)
    ps := [(· == '-')]
  else if atChar s b == ']' then
    j := skip f.verbose s (b+1)
    ps := [(· == ']')]
  let headEnd := if j ≥ s.size && atChar s b == '-' then i+1 else j
  return (⟨i, headEnd, neg, ps, none⟩, j)

def posixNamed (s : Input) (f : Flags) (i : Nat) : Option (Pred × Nat) := do
  if atChar s (i+1) != ':' then none else
  let neg := atChar s (i+2) == '^'
  let j := if neg then i+3 else i+2
  let k := adv s j Char.isAlpha
  if atChar s k != ':' || atChar s (k+1) != ']' then none else
  let base ← asciiClass (part s j k)
  let p := foldPred f base
  return (if neg then (fun c => !(p c)) else p, k+2)

def plain (s : Input) (f : Flags) (i : Nat) : Parse (Item × Nat) :=
  if atChar s i == '\\' then escaped f s i true
  else if f.validate && !f.unicode && (atChar s i).toNat ≥ 128 then bad i (i+1) noUnicode
  else pure (.literal (atChar s i), i+1)

def atomAt (s : Input) (f : Flags) (i : Nat) : Parse (Pred × Nat) := do
  let (left,j) ← plain s f i
  let dash := skip f.verbose s j
  let right := skip f.verbose s (dash+1)
  if atChar s dash == '-' && right < s.size && atChar s right != ']' && atChar s right != '-' then
    let (rt,k) ← plain s f right
    let .literal lo := left | return ← bad i j "invalid range boundary, must be a literal"
    let .literal hi := rt | return ← bad right k "invalid range boundary, must be a literal"
    if lo > hi then return ← bad i k "invalid character class range, the start must be <= the end"
    return (foldPred f (inRange lo hi), k)
  else
    match left with
    | .literal c => return (foldPred f (· == c), j)
    | .chars p _ => return (p, j)
    | .assertion _ => bad i j "invalid escape sequence found in character class"

def setOp? (s : Input) (i : Nat) : Option SetOp :=
  if atChar s (i+1) != atChar s i then none else
  match atChar s i with
  | '-' => some .minus
  | '&' => some .inter
  | '~' => some .xor
  | _ => none

def scan (s : Input) (f : Flags) : Nat → Nat → Frame → List Frame → Parse (Pred × Nat)
  | 0, _, fr, _ => bad fr.start fr.headEnd "unclosed character class"
  | fuel+1, ix, fr, stk => do
    let i := skip f.verbose s ix
    if i ≥ s.size then return ← bad fr.start fr.headEnd "unclosed character class"
    let c := atChar s i
    if c == ']' then
      let pred := result fr
      let p := if fr.negate then (fun c => !(pred c)) else pred
      if f.validate && !f.unicode && p (Char.ofNat 128) then return ← bad fr.start (i+1) invalidUtf
      match stk with
      | [] => return (p,i+1)
      | outer :: rest => scan s f fuel (i+1) {outer with parts := p :: outer.parts} rest
    else if c == '[' then
      if let some (p,j) := posixNamed s f i then
        scan s f fuel j {fr with parts := p :: fr.parts} stk
      else
        let (inner,j) := startFrame s f i
        scan s f fuel j inner (fr :: stk)
    else if let some op := setOp? s i then
      scan s f fuel (i+2) {fr with parts := [], pending := some (result fr, op)} stk
    else
      let (p,j) ← atomAt s f i
      scan s f fuel j {fr with parts := p :: fr.parts} stk

def parseClass (s : Input) (f : Flags) (i : Nat) : Parse (Pred × Nat) :=
  let (fr,j) := startFrame s f i
  scan s f (s.size-i+1) j fr []

end Rnr.RxClass
