import FdFind.CharSets
import FdFind.PatternInput
import FdFind.RegexAtom
namespace FdFind.RegexClass
open FdFind.CharSets FdFind.PatternInput FdFind.RegexAtom

private structure Frame where
  opening : Nat
  neg : Bool
  first : Bool := true
  unionPart : Pred := fun _ => false
  leftPart : Option (Char × Pred) := none

private def newFrame (a : Source) (i : Nat) (f : Flags) : Frame × Nat :=
  let j := skipSpace a (i+1) f
  let neg := atChar a j '^'
  (⟨i,neg,true,fun _ => false,none⟩, if neg then j+1 else j)

private def Frame.combine (frame : Frame) : Pred :=
  let q := frame.unionPart
  match frame.leftPart with
  | none => q
  | some ('&',p) => fun c => p c && q c
  | some ('-',p) => fun c => p c && !q c
  | some (_,p) => fun c => p c != q c

private def Frame.insert (frame : Frame) (p : Pred) : Frame :=
  let q := frame.unionPart
  { frame with first := false, unionPart := fun c => q c || p c }

private def posixAtom? (a : Source) (i : Nat) (f : Flags) : Option (Pred × Nat) := do
  if !atChar a (i+1) ':' then none else
    let neg := atChar a (i+2) '^'
    let j := if neg then i+3 else i+2
    let k := scan a j Char.isAlpha
    if !atChar a k ':' || !atChar a (k+1) ']' then none else
      let p ← posix? (segment a j k)
      let p := f.fold p
      return ((if neg then fun c => !p c else p), k+2)

private def unclosed {α : Type} (i : Nat) : Parsed α := bad i (i+1) "unclosed character class"

private def rangeErr {α : Type} (i j : Nat) : Parsed α :=
  bad i j "invalid range boundary, must be a literal"

-- Consume an optional range suffix on an already parsed item. A set-valued
-- escape is valid in a union, but not as an endpoint of a scalar interval.
private def insertAtom (a : Source) (f : Flags) (frame : Frame) (i : Nat)
    (atom : Item) (j : Nat) : Parsed (Frame × Nat) := do
  let k := skipSpace a j f
  let next := skipSpace a (k+1) f
  if atChar a k '-' && !atChar a (k+1) '-' && next < a.size && !atChar a next ']' then
    let .scalar lo := atom | rangeErr i j
    let some c := peek a next | unclosed frame.opening
    if c == '[' then rangeErr next (next+1)
    else
      let (hi,endAt) ← if c == '\\' then escape a next f true else pure (.scalar c,next+1)
      let .scalar hi := hi | rangeErr next endAt
      if hi < lo then bad i endAt "invalid character class range, the start must be <= the end"
      else return (frame.insert (f.fold (fun ch => lo ≤ ch && ch ≤ hi)), endAt)
  else
    match atom with
    | .scalar c => return (frame.insert (f.lit c), j)
    | .set p => return (frame.insert p, j)
    | .assertion _ => bad i j "invalid escape sequence found in character class"

def parse (a : Source) (i : Nat) (f : Flags) : Parsed (Pred × Nat) :=
  let (cur,j) := newFrame a i f
  loop (a.size-i+1) j cur []
where
  loop : Nat → Nat → Frame → List Frame → Parsed (Pred × Nat)
    | 0, _, cur, _ => unclosed cur.opening
    | fuel+1, raw, cur, stack => do
      let j := skipSpace a raw f
      let some c := peek a j | unclosed cur.opening
      if c == ']' && !cur.first then
        let q := cur.combine
        let p : Pred := if cur.neg then fun ch => !q ch else q
        match stack with
        | [] => return (p,j+1)
        | outer::more =>
          let (fr,k) ← insertAtom a f outer cur.opening (.set p) (j+1)
          loop fuel k fr more
      else if c == '[' then
        if let some (p,k) := posixAtom? a j f then
          let (fr,n) ← insertAtom a f cur j (.set p) k
          loop fuel n fr stack
        else
          let (fr,n) := newFrame a j f
          loop fuel n fr (cur::stack)
      else if (c == '&' || c == '~' || (c == '-' && !cur.first)) && atChar a (j+1) c then
        let fr := { cur with first := false, unionPart := fun _ => false, leftPart := some (c,cur.combine) }
        loop fuel (j+2) fr stack
      else
        let (it,k) ← if c == '\\' then escape a j f true else pure (.scalar c,j+1)
        let (fr,n) ← insertAtom a f cur j it k
        loop fuel n fr stack

end FdFind.RegexClass
