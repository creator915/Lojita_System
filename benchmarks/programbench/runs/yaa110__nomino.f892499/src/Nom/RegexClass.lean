import Nom.RegexChar
import Nom.RegexRead
namespace Nom.RegexClass
open Nom.RegexChar Nom.RegexRead

inductive Bin where
  | both | minus | symmetric
  deriving Inhabited

def applyOp (op : Bin) (a b : CSet) : CSet :=
  match op with
  | .both => .meet a b
  | .minus => .diff a b
  | .symmetric => .xorSet a b

structure Acc where
  left : Option (Bin × CSet) := none
  unionPart : Option CSet := none
  deriving Inhabited

def Acc.finish (ac : Acc) : CSet :=
  let b := ac.unionPart.getD .empty
  match ac.left with
  | none => b
  | some (op,a) => applyOp op a b

def Acc.add (ac : Acc) (b : CSet) : Acc :=
  { ac with unionPart := some (match ac.unionPart with
    | none => b | some v => CSet.join v b) }

def operator? : List Char → Option Bin
  | '&'::'&'::_ => some .both
  | '-'::'-'::_ => some .minus
  | '~'::'~'::_ => some .symmetric
  | _ => none

-- Try POSIX notation immediately after the opening of a nested bracket.
def asciiClass : P (Option Item) := do
  let s ← get
  match s.rest with
  | ':'::cs =>
    let inverted := cs.head? == some '^'
    let ns := if inverted then cs.drop 1 else cs
    let key := ns.takeWhile asciiLetter
    if (ns.drop key.length).take 2 == [':',']'] && posixNames.contains (String.ofList key) then
      advance (3 + (if inverted then 1 else 0) + key.length)
      let v := leaf s.flags (.posix (String.ofList key))
      return some (.charSet (if inverted then .neg v else v))
    return none
  | _ => return none

def itemSet (it : Item) (f : Flags) : CSet :=
  match it with
  | .literal c => leaf f (.span c c)
  | .charSet v => v
  | .check _ => .empty

def rangeNext : P Bool := do
  let s ← get
  match s.rest with
  | '-'::'-'::_ => return false
  | '-'::cs =>
    let more := if s.flags.extended then (ignored cs false 0).2 else cs
    return !more.isEmpty && more.head? != some ']'
  | _ => return false

mutual
  def bracket : Nat → Nat → P CSet
    | 0, a => bad a (a+1) "unclosed character class"
    | n+1, a => do
      skip
      let inv ← eat '^'
      skip
      let dashes := (← get).rest.takeWhile (· == '-')
      advance dashes.length
      if !dashes.isEmpty && (← raw).isNone then bad a (a+1) "unclosed character class"
      let f := (← get).flags
      let ac : Acc := if dashes.isEmpty then {} else Acc.add {} (leaf f (.span '-' '-'))
      let quotedClose ← if dashes.isEmpty then eat ']' else pure false
      let ac := if quotedClose then ac.add (leaf f (.span ']' ']')) else ac
      classBody n a (← get).pos inv false ac

  def classBody : Nat → Nat → Nat → Bool → Bool → Acc → P CSet
    | 0, a, mark, _, _, _ => bad a mark "unclosed character class"
    | n+1, a, mark, inv, first, ac => do
      let some c ← peek | bad a mark "unclosed character class"
      let s ← get
      if c == ']' && !first then
        advance
        return if inv then CSet.neg ac.finish else ac.finish
      if let some op := operator? s.rest then
        if !(first && c == '-') then
          advance 2
          classBody n a mark inv false { left := some (op, ac.finish) }
        else
          advance
          classBody n a mark inv false (ac.add (leaf s.flags (.span '-' '-')))
      else
        let lo ← classAtom n a
        let stopLo := (← get).pos
        skip
        if s.rest.head? != some '[' && (← rangeNext) then
          advance
          skip
          let apos := (← get).pos
          let hi ← if ← eat '[' then pure (Item.literal '[') else classAtom n a
          let b := (← get).pos
          let .literal lc := lo | bad s.pos stopLo "invalid range boundary, must be a literal"
          let .literal hc := hi | bad apos b "invalid range boundary, must be a literal"
          if lc.toNat > hc.toNat then
            bad s.pos b "invalid character class range, the start must be <= the end"
          else classBody n a mark inv false (ac.add (leaf s.flags (.span lc hc)))
        else classBody n a mark inv false (ac.add (itemSet lo s.flags))

  def classAtom : Nat → Nat → P Item
    | 0, a => bad a (a+1) "unclosed character class"
    | n+1, outer => do
      let s ← get
      let some c ← raw | bad outer (outer+1) "unclosed character class"
      advance
      if c == '\\' then escaped s.pos true
      else if c == '[' then
        if let some it ← asciiClass then return it
        else return .charSet (← bracket n s.pos)
      else return .literal c
end

def readClass (a : Nat) : P Rx := do
  let s ← get
  let v ← bracket (4*s.rest.length+8) a
  if !s.flags.unicode && (List.range 128).any (fun k => v.test (Char.ofNat (k+128))) then
    bad a (← get).pos invalidUtf
  else return .charSet v

end Nom.RegexClass
