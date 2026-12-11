import Nom.Types
import Nom.RegexChar
import Nom.RegexParse
import Nom.RegexCode
namespace Nom.Regex
open Nom.RegexChar Nom.RegexCode

abbrev Pattern := Program

def compile (pat : String) : Except String Pattern := do
  let (rx, names) ← Nom.RegexParse.parse pat
  build rx names

abbrev Slots := Array (Option (Nat × Nat))

structure Thread where
  pc : Nat
  slots : Slots
  deriving Inhabited

structure Wave where
  marks : Array Nat
  nextRev : List Thread
  winner : Option Slots
  deriving Inhabited

-- One ordered epsilon closure, also advancing the threads that consume curr.
-- On accept, everything after the accepting thread loses. The higher-priority
-- continuations already in nextRev may still supersede this match.
def sweep (code : Array Inst) (prev curr : Option Char) (pos : Nat) :
    Nat → List Thread → Array Nat → List Thread → Wave
  | 0, _, marks, next => ⟨marks,next,none⟩
  | _+1, [], marks, next => ⟨marks,next,none⟩
  | n+1, t::ts, marks, next =>
    if marks[t.pc]? == some (pos+1) then sweep code prev curr pos n ts marks next
    else
      let marks' := replaceAt marks t.pc (pos+1)
      match code[t.pc]? with
      | none => sweep code prev curr pos n ts marks' next
      | some .accept => ⟨marks',next,some t.slots⟩
      | some (.fork i j) =>
        sweep code prev curr pos n (⟨i,t.slots⟩::⟨j,t.slots⟩::ts) marks' next
      | some (.readChar v k) =>
        let next' := match curr with
          | none => next
          | some c => if v.test c then ⟨k,t.slots⟩ :: next else next
        sweep code prev curr pos n ts marks' next'
      | some (.check p f k) =>
        let more := if p.test f prev curr then ⟨k,t.slots⟩ :: ts else ts
        sweep code prev curr pos n more marks' next
      | some (.enter i k) =>
        let regs := replaceAt t.slots i (some (pos,pos))
        sweep code prev curr pos n (⟨k,regs⟩::ts) marks' next
      | some (.leave i k) =>
        let a := ((t.slots[i]?.join).getD (pos,pos)).1
        let regs := replaceAt t.slots i (some (a,pos))
        sweep code prev curr pos n (⟨k,regs⟩::ts) marks' next

def scan (r : Pattern) (seed : Thread) : List Char → Option Char → Nat →
    List Thread → Array Nat → Option Slots → Option Slots
  | cs, prev, pos, rev, marks, fallback =>
    let todo := rev.reverseAux (if fallback.isNone then [seed] else [])
    -- At most one visit per PC emits successors, and it emits at most two.
    let w := sweep r.code prev cs.head? pos (todo.length+2*r.code.size+1) todo marks []
    let best := w.winner.orElse (fun _ => fallback)
    match cs with
    | [] => best
    | c::more =>
      if w.nextRev.isEmpty && best.isSome then best
      else scan r seed more (some c) (pos+1) w.nextRev w.marks best

def collect (names : Array (Option String)) (slots : Slots) (cs : Array Char) : Nom.Types.Groups :=
  Id.run do
    let mut pairs := []
    for i in [:names.size] do
      if let some (a,b) := slots[i]?.join then
        let v := String.ofList ((cs.extract a b).toList)
        pairs := (toString i,v)::pairs
        if let some name := names[i]?.join then pairs := (name,v)::pairs
    return pairs.reverse

def captures (r : Pattern) (s : String) : Option Nom.Types.Groups := do
  let cs := s.toList
  let seed := ⟨r.entry, Array.replicate r.names.size none⟩
  let slots ← scan r seed cs none 0 [] (Array.replicate r.code.size 0) none
  return collect r.names slots cs.toArray

end Nom.Regex
