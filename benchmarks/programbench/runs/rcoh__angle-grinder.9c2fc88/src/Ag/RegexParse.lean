import Ag.RegexBase
import Ag.RegexLex
namespace Ag.RegexParse
open Ag.RegexBase Ag.RegexLex

structure Branch where
  choices : Option Rx := none
  leading : Option Rx := none
  atom : Option Rx := none
  deriving Inhabited

def Branch.seq? (b : Branch) : Option Rx :=
  match b.leading, b.atom with
  | some l, some r => some (.cat l r)
  | a, none | none, a => a

def Branch.push (b : Branch) (r : Rx) : Branch :=
  { b with leading := b.seq?, atom := some r }

def Branch.finish (b : Branch) : Rx :=
  let r := b.seq?.getD .eps
  match b.choices with
  | none => r
  | some l => .alt l r

structure Group where
  outer : Branch
  flags : Flags
  tag : Option Nat
  start : Nat

inductive Header where
  | unnamed
  | named (name : String) (first last : Nat)
  | flags (f : Flags) (isScoped : Bool)

def readFlags (s : Input) (start : Nat) :
    Nat → Nat → Flags → List Char → Bool → Except Issue (Header × Nat)
  | 0, i, _, _, _ => invalid start i "unclosed group"
  | fuel+1, i, f, seen, positive => do
    let some c := s[i]? | return ← invalid start (start+1) "unclosed group"
    if c == ':' || c == ')' then
      if seen.head? == some '-' then return ← invalid (i-1) i "dangling flag negation operator"
      if seen.isEmpty && c == ')' then return ← invalid (start+1) i "repetition operator missing expression"
      return (.flags f (c == ':'),i+1)
    if seen.contains c then
      return ← invalid i (i+1) (if c == '-' then "flag negation operator repeated" else "duplicate flag")
    if c == '-' then return ← readFlags s start fuel (i+1) f (c::seen) false
    let some f' := setFlag f c positive | return ← invalid i (i+1) "unrecognized flag"
    readFlags s start fuel (i+1) f' (c::seen) positive

def nameHeader (s : Input) (beginPos : Nat) : Except Issue (Header × Nat) := do
  let z := span s beginPos (· != '>')
  if z == s.size then return ← invalid beginPos z "unclosed capture group name"
  if z == beginPos then return ← invalid z (z+1) "empty capture group name"
  let some first := s[beginPos]? | return ← invalid beginPos z "unclosed capture group name"
  unless letterCode first.toNat true || first == '_' do
    return ← invalid beginPos (beginPos+1) "invalid capture group character"
  let k := span s (beginPos+1) fun c =>
    letterCode c.toNat true || digitCode c.toNat true || c == '_' || c == '.' || c == '[' || c == ']'
  if k < z then return ← invalid k (k+1) "invalid capture group character"
  return (.named (part s beginPos z) beginPos z,z+1)

def header (s : Input) (f : Flags) (i : Nat) : Except Issue (Header × Nat) := do
  if s[i+1]? != some '?' then return (.unnamed,i+1)
  if s[i+2]? == some 'P' && s[i+3]? == some '<' then return ← nameHeader s (i+4)
  let j := if s[i+2]? == some '<' then i+3 else i+2
  if s[j]? == some '=' || s[j]? == some '!' then
    return ← invalid i (j+1) "look-around, including look-ahead and look-behind, is not supported"
  if j != i+2 then return ← nameHeader s j
  readFlags s i (s.size+1-j) j f [] true

def repSpace (s : Input) (i : Nat) := span s i fun c => spaceCode c.toNat true

def decCount (s : Input) (i : Nat) : Except Issue (Nat × Nat) := do
  let z := span s i Char.isDigit
  let some n := (part s i z).toNat? | return ← invalid i z "repetition quantifier expects a valid decimal"
  if n > 4294967295 then return ← invalid i z "decimal literal invalid"
  return (n,z)

def countBounds (s : Input) (i : Nat) : Except Issue ((Nat × Option Nat) × Nat) := do
  let (lo,z) ← decCount s (repSpace s (i+1))
  let j := repSpace s z
  if s[j]? == some '}' then return ((lo,some lo),j+1)
  if s[j]? != some ',' then return ← invalid i j "unclosed counted repetition"
  let k := repSpace s (j+1)
  if s[k]? == some '}' then return ((lo,none),k+1)
  let (hi,u) ← decCount s k
  let v := repSpace s u
  if s[v]? != some '}' then return ← invalid i v "unclosed counted repetition"
  if hi < lo then return ← invalid i (v+1) "invalid repetition count range, the start must be <= the end"
  return ((lo,some hi),v+1)

structure Names where
  names : Array String := #[]
  starts : Array Nat := #[]
  unnamed : Nat := 0
  deriving Inhabited

def parseAux (s : Input) :
    Nat → Nat → Branch → Flags → List Group → Names → Except Issue Parsed
  | 0, i, _, _, _, _ => invalid i i "unexpected end of pattern"
  | fuel+1, pos, b, f, stack, ns => do
    let i := skip s f pos
    let some c := s[i]? | match stack with
      | [] => return ⟨b.finish,ns.names,ns.unnamed⟩
      | top :: _ => return ← invalid top.start (top.start+1) "unclosed group"
    match c with
    | '(' =>
        let (h,j) ← header s f i
        match h with
        | .flags g false => parseAux s fuel j b g stack ns
        | .flags g true => parseAux s fuel j {} g (⟨b,f,none,i⟩::stack) ns
        | .unnamed =>
            parseAux s fuel j {} f (⟨b,f,none,i⟩::stack) { ns with unnamed := ns.unnamed+1 }
        | .named name a z =>
            if let some k := ns.names.idxOf? name then
              let start := ns.starts[k]?.getD 0
              return ← .error { atPos := a, width := z-a, msg := "duplicate capture group name",
                                first := some (start,z-a) }
            parseAux s fuel j {} f (⟨b,f,some ns.names.size,i⟩::stack)
              { ns with names := ns.names.push name, starts := ns.starts.push a }
    | ')' =>
        let top :: outer := stack | return ← invalid i (i+1) "unopened group"
        let r := match top.tag with | none => b.finish | some k => Rx.capture k b.finish
        parseAux s fuel (i+1) (top.outer.push r) top.flags outer ns
    | '|' =>
        parseAux s fuel (i+1) { choices := some b.finish } f stack ns
    | '*' | '+' | '?' | '{' =>
        let some atom := b.atom | return ← invalid i (i+1) "repetition operator missing expression"
        let ((lo,hi),j) ← match c with
          | '*' => pure ((0,none),i+1)
          | '+' => pure ((1,none),i+1)
          | '?' => pure ((0,some 1),i+1)
          | _ => countBounds s i
        let k := skip s f j
        let lazyQ := s[k]? == some '?'
        parseAux s fuel (if lazyQ then k+1 else k)
          { b with atom := some (.rep lo hi (lazyQ == f.swapGreed) atom) } f stack ns
    | '[' =>
        let (p,j) ← bracket s i f
        parseAux s fuel j (b.push (.charSet f p)) f stack ns
    | '\\' =>
        let (e,j) ← escape s i f
        let r : Rx := match e with
          | .lit v => .charSet f (.one v)
          | .set p => .charSet f p
          | .guard a => .guard f a
        parseAux s fuel j (b.push r) f stack ns
    | _ =>
        let r : Rx := match c with
          | '^' => .guard f .startLine
          | '$' => .guard f .endLine
          | '.' => .charSet f (dotSet f)
          | v => .charSet f (.one v)
        parseAux s fuel (i+1) (b.push r) f stack ns

def parse (pattern : String) : Except Issue Parsed :=
  let s := pattern.toList.toArray
  parseAux s (s.size+1) 0 {} {} [] {}

end Ag.RegexParse
