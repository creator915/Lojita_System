import Nom.RegexChar
import Nom.RegexRead
import Nom.RegexClass
namespace Nom.RegexParse
open Nom.RegexChar Nom.RegexRead Nom.RegexClass

def changeFlag (f : Flags) (c : Char) (b : Bool) : Option Flags :=
  match c with
  | 'i' => some {f with insensitive := b}
  | 'm' => some {f with multiline := b}
  | 's' => some {f with dotAll := b}
  | 'U' => some {f with swapGreed := b}
  | 'u' => some {f with unicode := b}
  | 'x' => some {f with extended := b}
  | 'R' => some {f with crlf := b}
  | _ => none

inductive Opened where
  | flagOnly
  | group (idx : Option Nat)
  deriving Inhabited

def flagsLoop : Nat → Nat → Flags → List (Char × Nat) → Bool → Bool → P Opened
  | 0, a, _, _, _, _ => bad a (a+1) "unclosed group"
  | n+1, a, f, seen, value, needFlag => do
    let s ← get
    let some c ← raw | here "expected flag but got end of regex"
    if c == ')' || c == ':' then
      if needFlag then bad (s.pos-1) s.pos "dangling flag negation operator"
      else if c == ')' && seen.isEmpty then bad s.pos.pred s.pos "repetition operator missing expression"
      else
        advance
        setFlags f
        return if c == ')' then .flagOnly else .group none
    else if let some (_,old) := seen.find? (fun p => p.1 == c) then
      badMany [(old,old+1),(s.pos,s.pos+1)]
        (if c == '-' then "flag negation operator repeated" else "duplicate flag")
    else if c == '-' then
      advance
      flagsLoop n a f ((c,s.pos)::seen) false true
    else
      let some f' := changeFlag f c value | here "unrecognized flag"
      advance
      flagsLoop n a f' ((c,s.pos)::seen) value false

def nameStart (c : Char) := c == '_' || letter c
def nameMore (c : Char) := nameStart c || decDigit c || c == '.' || c == '[' || c == ']'

def pushGroup (name : Option String) : P Opened := do
  let s ← get
  set {s with groups := s.groups.push name}
  return .group (some s.groups.size)

def readName : P Opened := do
  let s ← get
  let some c ← raw | here "unclosed capture group name"
  if c == '>' then here "empty capture group name"
  else if !nameStart c then here "invalid capture group character"
  else
    let ns := s.rest.takeWhile nameMore
    let name := String.ofList ns
    advance ns.length
    let stop := (← get).pos
    if !(← eat '>') then
      if (← raw).isNone then here "unclosed capture group name"
      else here "invalid capture group character"
    else if let some (_,prev) := s.named.find? (fun p => p.1 == name) then
      badMany [prev,(s.pos,stop)] "duplicate capture group name"
    else
      modify fun t => {t with named := (name,(s.pos,stop)) :: t.named}
      pushGroup (some name)

def openGroup (a : Nat) : P Opened := do
  if !(← eat '?') then pushGroup none
  else
    let s ← get
    match s.rest with
    | [] => bad a (a+1) "unclosed group"
    | '='::_ | '!'::_ =>
      bad a (s.pos+1) "look-around, including look-ahead and look-behind, is not supported"
    | '<'::'='::_ | '<'::'!'::_ =>
      bad a (s.pos+2) "look-around, including look-ahead and look-behind, is not supported"
    | '<'::_ => advance; readName
    | 'P'::'<'::_ => advance 2; readName
    | _ => flagsLoop (s.rest.length+1) a s.flags [] true false

def digits (cs : List Char) (v n : Nat) : Nat × Nat :=
  match cs with
  | [] => (v,n)
  | c::more => if asciiDigit c then digits more (min 0x100000000 (v*10+(c.toNat-48))) (n+1)
               else (v,n)

def countSpace : P Unit := do
  skip
  let s ← get
  advance ((s.rest.takeWhile space).length)

def decimal : P Nat := do
  countSpace
  let s ← get
  let (v,n) := digits s.rest 0 0
  if n == 0 then here "repetition quantifier expects a valid decimal"
  else if v > 0xFFFFFFFF then bad s.pos (s.pos+n) "decimal literal invalid"
  else advance n; return v

def counts (a : Nat) : P (Nat × Option Nat) := do
  countSpace
  if (← raw).isNone then bad a (← get).pos "unclosed counted repetition"
  let lo ← decimal
  countSpace
  if ← eat '}' then return (lo, some lo)
  if !(← eat ',') then bad a (← get).pos "unclosed counted repetition"
  countSpace
  if ← eat '}' then return (lo,none)
  if (← raw).isNone then bad a (← get).pos "unclosed counted repetition"
  let hi ← decimal
  countSpace
  if !(← eat '}') then bad a (← get).pos "unclosed counted repetition"
  else if hi < lo then bad a (← get).pos "invalid repetition count range, the start must be <= the end"
  else return (lo,some hi)

-- Each list is in reverse source order; finish folds it back into a right-associated tree.
def chain (op : Rx → Rx → Rx) : List Rx → Rx
  | [] => .eps
  | v::vs => vs.foldl (fun right left => op left right) v

structure Parts where
  seqRev : List Rx := []
  altRev : List Rx := []
  canQuant : Bool := false
  deriving Inhabited

def Parts.add (p : Parts) (r : Rx) : Parts := {p with seqRev := r::p.seqRev, canQuant := true}
def Parts.splitAlt (p : Parts) : Parts := {altRev := chain .cat p.seqRev :: p.altRev}
def Parts.finish (p : Parts) : Rx := chain .alt (chain .cat p.seqRev :: p.altRev)

structure Outer where
  parts : Parts
  flags : Flags
  start : Nat
  idx : Option Nat
  deriving Inhabited

def applyQuant (p : Parts) (c : Char) (a : Nat) : P Parts := do
  let .cons body more := p.seqRev | bad a (a+1) "repetition operator missing expression"
  if !p.canQuant then bad a (a+1) "repetition operator missing expression"
  else
    let (lo,hi) ← match c with
      | '*' => pure (0,none)
      | '+' => pure (1,none)
      | '?' => pure (0,some 1)
      | _ => counts a
    skip
    let lazyQ ← eat '?'
    let greedy := lazyQ == (← get).flags.swapGreed
    return {p with seqRev := Rx.rep lo hi greedy body :: more}

def anyChar (f : Flags) : CSet :=
  if f.dotAll then .neg .empty
  else if f.crlf then .neg (.join (.leaf (.span '\r' '\r') false false)
                                  (.leaf (.span '\n' '\n') false false))
  else .neg (.leaf (.span '\n' '\n') false false)

def exprLoop : Nat → List Outer → Parts → P Rx
  | 0, _, _ => here "pattern too large"
  | n+1, stack, parts => do
    let c? ← peek
    let s ← get
    match c? with
    | none =>
      if let o::_ := stack then bad o.start (o.start+1) "unclosed group"
      else return parts.finish
    | some c =>
      advance
      match c with
      | '(' =>
        match ← openGroup s.pos with
        | .flagOnly => exprLoop n stack {parts with canQuant := false}
        | .group i => exprLoop n (⟨parts,s.flags,s.pos,i⟩::stack) {}
      | ')' =>
        let o::ss := stack | bad s.pos (s.pos+1) "unopened group"
        setFlags o.flags
        let body := parts.finish
        let g := match o.idx with | none => body | some i => .cap i body
        exprLoop n ss (o.parts.add g)
      | '|' => exprLoop n stack parts.splitAlt
      | '?' | '+' | '*' | '{' => exprLoop n stack (← applyQuant parts c s.pos)
      | '[' => exprLoop n stack (parts.add (← readClass s.pos))
      | '\\' => exprLoop n stack (parts.add ((← escaped s.pos false).rx s.flags))
      | '^' => exprLoop n stack (parts.add (.look .lineStart s.flags))
      | '$' => exprLoop n stack (parts.add (.look .lineEnd s.flags))
      | '.' =>
        if !s.flags.unicode then bad s.pos (s.pos+1) invalidUtf
        else exprLoop n stack (parts.add (.charSet (anyChar s.flags)))
      | _ => exprLoop n stack (parts.add (.charSet (leaf s.flags (.span c c))))

def parse (pat : String) : Except String (Rx × Array (Option String)) := do
  let cs := pat.toList
  let (r,s) ← (exprLoop (cs.length+1) [] {}).run {source := pat, rest := cs}
  return (r,s.groups)

end Nom.RegexParse
