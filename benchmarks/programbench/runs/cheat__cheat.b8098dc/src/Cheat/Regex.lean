import LojitaCtx.CharClass
namespace Cheat.Regex

/- A boolean regular-language recognizer. Compilation threads a continuation
   instruction index; split instructions encode alternation and repetition.
   Matching keeps only a set of reachable instructions, not capture histories. -/
inductive Anchor where
  | startText | endText | startLine | endLine | wordBreak | nonBreak

inductive Expr where
  | empty
  | char (p : Char → Bool)
  | anchor (a : Anchor)
  | cat (x y : Expr)
  | alt (x y : Expr)
  | rep (x : Expr) (lo : Nat) (hi : Option Nat)

def concat (x y : Expr) := match x with | .empty => y | _ => .cat x y

def repeatFactor : Expr → Nat
  | .rep x lo hi => max 1 (hi.getD lo) * repeatFactor x
  | .cat x y | .alt x y => max (repeatFactor x) (repeatFactor y)
  | _ => 1

inductive Inst where
  | accept
  | char (p : Char → Bool) (next : Nat)
  | split (a b : Nat)
  | require (a : Anchor) (next : Nat)

abbrev Code := Array Inst

structure Machine where
  code : Code
  entry : Nat

/-- Add code for an expression, with all its exits wired to next. -/
def emit : Expr → Nat → Code → Nat × Code
  | .empty, next, code => (next, code)
  | .char p, next, code => (code.size, code.push (.char p next))
  | .anchor a, next, code => (code.size, code.push (.require a next))
  | .cat x y, next, code =>
    let (mid, code) := emit y next code
    emit x mid code
  | .alt x y, next, code =>
    let (r, code) := emit y next code
    let (l, code) := emit x next code
    (code.size, code.push (.split l r))
  | .rep x lo hi, next, code =>
    let (tailPc, code) := match hi with
      | none =>
        let fork := code.size
        let (body, code') := emit x fork (code.push .accept)
        (fork, code'.setIfInBounds fork (.split body next))
      | some n =>
        (List.range (n - lo)).foldl (fun (st : Nat × Code) _ =>
          let (body, c) := emit x st.1 st.2
          (c.size, c.push (.split body next))) (next, code)
    (List.range lo).foldl (fun st _ => emit x st.1 st.2) (tailPc, code)

def compile (x : Expr) : Machine :=
  let (entry, code) := emit x 0 #[.accept]
  { entry, code }

def asciiWord (c : Char) : Bool := c.isAlphanum || c == '_'

def anchorOK (a : Anchor) (prev next : Option Char) : Bool :=
  let boundary := prev.any asciiWord != next.any asciiWord
  match a with
  | .startText => prev.isNone
  | .endText => next.isNone
  | .startLine => prev.isNone || prev == some '\n'
  | .endLine => next.isNone || next == some '\n'
  | .wordBreak => boundary
  | .nonBreak => !boundary

/- The closure worklist initially has at most |incoming| entries. Each newly
   visited instruction enqueues at most two, so the bound never truncates a
   reachable state. We memoize by instruction index *within one position*. -/
private def advance (code : Code) (prev curr : Option Char) :
    Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _, out => some out
  | _+1, [], _, out => some out
  | fuel+1, pc :: ps, seen, out =>
    if seen.contains pc then advance code prev curr fuel ps seen out else
    let seen' := pc :: seen
    match code[pc]? with
    | none => advance code prev curr fuel ps seen' out
    | some .accept => none
    | some (.split a b) => advance code prev curr fuel (a :: b :: ps) seen' out
    | some (.require a i) =>
      advance code prev curr fuel (if anchorOK a prev curr then i :: ps else ps) seen' out
    | some (.char p i) =>
      advance code prev curr fuel ps seen' (if curr.any p then i :: out else out)

private def scan (m : Machine) (prev : Option Char) (pending : List Nat) : List Char → Bool
  | [] =>
    (advance m.code prev none (2 * m.code.size + pending.length + 2) (m.entry :: pending) [] []).isNone
  | c :: cs =>
    match advance m.code prev (some c) (2 * m.code.size + pending.length + 2) (m.entry :: pending) [] [] with
    | none => true
    | some more => scan m (some c) more cs

def isMatch (m : Machine) (s : String) : Bool := scan m none [] s.toList

end Cheat.Regex
