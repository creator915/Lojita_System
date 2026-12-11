import Ag.RegexBase
import Ag.RegexLex
namespace Ag.RegexParse
open Ag.RegexBase Ag.RegexLex

inductive Group where
  | root
  | plain
  | branchReset
  | capture (slot : Nat)
  | atomic
  | ahead (positive : Bool)
  | behind (positive : Bool)
  | condition (key : Key)
  deriving Inhabited

/-- Both lists are reversed. Closing a frame gives ordered choice of
    sequences; quantification touches only the head of the current sequence. -/
structure Frame where
  kind : Group := .root
  flags : Flags
  parts : List Rx := []
  arms : List Rx := []
  quantOK : Bool := false
  baseSlot : Nat := 0
  peak : Nat := 0
  deriving Inhabited

structure Parser where
  cur : Frame
  parents : List Frame := []
  slots : Nat := 0
  names : Names := []
  refs : List (Key × Nat) := []
  quoted : Bool := false
  deriving Inhabited

def Parser.put (s : Parser) (r : Rx) (qOK := true) : Parser :=
  {s with cur := {s.cur with parts := r :: s.cur.parts, quantOK := qOK}}

def Parser.emit (s : Parser) (r : Rx) (pos : Nat) : Parser :=
  match r with
  | .ref key _ => {(s.put r) with refs := (key,pos) :: s.refs}
  | .mark _ | .resetStart => s.put r false
  | _ => s.put r

def Parser.enter (s : Parser) (kind : Group) (f : Flags) : Parser :=
  {s with cur := {kind := kind, flags := f, baseSlot := s.slots}, parents := s.cur :: s.parents}

def branch (s : Parser) : Parser :=
  let f := s.cur
  let next := {f with parts := [], arms := seqRev f.parts :: f.arms, quantOK := false}
  match f.kind with
  | .branchReset =>
    {s with cur := {next with peak := max s.slots f.peak}, slots := f.baseSlot}
  | _ => {s with cur := next}

def closeRx (f : Frame) (i : Nat) : Lex Rx := do
  let arms := seqRev f.parts :: f.arms
  match f.kind with
  | .root | .plain | .branchReset => return altRev arms
  | .capture n => return .capture n (altRev arms)
  | .atomic => return .atomic (altRev arms)
  | .ahead b => return .look b (altRev arms)
  | .behind b =>
    let rs ← arms.mapM fun r => do
      let some w := width r | bad i "lookbehind assertion is not fixed length"
      pure (Rx.cat (.rewind w) r)
    return .look b (altRev rs)
  | .condition key =>
    match arms with
    | [no,yes] => return .cond key yes no
    | [yes] => return .cond key yes .eps
    | _ => return ← bad i "conditional group contains more than two branches"

def captureGroup (s : Parser) (name : Option String) (i : Nat) : Lex Parser := do
  let idn := s.slots+1
  let mut names := s.names
  if let some n := name then
    if !s.cur.flags.dupNames && names.any (fun p => p.1 == n && p.2 != idn) then
      return ← bad i "two named subpatterns have the same name"
    names := (n,idn) :: names
  let ns := {s with slots := idn, names := names}
  return ns.enter (.capture idn) s.cur.flags

def namedGroup (q : ByteArray) (s : Parser) (a : Nat) (delim : Char) : Lex (Nat × Parser) := do
  let j := scan q a wordByte
  if a >= q.size then return ← bad a "syntax error in subpattern name (missing terminator)"
  if j == a || digit (byteAt q a) then return ← bad a "invalid subpattern name"
  if j - a > 32 then return ← bad j "subpattern name is too long (maximum 32 characters)"
  if ch q j != delim then return ← bad j "syntax error in subpattern name (missing terminator)"
  return (j+1, ← captureGroup s (some (slice q a j)) j)

def opt (f : Flags) (b : Bool) : Char → Option Flags
  | 'i' => some {f with ci := b}
  | 'm' => some {f with lines := b}
  | 's' => some {f with dotAll := b}
  | 'x' => some {f with extended := b}
  | 'U' => some {f with ungreedy := b}
  | 'J' => some {f with dupNames := b}
  | 'n' => some {f with noCapture := b}
  | 'X' => some f
  | _ => none

def flagGroup (q : ByteArray) (s : Parser) (i : Nat) : Lex (Nat × Parser) :=
  let rec go : Nat → Nat → Bool → Flags → Lex (Nat × Parser)
    | 0, j, _, _ => bad j "unrecognized character after (? or (?-"
    | k+1, j, onFlag, f =>
      match ch q j with
      | ':' => .ok (j+1,s.enter .plain f)
      | ')' => .ok (j+1,{s with cur := {s.cur with flags := f, quantOK := false}})
      | '-' => go k (j+1) false f
      | c => match opt f onFlag c with
        | some next => go k (j+1) onFlag next
        | none => bad j "unrecognized character after (? or (?-"
  if ch q i == '^' then go (q.size-i+1) (i+1) true {lines := false}
  else go (q.size-i+1) i true s.cur.flags

def conditionGroup (q : ByteArray) (s : Parser) (a : Nat) : Lex (Nat × Parser) := do
  let j := scan q a (· != 41)
  if j ≥ q.size then return ← bad j "missing )"
  let key ← match ch q a with
    | '<' | '\'' =>
      if ch q (j-1) != (if ch q a == '<' then '>' else '\'') then
        bad j "syntax error in subpattern name (missing terminator)"
      else keyRead q (a+1) (j-1) s.slots
    | _ => keyRead q a j s.slots
  let ns := {s with refs := (key,a) :: s.refs}
  return (j+1, ns.enter (.condition key) s.cur.flags)

def openGroup (q : ByteArray) (s : Parser) (i : Nat) : Lex (Nat × Parser) := do
  let f := s.cur.flags
  if ch q (i+1) == '*' then
    let j := scan q (i+2) (· != 41)
    if j ≥ q.size then return ← bad j "missing )"
    let name := slice q (i+2) j
    if name == "F" || name == "FAIL" then return (j+1, s.put .fail false)
    return ← bad (i+2) "(*VERB) not recognized or malformed"
  if ch q (i+1) != '?' then
    if f.noCapture then return (i+1, s.enter .plain f)
    return (i+1, ← captureGroup s none i)
  let k := i+2
  match ch q k with
  | ':' => return (k+1,s.enter .plain f)
  | '|' => return (k+1,s.enter .branchReset f)
  | '>' => return (k+1,s.enter .atomic f)
  | '=' | '!' => return (k+1,s.enter (.ahead (ch q k == '=')) f)
  | '<' =>
    if ch q (k+1) == '=' || ch q (k+1) == '!' then
      return (k+2,s.enter (.behind (ch q (k+1) == '=')) f)
    namedGroup q s (k+1) '>'
  | '\'' => namedGroup q s (k+1) '\''
  | 'P' =>
    match ch q (k+1) with
    | '<' => namedGroup q s (k+2) '>'
    | '=' =>
      let j := scan q (k+2) wordByte
      if ch q j != ')' then return ← bad j "syntax error in subpattern name (missing terminator)"
      let key ← keyRead q (k+2) j s.slots
      return (j+1,s.emit (.ref key f.ci) j)
    | _ => return ← bad (k+1) "unrecognized character after (?P"
  | '#' =>
    let j := scan q (k+1) (· != 41)
    if j ≥ q.size then return ← bad j "missing ) after comment"
    return (j+1,s)
  | '(' => conditionGroup q s (k+1)
  | _ => flagGroup q s k

def applyQuant (q : ByteArray) (s : Parser) (i j : Nat) (b : Bounds) : Lex (Nat × Parser) := do
  let f := s.cur
  let a :: rest := f.parts | return ← bad i "nothing to repeat"
  if !f.quantOK then return ← bad i "nothing to repeat"
  let k := ignored q f.flags.extended j
  let lazyQ := ch q k == '?'
  let poss := ch q k == '+'
  let r := Rx.many b.lo b.hi (poss || (lazyQ == f.flags.ungreedy)) a
  let next := if lazyQ || poss then k+1 else k
  return (next, {s with cur := {f with parts := (if poss then Rx.atomic r else r) :: rest,
                                       quantOK := false}})

def finish (s : Parser) (j : Nat) : Lex Parsed := do
  if !s.parents.isEmpty then return ← bad j "missing )"
  for (key,pos) in s.refs.reverse do
    let some n := key.slot s.names | return ← bad pos "reference to non-existent subpattern"
    if n == 0 || n > s.slots then return ← bad pos "reference to non-existent subpattern"
  return ⟨← closeRx s.cur j, s.slots, s.names.reverse⟩

def parse (q : ByteArray) (f : Flags) : Lex Parsed :=
  let rec go (fuel pos : Nat) (s : Parser) : Lex Parsed := do
    match fuel with
    | 0 => finish s q.size
    | k+1 =>
      let flags := s.cur.flags
      let i := if s.quoted then pos else ignored q flags.extended pos
      if i ≥ q.size then return ← finish s i
      let c := ch q i
      if s.quoted then
        if c == '\\' && ch q (i+1) == 'E' then return ← go k (i+2) {s with quoted := false}
        return ← go k (i+1) (s.put (litRx (byteAt q i) flags))
      if let some (bounds,j) ← quant q i then
        let (next,ns) ← applyQuant q s i j bounds
        return ← go k next ns
      match c with
      | '(' =>
        let (next,ns) ← openGroup q s i
        go k next ns
      | ')' =>
        let parent :: ps := s.parents | return ← bad i "unmatched parentheses"
        let r ← closeRx s.cur i
        let ns := {s with parents := ps, cur := parent, slots := max s.slots s.cur.peak}
        go k (i+1) (ns.put r)
      | '|' => go k (i+1) (branch s)
      | '[' =>
        let (r,j) ← classRead q i flags
        go k j (s.put r)
      | '\\' =>
        if ch q (i+1) == 'Q' then return ← go k (i+2) {s with quoted := true}
        if ch q (i+1) == 'E' then return ← go k (i+2) s
        let (r,j) ← escape q (i+1) s.slots flags
        go k j (s.emit r (j-1))
      | '^' => go k (i+1) (s.put (.mark (.bol flags.lines)) false)
      | '$' => go k (i+1) (s.put (.mark (.eol flags.lines)) false)
      | '.' => go k (i+1) (s.put (.atom (.dot flags.dotAll)))
      | _ => go k (i+1) (s.put (litRx (byteAt q i) flags))
  go (q.size+1) 0 {cur := {flags := f}}

end Ag.RegexParse

