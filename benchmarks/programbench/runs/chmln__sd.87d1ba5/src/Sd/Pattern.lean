import Std.Data.HashMap.Basic
import Sd.Types
import Sd.Atom
import Sd.Unicode
namespace Sd.Pattern

open Sd.Types

-- All offsets are scalar indices in this array, including offsets passed to Atom.
private def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 ||
    n == 0x202F || n == 0x205F || n == 0x3000

private def skipLoop (cs : Array Char) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | k+1, i, comment =>
    match cs[i]? with
    | none => i
    | some c =>
      if comment then skipLoop cs k (i+1) (c != '\n')
      else if c == '#' then skipLoop cs k (i+1) true
      else if space c then skipLoop cs k (i+1) false
      else i

private def skip (cs : Array Char) (verbose : Bool) (i : Nat) : Nat :=
  if verbose then skipLoop cs (cs.size - i) i false else i

-- Duplicate sites are rendered on the same ruler as escape/range errors.
private def pairErr (cs : Array Char) (a b c d : Nat) (msg : String) : String :=
  Atom.errSpans cs [(a,b),(c,d)] msg

private def cliFlags (s : String) : Flags × Bool :=
  let multi := !s.contains 'e' && (!s.contains 's' || s.contains 'm')
  s.toList.foldl (fun (p : Flags × Bool) c =>
    let (f, w) := p
    match c with
    | 'i' => ({f with insensitive := true}, w)
    | 'c' => ({f with insensitive := false}, w)
    | 's' => ({f with dotAll := true}, w)
    | 'w' => ({multi := false}, true)
    | _ => p) ({multi := multi}, false)

private def setFlag (f : Flags) (on : Bool) : Char → Option Flags
  | 'i' => some {f with insensitive := on}
  | 'm' => some {f with multi := on}
  | 's' => some {f with dotAll := on}
  | 'u' => some {f with unicode := on}
  | 'U' => some {f with swapGreed := on}
  | 'R' => some {f with crlf := on}
  | 'x' => some {f with ignoreSpace := on}
  | _ => none

private structure NameAt where
  name : String
  lo : Nat
  hi : Nat

-- A flag directive consumes the closing ')'. For the other two cases the
-- parser pushes a group frame, and the matching ')' is consumed in the body.
private inductive Intro where
  | capture (name : Option NameAt)
  | scoped (f : Flags)
  | flagsOnly (f : Flags)

private def flagList (cs : Array Char) (verbose : Bool) :
    Nat → Nat → Flags → List (Char × Nat) → Option Nat → Bool →
    Except String (Intro × Nat)
  | 0, i, _, _, _, _ => .error (Atom.err cs i i "expected flag but got end of regex")
  | k+1, j, f, seen, minus, dangling =>
    let i := j
    match cs[i]? with
    | none => .error (Atom.err cs i i "expected flag but got end of regex")
    | some c =>
      if c == ')' || c == ':' then
        if dangling then
          let d := minus.getD i
          .error (Atom.err cs d (d+1) "dangling flag negation operator")
        else .ok ((if c == ':' then .scoped f else .flagsOnly f), i+1)
      else if c == '-' then
        match minus with
        | some d => .error (pairErr cs d (d+1) i (i+1) "flag negation operator repeated")
        | none => flagList cs verbose k (i+1) f seen (some i) true
      else
        match setFlag f minus.isNone c with
        | none => .error (Atom.err cs i (i+1) "unrecognized flag")
        | some f' =>
          match seen.find? (fun p => p.1 == c) with
          | some (_, d) => .error (pairErr cs d (d+1) i (i+1) "duplicate flag")
          | none => flagList cs verbose k (i+1) f' ((c,i)::seen) minus false

private def nameLetter (c : Char) : Bool :=
  c == '_' || c.isAlpha || (127 < c.toNat && Sd.Unicode.prop "p:Alphabetic" true c)

private def nameTail (c : Char) : Bool :=
  nameLetter c || c.isDigit || c == '.' || c == '[' || c == ']' ||
    (127 < c.toNat && Sd.Unicode.prop "p:N" true c)

private def captureName (cs : Array Char) (lo : Nat) :
    Nat → Nat → Except String (Intro × Nat)
  | 0, i => .error (Atom.err cs i i "unclosed capture group name")
  | k+1, i =>
    match cs[i]? with
    | none => .error (Atom.err cs i i "unclosed capture group name")
    | some '>' =>
      if i == lo then .error (Atom.err cs i (i+1) "empty capture group name")
      else
        let n := String.ofList (cs.extract lo i).toList
        .ok (.capture (some ⟨n, lo, i⟩), i+1)
    | some c =>
      if (if i == lo then nameLetter c else nameTail c) then captureName cs lo k (i+1)
      else .error (Atom.err cs i (i+1) "invalid capture group character")

private def groupIntro (cs : Array Char) (i : Nat) (f : Flags) :
    Except String (Intro × Nat) :=
  let q := skip cs f.ignoreSpace (i+1)
  if cs[q]? != some '?' then .ok (.capture none, i+1)
  else
    let j := q+1
    let behind := "look-around, including look-ahead and look-behind, is not supported"
    match cs[j]? with
    | none => .error (Atom.err cs i (i+1) "unclosed group")
    | some ')' => .error (Atom.err cs q (q+1) "repetition operator missing expression")
    | some '=' | some '!' => .error (Atom.err cs i (j+1) behind)
    | some '<' =>
      match cs[j+1]? with
      | some '=' | some '!' => .error (Atom.err cs i (j+2) behind)
      | _ => captureName cs (j+1) (cs.size-j) (j+1)
    | some 'P' =>
      if cs[j+1]? == some '<' then captureName cs (j+2) (cs.size-j) (j+2)
      else .error (Atom.err cs j (j+1) "unrecognized flag")
    | _ => flagList cs f.ignoreSpace (cs.size-j+1) j f [] none false

-- Decimal bounds are u32 in the pattern language. Saturating the accumulator
-- still scans the WHOLE offending decimal, without constructing huge Nats.
private def decimalDigits (cs : Array Char) (verbose : Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, i, n => (n,i)
  | k+1, i, n =>
    match cs[i]? with
    | none => (n,i)
    | some c =>
      if c.isDigit then
        decimalDigits cs verbose k (skip cs verbose (i+1))
          (min 4294967296 (10*n + (c.toNat - '0'.toNat)))
      else (n,i)

private def decimal (cs : Array Char) (verbose : Bool) (i : Nat) : Except String (Nat × Nat) :=
  let (n,j) := decimalDigits cs verbose (cs.size-i+1) i 0
  if j == i then .error (Atom.err cs i (min cs.size (i+1)) "repetition quantifier expects a valid decimal")
  else if n > 4294967295 then .error (Atom.err cs i j "decimal literal invalid")
  else .ok (n,j)

private def skipWhite (cs : Array Char) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i =>
    if cs[i]?.any space then skipWhite cs k (i+1) else i

private def countStart (cs : Array Char) (x : Bool) (i : Nat) : Nat :=
  if x then skip cs x i else skipWhite cs (cs.size-i) i

private def counted (cs : Array Char) (verbose : Bool) (i : Nat) :
    Except String (Nat × Option Nat × Nat) := do
  let a := countStart cs verbose (i+1)
  let unclosed := fun j => Atom.err cs i j "unclosed counted repetition"
  if a ≥ cs.size then throw (unclosed a)
  let (low,afterLow) ← decimal cs verbose a
  let j := countStart cs verbose afterLow
  match cs[j]? with
  | some '}' => return (low, some low, j+1)
  | some ',' =>
    let b := skip cs verbose (j+1)
    if b ≥ cs.size then throw (unclosed b)
    if cs[b]? == some '}' then return (low, none, b+1)
    let (high,afterHigh) ← decimal cs verbose (countStart cs verbose b)
    let k := countStart cs verbose afterHigh
    if cs[k]? != some '}' then throw (unclosed k)
    if high < low then
      throw (Atom.err cs i (k+1) "invalid repetition count range, the start must be <= the end")
    return (low, some high, k+1)
  | _ => throw (unclosed j)


private def sizeError : String :=
  "error: invalid regex Compiled regex exceeds size limit of 10485760 bytes.\n"

-- Estimate Thompson-program growth in state-sized units. Saturate at one unit
-- over budget. In particular neither {n,m} nor nested {n} materializes copies.
private def budget : Nat := 10485760 / 32
private def sat (n : Nat) : Nat := min (budget+1) n

private def scalarBytes (c : Char) : Nat :=
  if c.toNat < 128 then 1 else if c.toNat < 2048 then 2
  else if c.toNat < 65536 then 3 else 4

private def classUnits (u : Bool) : Cls → Nat
  | .empty => 1
  | .single c => if u then scalarBytes c else 1
  | .range _ hi => if u then scalarBytes hi else 1
  | .prop name =>
    if !u || name.startsWith "posix:" then 1
    else if name == "w" then 512
    else if name == "d" then 64
    else if name == "s" then 12
    else 16
  | .neg a => sat (classUnits u a + (if u then 8 else 1))
  | .union a b | .symDiff a b => sat (classUnits u a + classUnits u b)
  | .diff a _ => classUnits u a
  | .inter a b => min (classUnits u a) (classUnits u b)

private structure Node where
  expr : Rx
  units : Nat
  zeroWidth : Bool

private def epsilon : Node := ⟨.epsilon, 0, true⟩
private def cat (a b : Node) : Node :=
  ⟨.cat a.expr b.expr, sat (a.units+b.units), a.zeroWidth && b.zeroWidth⟩
private def alt (a b : Node) : Node :=
  ⟨.alt a.expr b.expr, sat (a.units+b.units+1), a.zeroWidth && b.zeroWidth⟩
private def capture (n : Nat) (a : Node) : Node :=
  ⟨.group n a.expr, sat (a.units+2), a.zeroWidth⟩

private def repetition (a : Node) (low : Nat) (high : Option Nat) (greedy : Bool) : Node :=
  if high == some 0 then ⟨.rep a.expr low high greedy, 0, true⟩
  else if a.zeroWidth then
    -- Re-checking the same assertion at the same position requires no unrolling.
    ⟨.rep a.expr (min low 1) (some 1) greedy, sat (a.units+1), true⟩
  else
    let copies := high.getD (max 1 low)
    let forks := match high with | none => 1 | some n => n-low
    ⟨.rep a.expr low high greedy, sat (copies*a.units+forks), false⟩

private def measured : Rx → Node
  | .epsilon => epsilon
  | .lit c f => ⟨.lit c f, scalarBytes c, false⟩
  | .cls s f => ⟨.cls s f, classUnits f.unicode s, false⟩
  | .dot f => ⟨.dot f, if f.unicode then 12 else 1, false⟩
  | .pos p f => ⟨.pos p f, 1, true⟩
  | .cat a b => cat (measured a) (measured b)
  | .alt a b => alt (measured a) (measured b)
  | .rep a l h g => repetition (measured a) l h g
  | .group n a => capture n (measured a)

-- A binary carry stack keeps flat concatenations/alternations shallow. Process
-- each reversed term once; equal-size blocks are combined in source order.
private def carry (op : Node → Node → Node) (v : Node) (level : Nat) :
    List (Nat × Node) → List (Nat × Node)
  | [] => [(level,v)]
  | (h,x)::rest =>
    if level == h then carry op (op v x) (level+1) rest
    else (level,v)::(h,x)::rest

private def joinRev (op : Node → Node → Node) : List Node → Node
  | [] => epsilon
  | [v] => v
  | vs =>
    let blocks := vs.foldl (fun stk v => carry op v 0 stk) []
    match blocks with
    | [] => epsilon
    | (_,v)::rest => rest.foldl (fun a p => op a p.2) v

private structure Parts where
  terms : List Node := []
  choices : List Node := []
  canRepeat : Bool := false

private def finishParts (p : Parts) : Node :=
  joinRev alt ((joinRev cat p.terms) :: p.choices)

private structure Frame where
  opening : Nat
  index : Option Nat
  savedFlags : Flags
  savedParts : Parts

private structure Parser where
  cursor : Nat := 0
  flags : Flags := {}
  parts : Parts := {}
  stack : List Frame := []
  groups : Nat := 0
  depth : Nat := 0
  deferred : Option String := none
  seen : Std.HashMap String Span := {}
  revNames : List (String × Nat) := []

private def enter (s : Parser) (i j : Nat) (f : Flags) (cap : Option Nat) : Parser :=
  { s with
    cursor := j
    flags := f
    parts := {}
    depth := s.depth+1
    stack := ⟨i,cap,s.flags,s.parts⟩ :: s.stack }

private def push (s : Parser) (a : Node) (j : Nat) : Parser :=
  { s with cursor := j, parts := {s.parts with terms := a :: s.parts.terms, canRepeat := true} }

private def beginGroup (cs : Array Char) (s : Parser) (i : Nat) : Except String Parser := do
  let (header,j) ← groupIntro cs i s.flags
  match header with
  | .flagsOnly f =>
    return {s with cursor := j, flags := f, parts := {s.parts with canRepeat := false}}
  | .scoped f => return enter s i j f none
  | .capture name =>
    let idx := s.groups+1
    let child := {enter s i j s.flags (some idx) with groups := idx}
    match name with
    | none => return child
    | some site =>
      if let some (lo,hi) := s.seen[site.name]? then
        throw (pairErr cs lo hi site.lo site.hi "duplicate capture group name")
      return {child with
        seen := s.seen.insert site.name (site.lo,site.hi)
        revNames := (site.name,idx) :: s.revNames}

private def endGroup (cs : Array Char) (s : Parser) (i : Nat) : Except String Parser :=
  match s.stack with
  | [] => .error (Atom.err cs i (i+1) "unopened group")
  | fr::rest =>
    if s.depth == 251 then .error (Atom.err cs fr.opening (i+1)
      "exceed the maximum number of nested parentheses/brackets (250)")
    else
    let body := finishParts s.parts
    let a := match fr.index with | none => body | some n => capture n body
    .ok (push {s with depth := s.depth-1, stack := rest, flags := fr.savedFlags, parts := fr.savedParts} a (i+1))

private def quantify (cs : Array Char) (s : Parser) (i : Nat) (c : Char) :
    Except String Parser := do
  let missing := fun _ : Unit => Atom.err cs i (i+1) "repetition operator missing expression"
  if !s.parts.canRepeat then throw (missing ())
  let a :: rest := s.parts.terms | throw (missing ())
  let (low, high, j) ← match c with
    | '*' => pure (0, none, i+1)
    | '+' => pure (1, none, i+1)
    | '?' => pure (0, some 1, i+1)
    | _   => counted cs s.flags.ignoreSpace i
  let q := skip cs s.flags.ignoreSpace j
  let ungreedy := cs[q]? == some '?'
  let greedy := if ungreedy then s.flags.swapGreed else !s.flags.swapGreed
  let r := repetition a low high greedy
  return {s with
    cursor := if ungreedy then q+1 else q
    parts := {s.parts with terms := r::rest}}

private def step (cs : Array Char) (s : Parser) (i : Nat) (c : Char) : Except String Parser := do
  match c with
  | '(' => beginGroup cs s i
  | ')' => endGroup cs s i
  | '|' =>
    let p : Parts := {choices := joinRev cat s.parts.terms :: s.parts.choices}
    return {s with parts := p, cursor := i+1}
  | '*' | '+' | '?' | '{' => quantify cs s i c
  | '[' =>
    let (cl,j) ← Atom.bracket cs i s.flags
    return push s (measured (.cls cl s.flags)) j
  | '\\' =>
    let (a,j) ← Atom.escape cs i s.flags
    return push s (measured a) j
  | '.' => return push s (measured (.dot s.flags)) (i+1)
  | '^' =>
    let anchor := if s.flags.multi then PosTest.lineStart else PosTest.start
    return push s (measured (.pos anchor s.flags)) (i+1)
  | '$' =>
    let anchor := if s.flags.multi then PosTest.lineEnd else PosTest.finish
    return push s (measured (.pos anchor s.flags)) (i+1)
  | _ => return push s (measured (.lit c s.flags)) (i+1)

private def package (a : Node) (groups : Nat) (names : List (String × Nat)) : Except String Pat :=
  if a.units > budget then .error sizeError else .ok ⟨a.expr, groups, names⟩

-- Every token advances by at least one scalar (also the contract of the two
-- Atom entry points). A separate frame stack handles arbitrary group nesting.
private def parseLoop (cs : Array Char) : Nat → Parser → Except String Pat
  | 0, _ => .error "error: invalid regex parser did not advance\n"
  | k+1, s =>
    let i := skip cs s.flags.ignoreSpace s.cursor
    match cs[i]? with
    | none =>
      match s.stack with
      | fr::_ => .error (Atom.err cs fr.opening (fr.opening+1) "unclosed group")
      | [] => match s.deferred with
         | some reason => .error reason
         | none => package (finishParts s.parts) s.groups s.revNames.reverse
    | some c => do
      match step cs s i c with
      | .ok s' => parseLoop cs k s'
      | .error reason =>
        -- A malformed pattern takes precedence over a class translation
        -- error. Continue parsing the same token without resolving classes.
        if !["Unicode property not found\n", "Unicode property value not found\n",
             "Unicode not allowed here\n"].any (fun suffix => reason.endsWith suffix) then throw reason
        let s' ← step cs {s with flags := {s.flags with syntaxOnly := true}} i c
        parseLoop cs k {s' with flags := s.flags, deferred := s.deferred.orElse (fun _ => some reason)}

private def fixedPat (s : String) (f : Flags) (word : Bool) : Except String Pat :=
  -- Direct equivalent of escaping every metacharacter. No flag declaration
  -- or capture syntax in the user's fixed string can leak into the parser.
  let wb := measured (.pos .boundary f)
  let ini := if word then [wb] else []
  let rev := s.toList.foldl (fun vs c => measured (.lit c f) :: vs) ini
  let terms := if word then wb::rev else rev
  package (joinRev cat terms) 0 []

def compile (opts : Options) : Except String Pat :=
  let (f, word) := cliFlags opts.flags
  if opts.fixed then fixedPat opts.find f word
  else
    -- Deliberately *not* a group: with -f w, a|b becomes \ba|b\b.
    let pattern := if word then "\\b" ++ opts.find ++ "\\b" else opts.find
    let cs := pattern.toList.toArray
    parseLoop cs (cs.size+1) {flags := f}

end Sd.Pattern
