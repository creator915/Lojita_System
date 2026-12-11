import Amber.Pattern
import Amber.ReSyntax
import Amber.ReClass
import Amber.ReUnicode
namespace Amber.ParseRe
open Pattern ReSyntax

-- Within one group, hold the current branch and preceding alternatives
-- in reverse order. Only the most recent term is a quantifier operand.
private structure Level where
  terms : List Expr := []
  branches : List Expr := []
  canRepeat : Bool := false

private def add (l : Level) (e : Expr) : Level :=
  { l with terms := e :: l.terms, canRepeat := true }

-- Balance long concatenations/alternations without changing their order.
private def pairs (op : Expr → Expr → Expr) : List Expr → List Expr
  | a :: b :: rest => op b a :: pairs op rest
  | rest => rest

private def joinRev (op : Expr → Expr → Expr) (es : List Expr) : Expr :=
  go es.length es
where
  go : Nat → List Expr → Expr
    | _, [] => .empty
    | _, [e] => e
    | 0, e :: rest => rest.foldl (fun x y => op y x) e
    | n + 1, terms => go n (pairs op terms)

private def branch (l : Level) : Level :=
  { branches := joinRev .seq l.terms :: l.branches }

private def finish (l : Level) : Expr :=
  joinRev .alt (joinRev .seq l.terms :: l.branches)

private structure Frame where
  outer : Level
  saved : Flags
  capture : Option Nat

private structure Captures where
  next : Nat := 1
  revNames : List (String × Nat) := []

private inductive Opening where
  | capturing (name : Option String)
  | scoped (flags : Flags)
  | change (flags : Flags)

private def setFlag (f : Flags) (onOff : Bool) : Char → Option Flags
  | 'i' => some { f with insensitive := onOff }
  | 'm' => some { f with multi := onOff }
  | 's' => some { f with dotAll := onOff }
  | 'R' => some { f with crlf := onOff }
  | 'U' => some { f with swap := onOff }
  | 'x' => some { f with verbose := onOff }
  | 'u' => some { f with unicode := onOff }
  | _ => none

private def flagList : List Char → Flags → List Char → Bool → Bool → Option (Opening × List Char)
  | [], _, _, _, _ => none
  | c :: tail, f, seen, enable, needFlag => do
    if c == ':' then
      if needFlag then none else return (.scoped f, tail)
    else if c == ')' then
      if seen.isEmpty || needFlag then none else return (.change f, tail)
    else if c == '-' then
      if !enable then none else flagList tail f seen false true
    else if seen.contains c then none
    else
      let f ← setFlag f enable c
      flagList tail f (c :: seen) enable false

private def validName : List Char → Bool
  | [] => false
  | c :: cs =>
    (c == '_' || ReUnicode.alphabetic c) && cs.all fun x =>
      x == '_' || x == '.' || x == '[' || x == ']' || ReUnicode.alphabetic x || ReUnicode.number x

private def named (cs : List Char) : Option (Opening × List Char) := do
  let (name, rest) ← through '>' cs
  if !validName name then none else return (.capturing (some (String.ofList name)), rest)

private def openGroup (f : Flags) : List Char → Option (Opening × List Char)
  | '?' :: 'P' :: '<' :: rest => named rest
  | '?' :: '<' :: rest => named rest
  | '?' :: rest => flagList rest f [] true false
  | rest => some (.capturing none, rest)

-- Decimal repeat counts are unsigned 32-bit integers, not arbitrary
-- Nat values. Reject overflow rather than silently truncating.
private def decimal (f : Flags) : Nat → List Char → Nat → Bool → Option (Nat × List Char)
  | 0, _, _, _ => none
  | fuel + 1, cs, n, seen =>
    let cs := skip f cs
    match cs with
    | c :: rest =>
      if asciiDigit c then
        let n := n * 10 + (c.toNat - 48)
        if n > 0xffffffff then none else decimal f fuel rest n true
      else if seen then some (n, cs) else none
    | [] => if seen then some (n, []) else none

private def counted (f : Flags) (fuel : Nat) (cs : List Char) :
    Option (Nat × Option Nat × List Char) := do
  -- Spaces surrounding a bound are padding. Only extended mode
  -- ignores whitespace (and comments) between the digits themselves.
  let pad := fun xs => if f.verbose then skip f xs else xs.dropWhile ReUnicode.space
  let (low, cs) ← decimal f fuel (pad cs) 0 false
  match pad cs with
  | '}' :: tail => return (low, some low, tail)
  | ',' :: rest =>
    match pad rest with
    | '}' :: tail => return (low, none, tail)
    | cs =>
      let (high, afterHigh) ← decimal f fuel cs 0 false
      let '}' :: tail := pad afterHigh | none
      if high < low then none else return (low, some high, tail)
  | _ => none

private def quantify (f : Flags) (fuel : Nat) (l : Level) (q : Char) (cs : List Char) :
    Option (Level × List Char) := do
  if !l.canRepeat then none else
    let a :: prior := l.terms | none
    let (low, high, tail) ← match q with
      | '?' => some (0, some 1, cs)
      | '*' => some (0, none, cs)
      | '+' => some (1, none, cs)
      | _ => counted f fuel cs
    let (greedy, rest) := match skip f tail with
      | '?' :: rest => (f.swap, rest)
      | rest => (!f.swap, rest)
    return ({ l with terms := .repeat a low high greedy :: prior }, rest)

private def fromEscape (f : Flags) : Escape → Option Expr
  | .lit c byte =>
    if !f.unicode && byte && c.toNat ≥ 128 then none
    else some (.atom (literal f c))
  | .cls p => safeAtom f p
  | .anchor a => some (.anchor a)

private def run : Nat → List Char → Flags → Level → List Frame → Captures → Option Parsed
  | 0, _, _, _, _, _ => none
  | fuel + 1, cs, f, l, stack, caps => do
    match skip f cs with
    | [] =>
      if stack.isEmpty then return ⟨finish l, caps.revNames.reverse⟩ else none
    | c :: rest =>
      match c with
      | '(' =>
        let (kind, tail) ← openGroup f (skip f rest)
        match kind with
        | .change flags => run fuel tail flags { l with canRepeat := false } stack caps
        | .scoped flags => run fuel tail flags {} (⟨l, f, none⟩ :: stack) caps
        | .capturing name =>
          let ns ← match name with
            | none => some caps.revNames
            | some n =>
              if caps.revNames.any (fun kv => kv.1 == n) then none
              else some ((n, caps.next) :: caps.revNames)
          run fuel tail f {} (⟨l, f, some caps.next⟩ :: stack) ⟨caps.next + 1, ns⟩
      | ')' =>
        let ctx :: ss := stack | none
        let inside := finish l
        let e := match ctx.capture with
          | none => inside
          | some idx => .group idx inside
        run fuel rest ctx.saved (add ctx.outer e) ss caps
      | '|' => run fuel rest f (branch l) stack caps
      | '*' | '?' | '+' | '{' =>
        let (l, tail) ← quantify f fuel l c rest
        run fuel tail f l stack caps
      | '[' =>
        let (e, tail) ← ReClass.parseClass f fuel rest
        run fuel tail f (add l e) stack caps
      | '\\' =>
        let (esc, tail) ← escape f rest
        let e ← fromEscape f esc
        run fuel tail f (add l e) stack caps
      | '^' => run fuel rest f (add l (.anchor (bol f))) stack caps
      | '$' => run fuel rest f (add l (.anchor (eol f))) stack caps
      | '.' =>
        let e ← safeAtom f (dot f)
        run fuel rest f (add l e) stack caps
      | _ => run fuel rest f (add l (.atom (literal f c))) stack caps

-- One outer iteration consumes at least one character before recurring;
-- the extra iteration validates EOF (in particular, the open-group stack).
def parse (pat : String) : Option Pattern.Parsed :=
  let cs := pat.toList
  run (cs.length + 1) cs {} {} [] {}

end Amber.ParseRe
