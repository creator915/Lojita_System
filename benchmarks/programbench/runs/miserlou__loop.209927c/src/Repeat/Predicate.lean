import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Repeat.Host
namespace Repeat.Predicate

open LojitaCtx.Posix Repeat.Host

private abbrev PredM := ExceptT String Sys

private inductive StatTest where
  | existsPath
  | kind (k : FileKind)
  | modeBit (mask : Nat)
  | hasSize
  | owned (group : Bool)

private inductive Unary where
  | lengthTest (wantEmpty : Bool)
  | stat (follow : Bool) (which : StatTest)
  | access (mode : Nat)
  | terminal

private def unary? : String → Option Unary
  | "-n" => some (.lengthTest false)
  | "-z" => some (.lengthTest true)
  | "-e" => some (.stat true .existsPath)
  | "-f" => some (.stat true (.kind .regular))
  | "-d" => some (.stat true (.kind .directory))
  | "-b" => some (.stat true (.kind .block))
  | "-c" => some (.stat true (.kind .tty))
  | "-p" => some (.stat true (.kind .fifo))
  | "-S" => some (.stat true (.kind .socket))
  | "-L" | "-h" => some (.stat false (.kind .symlink))
  | "-u" => some (.stat true (.modeBit 0o4000))
  | "-g" => some (.stat true (.modeBit 0o2000))
  | "-k" => some (.stat true (.modeBit 0o1000))
  | "-s" => some (.stat true .hasSize)
  | "-O" => some (.stat true (.owned false))
  | "-G" => some (.stat true (.owned true))
  | "-r" => some (.access 4)
  | "-w" => some (.access 2)
  | "-x" => some (.access 1)
  | "-t" => some .terminal
  | _ => none

private inductive Rel where
  | eq | ne | lt | le | gt | ge

private def Rel.holds : Rel → Ordering → Bool
  | .eq, .eq | .lt, .lt | .gt, .gt | .ne, .lt | .ne, .gt
  | .le, .lt | .le, .eq | .ge, .gt | .ge, .eq => true
  | _, _ => false

private inductive FileRel where
  | newer | older | same

private inductive Binary where
  | str (rel : Rel)
  | num (rel : Rel)
  | file (rel : FileRel)

private def binary? : String → Option Binary
  | "=" => some (.str .eq)
  | "!=" => some (.str .ne)
  | "<" => some (.str .lt)
  | ">" => some (.str .gt)
  | "-eq" => some (.num .eq)
  | "-ne" => some (.num .ne)
  | "-lt" => some (.num .lt)
  | "-le" => some (.num .le)
  | "-gt" => some (.num .gt)
  | "-ge" => some (.num .ge)
  | "-nt" => some (.file .newer)
  | "-ot" => some (.file .older)
  | "-ef" => some (.file .same)
  | _ => none

private def decimalDigit (c : Char) := '0' ≤ c && c ≤ '9'
private def asciiSpace (c : Char) := c == ' ' || ('\t' ≤ c && c ≤ '\r')

-- Accumulate only within the range of a signed 64-bit operand.
private def decimalDigits (limit : Nat) : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if decimalDigit c then
      let m := 10 * acc + (c.toNat - '0'.toNat)
      if m ≤ limit then decimalDigits limit rest m else none
    else if asciiSpace c && rest.all asciiSpace then some acc else none

private def number (s : String) : PredM Int := do
  let chars := s.toList.dropWhile asciiSpace
  let (negative, digits) := match chars with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, chars)
  let bad := "Illegal number: " ++ s
  let d :: ds := digits | throw bad
  if !decimalDigit d then throw bad
  let limit := if negative then 9223372036854775808 else 9223372036854775807
  let some n := decimalDigits limit ds (d.toNat - '0'.toNat) | throw bad
  return if negative then -(Int.ofNat n) else Int.ofNat n

private def pathStat (cwd path : String) (follow : Bool) : Sys (Option StatObs) := do
  if path.isEmpty then return none
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes (absolute cwd path)) follow))).toSys hFs
  return match r with | .ok s => some s | _ => none

private def checkStat (st : StatObs) : StatTest → Sys Bool
  | .existsPath => pure true
  | .kind k => pure (st.kind == k)
  | .modeBit mask => pure ((st.mode &&& mask) != 0)
  | .hasSize => pure (st.size != 0)
  | .owned group => do
    let .ok si ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | return false
    return if group then si.egid == st.gid else si.euid == st.uid

private def unary (cwd : String) (op : Unary) (arg : String) : PredM Bool := do
  match op with
  | .lengthTest empty => return arg.isEmpty == empty
  | .terminal =>
    let n ← number arg
    if n < 0 then return false
    let r ← liftM (FreeSys.call (PolyOp.getAttr (.isatty n.toNat)).toSys hTty)
    return match r with | .ok b => b | _ => false
  | .access mode =>
    if arg.isEmpty then return false
    let r ← liftM (FreeSys.call
      (PolyOp.getAttr (.access none (bytes (absolute cwd arg)) mode true)).toSys hFs)
    return match r with | .ok () => true | _ => false
  | .stat follow which =>
    let some st ← liftM (pathStat cwd arg follow) | return false
    liftM (checkStat st which)

private def binary (cwd lhs : String) (op : Binary) (rhs : String) : PredM Bool := do
  match op with
  | .str rel => return rel.holds (compare lhs rhs)
  | .num rel =>
    let l ← number lhs
    let r ← number rhs
    return rel.holds (compare l r)
  | .file rel =>
    let some l ← liftM (pathStat cwd lhs true) | return false
    let some r ← liftM (pathStat cwd rhs true) | return false
    return match rel with
      | .newer => decide (l.mtimeNs > r.mtimeNs)
      | .older => decide (l.mtimeNs < r.mtimeNs)
      | .same => l.ino == r.ino && l.dev == r.dev

-- Classify once. An operator word can still be an ordinary operand (notably
-- in one-word tests and on either side of a binary primary).
private inductive Role where
  | word (truth : Bool)
  | neg | conj | disj | left | right
  | un (op : Unary)
  | bin (op : Binary)

private structure Word where
  raw : String
  role : Role

private def classify (s : String) : Word :=
  ⟨s, match s with
    | "!" => .neg
    | "-a" => .conj
    | "-o" => .disj
    | "(" => .left
    | ")" => .right
    | _ => match unary? s, binary? s with
      | some u, _ => .un u
      | _, some b => .bin b
      | none, none => .word (!s.isEmpty)⟩

private def Word.truth (w : Word) : Bool := match w.role with
  | .word b => b
  | _ => true

-- 'disj' holds completed alternatives, 'conj' the current AND clause.
-- Opening a group saves all three fields, including any pending negation.
private structure Level where
  disj : Bool := false
  conj : Bool := true
  neg : Bool := false

private def Level.add (s : Level) (b : Bool) : Level :=
  {s with conj := s.conj && (if s.neg then !b else b), neg := false}

private def Level.value (s : Level) : Bool := s.disj || s.conj

private inductive Phase where
  | operand (prev : String)
  | operator (prev : String)

private def argExpected (word : String) := word ++ ": argument expected"
private def unexpected (word : String) := word ++ ": unexpected operator"

private structure Cursor where
  phase : Phase
  level : Level := {}
  outer : List Level := []

-- In addition to the current word, a primary can consume zero, one, or
-- two words of lookahead. The payload is always taken verbatim from argv.
private def advance (cwd : String) (w : Word) (rest : List Word) :
    Cursor → PredM (Nat × Cursor)
  | ⟨.operator prev, s, outer⟩ => do
    match w.role with
    | .conj => return (0, ⟨.operand w.raw, s, outer⟩)
    | .disj => return (0, ⟨.operand w.raw, {disj := s.value}, outer⟩)
    | .right =>
      match outer with
      | [] => throw (unexpected prev)
      | saved :: tail => return (0, ⟨.operator w.raw, saved.add s.value, tail⟩)
    | _ => if outer.isEmpty then throw (unexpected prev) else throw "closing paren expected"
  | ⟨.operand _, s, outer⟩ => do
    if let op :: rhs :: _ := rest then
      if let .bin b := op.role then
        let v ← binary cwd w.raw b rhs.raw
        return (2, ⟨.operator rhs.raw, s.add v, outer⟩)
    match w.role, rest with
    | .neg, _ :: _ => return (0, ⟨.operand w.raw, {s with neg := !s.neg}, outer⟩)
    | .left, next :: _ =>
      if let .right := next.role then
        return (1, ⟨.operator next.raw, s.add false, outer⟩)
      else
        return (0, ⟨.operand w.raw, {}, s :: outer⟩)
    | .un u, arg :: _ =>
      let v ← unary cwd u arg.raw
      return (1, ⟨.operator arg.raw, s.add v, outer⟩)
    | _, [op] =>
      if let .bin _ := op.role then throw (argExpected op.raw)
      else return (0, ⟨.operator w.raw, s.add w.truth, outer⟩)
    | _, _ => return (0, ⟨.operator w.raw, s.add w.truth, outer⟩)

-- A single pass through argv, with one saved level per open parenthesis.
-- Both sides of a connective are tested: a true LHS of -o, for example,
-- doesn't hide a malformed number on the right. Each step consumes a word.
private def scan (cwd : String) : List Word → Nat → Cursor → PredM Bool
  | [], _, ⟨.operand prev, s, []⟩ =>
    if prev == "-a" || prev == "-o" then pure (s.add false).value else throw (argExpected prev)
  | [], _, ⟨.operand prev, _, _ :: _⟩ => throw (argExpected prev)
  | [], _, ⟨.operator _, s, []⟩ => pure s.value
  | [], _, ⟨.operator _, _, _ :: _⟩ => throw "closing paren expected"
  | _ :: rest, skip+1, c => scan cwd rest skip c
  | w :: rest, 0, c => do
    let (skip, c') ← advance cwd w rest c
    scan cwd rest skip c'

private def compound (cwd : String) (ws : List Word) : PredM Bool :=
  scan cwd ws 0 {phase := .operand ""}

private def two (cwd : String) (a b : Word) : PredM Bool :=
  match a.role with
  | .neg => pure (!b.truth)
  | .un op => unary cwd op b.raw
  | _ => compound cwd [a, b]

private def three (cwd : String) (a b c : Word) : PredM Bool := do
  match a.role, b.role, c.role with
  | _, .bin op, _ => binary cwd a.raw op c.raw
  | .neg, _, _ => return !(← two cwd b c)
  | .left, _, .right => return b.truth
  | _, _, _ => compound cwd [a, b, c]

private def expression (cwd : String) : List Word → PredM Bool
  | [] => pure false
  | [a] => pure a.truth
  | [a,b] => two cwd a b
  | [a,b,c] => three cwd a b c
  | [a,b,c,d] => do
    match a.role, d.role with
    | .neg, _ => return !(← three cwd b c d)
    | .left, .right => two cwd b c
    | _, _ => compound cwd [a,b,c,d]
  | ws => compound cwd ws

private def result (name : String) : Except String Bool → Option (Nat × String)
  | .ok b => some (if b then 0 else 1, "")
  | .error msg => some (2, "sh: 1: " ++ name ++ ": " ++ msg ++ "\n")

/-- Evaluate an already-split argument vector. No expansion, shell invocation,
    or process-wide change of directory is involved. -/
def run (cwd : String) (argv : List String) : Repeat.Host.Sys (Option (Nat × String)) := do
  match argv with
  | "test" :: args => return result "test" (← (expression cwd (args.map classify)).run)
  | "[" :: args =>
    match args.reverse with
    | z :: rest => if z.startsWith "]" then return result "[" (← (expression cwd (rest.reverse.map classify)).run) else return result "[" (.error "missing ]")
    | _ => return result "[" (.error "missing ]")
  | _ => return none

end Repeat.Predicate
