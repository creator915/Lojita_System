import LojitaCtx.Posix.Types
namespace Ag.RegexBase

/-- Offsets in both the pattern and subject are byte offsets. A sentinel
    distinct from every byte lets the lexer also handle embedded NUL. -/
@[inline] def byteAt (d : ByteArray) (i : Nat) : Nat :=
  if h : i < d.size then d[i].toNat else 256

@[inline] def lower (n : Nat) : Nat := if 65 ≤ n && n ≤ 90 then n + 32 else n
@[inline] def digit (n : Nat) : Bool := 48 ≤ n && n ≤ 57
@[inline] def alpha (n : Nat) : Bool := 97 ≤ lower n && lower n ≤ 122
@[inline] def wordByte (n : Nat) : Bool := n == 95 || digit n || alpha n
def space (n : Nat) : Bool := n == 32 || (9 ≤ n && n ≤ 13)
def hexDigit (n : Nat) : Bool := digit n || (97 ≤ lower n && lower n ≤ 102)
def hexValue (n : Nat) : Nat := if digit n then n - 48 else lower n - 87

structure Flags where
  ci : Bool := false
  lines : Bool := true
  dotAll : Bool := false
  extended : Bool := false
  ungreedy : Bool := false
  noCapture : Bool := false
  dupNames : Bool := false
  deriving Inhabited

structure Fault where
  offset : Nat
  why : String
  deriving Inhabited

def bad {α : Type} (i : Nat) (why : String) : Except Fault α :=
  .error ⟨i, why⟩

def diagnostic (f : Fault) : String :=
  "ERR: Bad regex! pcre_compile() failed at position " ++ toString f.offset ++
  ": " ++ f.why ++ "\nIf you meant to search for a literal string, run ag with -Q\n"

def makeTable (f : Nat → Bool) : ByteArray := Id.run do
  let mut t := ByteArray.empty
  for n in [:256] do
    t := t.push (if f n then 1 else 0)
  return t

inductive Atom where
  | byte (value : Nat) (ci : Bool)
  | set (table : ByteArray)
  | dot (dotAll : Bool)
  deriving Inhabited

def litAtom (v : Nat) (ci : Bool) : Atom := .byte (if ci then lower v else v) ci

@[inline] def Atom.accept (a : Atom) (n : Nat) : Bool :=
  match a with
  | .byte v ci => (if ci then lower n else n) == v
  | .set t => byteAt t n == 1
  | .dot all => all || n != 10

inductive Mark where
  | bol (lines : Bool)
  | eol (lines : Bool)
  | bos
  | eos
  | beforeLastLF
  | origin
  | boundary (positive : Bool)
  deriving Inhabited

inductive Key where
  | num (i : Nat)
  | name (s : String)
  deriving Inhabited

abbrev Names := List (String × Nat)

def Key.slot (names : Names) : Key → Option Nat
  | .num i => some i
  | .name s => (names.find? (fun p => p.1 == s)).map Prod.snd

inductive Rx where
  | eps
  | fail
  | atom (a : Atom)
  | mark (m : Mark)
  | cat (a b : Rx)
  | alt (a b : Rx)
  | many (lo : Nat) (hi : Option Nat) (greedy : Bool) (body : Rx)
  | capture (slot : Nat) (body : Rx)
  | ref (key : Key) (ci : Bool)
  | look (positive : Bool) (body : Rx)
  | atomic (body : Rx)
  | cond (key : Key) (yes no : Rx)
  | rewind (width : Nat)
  | resetStart
  deriving Inhabited

def litRx (v : Nat) (f : Flags) : Rx := .atom (litAtom v f.ci)

def seqRev : List Rx → Rx
  | [] => .eps
  | r :: rs => rs.foldl (fun acc a => .cat a acc) r

def altRev : List Rx → Rx
  | [] => .fail
  | r :: rs => rs.foldl (fun acc a => .alt a acc) r

/-- Fixed-width analysis for each top-level branch of a lookbehind. -/
def width : Rx → Option Nat
  | .eps | .fail | .mark _ | .look _ _ | .resetStart => some 0
  | .atom _ => some 1
  | .cat a b => do return (← width a) + (← width b)
  | .alt a b | .cond _ a b => do
    let n ← width a
    if n == (← width b) then return n else none
  | .many lo (some hi) _ b => do
    if lo == hi then return hi * (← width b) else none
  | .capture _ b | .atomic b => width b
  | _ => none

structure Parsed where
  tree : Rx
  slots : Nat
  names : Names
  deriving Inhabited

end Ag.RegexBase

