import Rnr.RxUnicode
import Rnr.RxCase
namespace Rnr.RxBase

open Rnr.RxUnicode

abbrev Input := Array Char
abbrev Pred := Char → Bool
abbrev Span := Nat × Nat

structure Problem where
  marks : List Span
  message : String
  deriving Inhabited

abbrev Parse := Except Problem

def bad {α : Type} (lo hi : Nat) (msg : String) : Parse α :=
  .error ⟨[(lo, hi)], msg⟩

def atChar (s : Input) (i : Nat) : Char := (s[i]?).getD '\x00'

def part (s : Input) (a b : Nat) : String := String.ofList ((s.extract a b).toList)

def whileAux (s : Input) (p : Pred) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if p (atChar s i) then whileAux s p n (i+1) else i

def adv (s : Input) (i : Nat) (p : Pred) := whileAux s p (s.size - i) i

def white (c : Char) := member r_bin_White_Space c

def skipAux (s : Input) : Nat → Nat → Nat
  | 0, i => i
  | fuel+1, i =>
    if i ≥ s.size then i
    else if white (atChar s i) then skipAux s fuel (i+1)
    else if atChar s i == '#' then skipAux s fuel (adv s (i+1) (· != '\n'))
    else i

def skip (x : Bool) (s : Input) (i : Nat) := if x then skipAux s (s.size-i) i else i

def repeatedChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def linePos (s : Input) (i : Nat) : Nat × Nat :=
  (s.extract 0 i).foldl (fun (st : Nat × Nat) c =>
    if c == '\n' then (st.1+1, 0) else (st.1, st.2+1)) (1,0)

def marker (rs : List Span) : String :=
  let n := rs.foldl (fun k p => max k (max (p.1+1) p.2)) 0
  String.ofList ((List.range n).map (fun i =>
    if rs.any (fun p => p.1 ≤ i && i < max p.2 (p.1+1)) then '^' else ' '))

def showProblem (s : Input) (p : Problem) : String := Id.run do
  let expr := String.ofList s.toList
  let head := "regex parse error:\n"
  let foot := "\nerror: " ++ p.message
  if !expr.contains '\n' then return head ++ "    " ++ expr ++ "\n    " ++ marker p.marks ++ foot
  let locs := p.marks.map (fun (a,b) => (linePos s a, linePos s b))
  let ls := expr.splitOn "\n"
  let width := (toString ls.length).length
  let bar := repeatedChar 79 '~'
  let mut msg := head ++ bar ++ "\n"
  let mut row := 0
  for l in ls do
    row := row+1
    if row < ls.length || l != "" then
      let label := toString row
      let l := (l.dropSuffix "\r").toString
      msg := msg ++ repeatedChar (width-label.length) ' ' ++ label ++ ": " ++ l ++ "\n"
      let rs := locs.filterMap (fun (a,b) => if a.1 == row && b.1 == row then some (a.2,b.2) else none)
      if !rs.isEmpty then msg := msg ++ repeatedChar (width+2) ' ' ++ marker rs ++ "\n"
  msg := msg ++ bar
  for (a,b) in locs do
    if a.1 != b.1 then
      msg := msg ++ "\non line " ++ toString a.1 ++ " (column " ++ toString (a.2+1) ++
        ") through line " ++ toString b.1 ++ " (column " ++ toString b.2 ++ ")"
  return msg ++ foot

structure Flags where
  insensitive : Bool := false
  unicode : Bool := true
  multiline : Bool := false
  dotAll : Bool := false
  crlf : Bool := false
  verbose : Bool := false
  ungreedy : Bool := false
  validate : Bool := true
  deriving Inhabited

def foldPred (f : Flags) (p : Pred) : Pred :=
  if f.insensitive then Rnr.RxCase.insensitive f.unicode p else p

def inRange (a b : Char) : Pred := fun c => a ≤ c && c ≤ b

def asciiWord (c : Char) : Bool := c.isAlphanum || c == '_'
def word (uni : Bool) : Pred := if uni then member r_perl_word else asciiWord

def perlClass (f : Flags) (code : Char) : Pred :=
  let pred : Pred := match code.toLower with
    | 'd' => if f.unicode then member r_gc_Decimal_Number else Char.isDigit
    | 's' => if f.unicode then white else (fun c => c == ' ' || ('\x09' ≤ c && c ≤ '\x0d'))
    | _ => word f.unicode
  if code == code.toLower then pred else fun c => !(pred c)

def asciiClass : String → Option Pred
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (fun c => c.toNat < 128)
  | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some Char.isDigit
  | "graph" => some (inRange '!' '~')
  | "lower" => some Char.isLower
  | "print" => some (inRange ' ' '~')
  | "punct" => some (fun c => inRange '!' '~' c && !c.isAlphanum)
  | "space" => some (fun c => c == ' ' || ('\x09' ≤ c && c ≤ '\x0d'))
  | "upper" => some Char.isUpper
  | "word" => some asciiWord
  | "xdigit" => some (fun c => c.isDigit || inRange 'a' 'f' c.toLower)
  | _ => none

inductive Look where
  | start | stop | lineStart | lineStop | boundary | nonboundary
  | wordStart | wordEnd | startHalf | endHalf
  deriving Inhabited, BEq

inductive Expr where
  | empty
  | atom (test : Pred) (cost : Nat := 4)
  | look (kind : Look) (f : Flags)
  | seq (a b : Expr)
  | alt (a b : Expr)
  | cap (idx : Nat) (body : Expr)
  | rep (body : Expr) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  deriving Inhabited

-- Size estimates are in eight-byte units (four per single-byte literal).
def lit (f : Flags) (c : Char) : Expr :=
  let n := c.toNat
  let width := if n < 128 then 1 else if n < 2048 then 2 else if n < 65536 then 3 else 4
  let extra := if f.insensitive && c.isAlpha then 6 else 0
  .atom (foldPred f (· == c)) (4*width + extra)

structure Pattern where
  body : Expr
  groups : Nat
  names : List (String × Nat)

end Rnr.RxBase
