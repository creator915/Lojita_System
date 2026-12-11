import Chrom.Types
namespace Chrom.ProgScan

open Chrom.Types

abbrev Cs := List Char

def token (kind value : String) : Tok := ⟨kind, value⟩

def white (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || c.toNat == 0xa0 || c.toNat == 0x85 ||
    (0x2000 ≤ c.toNat && c.toNat ≤ 0x200a) || c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x3000

def asciiStart (c : Char) : Bool := c.isAlpha || c == '_'
def wideLetter (c : Char) : Bool :=
  let n := c.toNat
  (0xc0 ≤ n && n ≤ 0x2ff && n != 0xd7 && n != 0xf7) ||
  (0x370 ≤ n && n ≤ 0x1fff && !white c) ||
  (0x2c00 ≤ n && n ≤ 0xd7af && (n < 0x3000 || n ≥ 0x3040)) ||
  (0xf900 ≤ n && n ≤ 0xfaff) || (0xff21 ≤ n && n ≤ 0xff5a) ||
  (0x20000 ≤ n && n ≤ 0x2ffff)
def idStart (c : Char) : Bool := asciiStart c || wideLetter c
def decimal (c : Char) : Bool := c.isDigit || (0xff10 ≤ c.toNat && c.toNat ≤ 0xff19) || (0x660 ≤ c.toNat && c.toNat ≤ 0x669)
def ident (c : Char) : Bool := idStart c || decimal c || (0x300 ≤ c.toNat && c.toNat ≤ 0x36f)
def octal (c : Char) : Bool := '0' ≤ c && c ≤ '7'
def hex (c : Char) : Bool := c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
def binary (c : Char) : Bool := c == '0' || c == '1'
def charIn (s : String) (c : Char) : Bool := s.toList.contains c
def atC (s : Cs) (i : Nat := 0) : Char := s[i]?.getD '\x00'
def starts (cs : Cs) (pat : String) : Bool := pat.toList.isPrefixOf cs
def has (cs : Cs) (c : Char) : Bool := cs.head? == some c
def getS (cs : Cs) (n : Nat) : String := String.ofList (cs.take n)

def countAux (p : Char → Bool) : Cs → Nat → Nat
  | [], n => n
  | c :: cs, n => if p c then countAux p cs (n + 1) else n
def count (p : Char → Bool) (cs : Cs) := countAux p cs 0
def digitsSep (p : Char → Bool) (s : Cs) : Nat :=
  let rec loop : Cs → Nat → Nat
    | '_' :: d :: cs, n => if p d then loop cs (n+2) else n
    | d :: cs, n => if p d then loop cs (n+1) else n
    | [], n => n
  loop s 0

def endDelim (delim : String) (esc singleLine : Bool) (cs : Cs) : Option Nat :=
  let rec go (s : Cs) (n : Nat) : Option Nat :=
    match s with
    | [] => none
    | c :: tail =>
      if starts s delim then some (n + delim.length)
      else if singleLine && c == '\n' then none
      else if esc && c == '\\' then
        match tail with
        | [] => none
        | _ :: more => go more (n + 2)
      else go tail (n+1)
  go cs 0

def exponent (cs : Cs) (markers : String := "eE") (underscore : Bool := false) : Nat :=
  if !charIn markers (atC cs) then 0 else
  let i := if charIn "+-" (atC cs 1) then 2 else 1
  let tail := cs.drop i
  if !decimal (atC tail) then 0 else i + (if underscore then digitsSep decimal tail else count decimal tail)

def lineLen (cs : Cs) (includeNL : Bool := false) : Nat :=
  let n := count (· != '\n') cs
  if includeNL && atC cs n == '\n' then n+1 else n

structure Frag where
  ts : List Tok
  rest : Cs
  deriving Inhabited

def part (k : String) (s : Cs) (n : Nat) : Frag :=
  ⟨[token k (getS s n)], s.drop n⟩

def spanPart (k : String) (s : Cs) (p : Char → Bool) : Frag := part k s (count p s)

def prepend (k v : String) (f : Frag) : Frag :=
  if v.isEmpty then f else ⟨token k v :: f.ts, f.rest⟩

def findOp (cs : Cs) (ops : List String) : Option String := ops.find? (starts cs)

def classify (w dflt : String) (groups : List (String × List String)) : String :=
  match groups.find? (fun g => g.2.contains w) with
  | some g => g.1
  | none => dflt

def baseNum (cs : Cs) (baseChars kind : String) (p : Char → Bool) (under : Bool := false) : Option (String × Nat) :=
  if has cs '0' && charIn baseChars (atC cs 1) then
    let n := count (fun c => p c || (under && c == '_')) (cs.drop 2)
    if n > 0 then some (kind,n+2) else none
  else none

-- Several lexers scan a virtual final newline. A newline token made entirely
-- of this sentinel is suppressed, but a comment/string spanning it retains it.
def runSteps {σ : Type} (step : σ → Char → Cs → σ × Frag) (init : σ) (s : String)
    (ensureNewline : Bool := false) : List Tok :=
  let extra := ensureNewline && !s.isEmpty && !s.endsWith "\n"
  let cs := (if extra then s ++ "\n" else s).toList
  let rec go : Nat → σ → Cs → List Tok → List Tok
    | 0, _, rest, acc =>
      if rest.isEmpty then acc.reverse else (token "Error" (String.ofList rest) :: acc).reverse
    | n+1, state, c::tail, acc =>
      let (next, f) := step state c tail
      let acc' := f.ts.foldl (fun a t => if t.val.isEmpty then a else t :: a) acc
      if f.rest.isEmpty then
        match acc' with
        | t::more => if extra && t.val == "\n" then more.reverse else acc'.reverse
        | [] => []
      else go n next f.rest acc'
    | _+1, _, [], acc => acc.reverse
  go (cs.length+1) init cs []

def exactHex (cs : Cs) (n : Nat) : Bool := (cs.take n).length == n && (cs.take n).all hex

def escLen (cs : Cs) (simple : String) (octMax : Nat := 3) (xLen : Nat := 2)
    (unicode : Bool := true) : Nat :=
  match cs with
  | '\\' :: d :: rest =>
    if charIn simple d then 2
    else if octal d && octMax > 0 then 2 + min (octMax-1) (count octal rest)
    else if d == 'x' && xLen > 0 && exactHex rest xLen then 2+xLen
    else if unicode && d == 'u' && exactHex rest 4 then 6
    else if unicode && d == 'U' && exactHex rest 8 then 10
    else 0
  | _ => 0

end Chrom.ProgScan

