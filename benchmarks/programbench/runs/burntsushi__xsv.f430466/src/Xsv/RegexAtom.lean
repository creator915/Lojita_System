import Xsv.RegexCase
import Xsv.RegexChars
import Xsv.RegexVM
namespace Xsv.RegexAtom
open Xsv.RegexChars Xsv.RegexVM

structure Flags where
  insensitive : Bool := false
  multi : Bool := false
  dotNL : Bool := false
  unicode : Bool := true
  spaced : Bool := false
  deriving Inhabited

structure Diag where
  pos : Nat
  width : Nat
  reason : String

abbrev Result := Except Diag
abbrev Source := Array Char

def bad (i width : Nat) (why : String) : Result α := .error ⟨i, max 1 width, why⟩

def slice (s : Source) (i j : Nat) := String.ofList (s.extract i j).toList

def skipWhile (s : Source) (p : Char → Bool) (i : Nat) : Nat :=
  go (s.size - i) i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j => if (s[j]?).any p then go k (j+1) else j

def trivia (s : Source) (f : Flags) (start : Nat) : Nat :=
  if f.spaced then go (s.size - start + 1) start else start
where
  go : Nat → Nat → Nat
    | 0, i => i
    | k+1, i =>
      let j := skipWhile s (white true) i
      if s[j]? == some '#' then go k (skipWhile s (· != '\n') (j+1)) else j

def folded (f : Flags) (p : Pred) : Pred :=
  if f.insensitive then Xsv.RegexCase.anyCase f.unicode p else p

private def negate (neg : Bool) (p : Pred) : Pred :=
  if neg then fun c => !(p c) else p

def literal (f : Flags) (c : Char) (raw : Bool := false) : Expr :=
  if f.unicode || c.toNat < 128 || raw then .atom f.unicode (folded f (· == c))
  else (String.utf8EncodeChar c).foldr (fun b e =>
    joinSeq (.atom false (fun x => x.toNat == b.toNat)) e) .eps

inductive Escape where
  | lit (c : Char) (raw : Bool)
  | cls (p : Pred)
  | assertion (a : Assertion)

def Escape.expr (f : Flags) : Escape → Expr
  | .lit c raw => literal f c raw
  | .cls p => .atom f.unicode p
  | .assertion a => .check a

private def hexVal (c : Char) :=
  if c.isDigit then c.toNat - 48 else c.toLower.toNat - 97 + 10

private def hexEsc (s : Source) (i : Nat) (tag : Char) : Result (Escape × Nat) := do
  let start := i+2
  let braced := s[start]? == some '{'
  let a := if braced then start+1 else start
  let digits := if tag == 'x' then 2 else if tag == 'u' then 4 else 8
  let z := if braced then skipWhile s hexDigit a else min (a+digits) s.size
  if z == a || (!braced && z < a + digits) then
    return ← bad i (s.size-i) "incomplete escape sequence, reached end of pattern prematurely"
  let chars := (s.extract a z).toList
  if !(chars.all hexDigit) || (braced && s[z]? != some '}') then
    return ← bad i (z-i+1) "invalid hexadecimal digit"
  let n := chars.foldl (fun v c => 16*v + hexVal c) 0
  let stop := if braced then z+1 else z
  if n > 1114111 || (55296 ≤ n && n < 57344) then
    return ← bad i (stop-i) "hexadecimal literal is not a Unicode scalar value"
  return (.lit (Char.ofNat n) (tag == 'x' && !braced), stop)

private def propertyEsc (s : Source) (f : Flags) (i : Nat) (negative : Bool) :
    Result (Escape × Nat) := do
  let j := i+2
  let some c := s[j]? | return ← bad i 2 "incomplete escape sequence, reached end of pattern prematurely"
  let (name, neg, z) ← if c == '{' then do
    let negated := s[j+1]? == some '^'
    let a := if negated then j+2 else j+1
    let stop := skipWhile s (· != '}') a
    if s[stop]? != some '}' then return ← bad i (stop-i) "incomplete escape sequence, reached end of pattern prematurely"
    pure (slice s a stop, negative != negated, stop+1)
  else pure (String.singleton c, negative, j+1)
  if !f.unicode then return ← bad i (z-i) "Unicode not allowed here"
  let some p := property? (name.replace ":" "=")
    | return ← bad i (z-i) "Unicode property not found"
  return (.cls (negate neg (folded f p)), z)

def escape (s : Source) (f : Flags) (i : Nat) : Result (Escape × Nat) := do
  let some c := s[i+1]?
    | return ← bad i 1 "incomplete escape sequence, reached end of pattern prematurely"
  let z := i+2
  match c with
  | 'n' => return (.lit '\n' false,z)
  | 'r' => return (.lit '\r' false,z)
  | 't' => return (.lit '\t' false,z)
  | 'a' => return (.lit (Char.ofNat 7) false,z)
  | 'f' => return (.lit (Char.ofNat 12) false,z)
  | 'v' => return (.lit (Char.ofNat 11) false,z)
  | 'A' => return (.assertion (.start false),z)
  | 'z' => return (.assertion (.stop false),z)
  | 'b' | 'B' => return (.assertion (.boundary f.unicode (c == 'b')),z)
  | 'd' | 'D' => return (.cls (negate (c == 'D') (digit f.unicode)),z)
  | 's' | 'S' => return (.cls (negate (c == 'S') (white f.unicode)),z)
  | 'w' | 'W' => return (.cls (negate (c == 'W') (word f.unicode)),z)
  | 'x' | 'u' | 'U' => hexEsc s i c
  | 'p' | 'P' => propertyEsc s f i (c == 'P')
  | _ =>
    if c.isDigit then bad i 2 "backreferences are not supported"
    else if c.toNat ≤ 127 && !c.isAlpha then return (.lit c false,z)
    else bad i 2 "unrecognized escape sequence"

private structure Member where
  test : Pred
  endpoint : Option Char

private def oneChar (f : Flags) (c : Char) := Member.mk (folded f (· == c)) (some c)

private def posixAt? (s : Source) (f : Flags) (i : Nat) : Option (Member × Nat) := do
  if s[i+1]? != some ':' then none else
    let neg := s[i+2]? == some '^'
    let j := if neg then i+3 else i+2
    let z := skipWhile s Char.isAlpha j
    if s[z]? != some ':' || s[z+1]? != some ']' then none else
      let p ← posix? (slice s j z)
      return (⟨negate neg (folded f p), none⟩, z+2)

private inductive SetOp where | inter | diff | xor

private def SetOp.apply : SetOp → Pred → Pred → Pred
  | .inter, p,q => fun c => p c && q c
  | .diff, p,q => fun c => p c && !q c
  | .xor, p,q => fun c => p c != q c

private structure ClassAcc where
  saved : Option (SetOp × Pred) := none
  unionTerm : Option Pred := none

private def ClassAcc.result (a : ClassAcc) : Pred :=
  let term := a.unionTerm.getD (fun _ => false)
  match a.saved with
  | none => term
  | some (op, p) => op.apply p term

private def ClassAcc.push (a : ClassAcc) (q : Pred) : ClassAcc :=
  {a with unionTerm := some <| match a.unionTerm with
    | none => q
    | some p => fun c => p c || q c}

private def opAt? (s : Source) (i : Nat) : Option SetOp :=
  if s[i]? != s[i+1]? then none else
    match s[i]? with
    | some '&' => some .inter
    | some '-' => some .diff
    | some '~' => some .xor
    | _ => none

private def afterOpen (s : Source) (f : Flags) (i : Nat) : Bool × Nat :=
  let j := trivia s f (i+1)
  if s[j]? == some '^' then (true, j+1) else (false, j)

mutual
  private def classMember (s : Source) (f : Flags) : Nat → Nat → Result (Member × Nat)
    | 0, i => bad i 1 "unclosed character class"
    | k+1, i => do
      let some c := s[i]? | return ← bad i 1 "unclosed character class"
      if c == '[' then
        if let some posix := posixAt? s f i then return posix
        let (neg,j) := afterOpen s f i
        let (p,z) ← classLoop s f k i j neg true {}
        return (⟨p,none⟩,z)
      if c == '\\' then
        let (e,z) ← escape s f i
        match e with
        | .lit x raw =>
          if !f.unicode && !raw && x.toNat ≥ 128 then return ← bad i (z-i) "Unicode not allowed here"
          return (oneChar f x,z)
        | .cls p => return (⟨p,none⟩,z)
        | .assertion _ => bad i (z-i) "invalid escape sequence found in character class"
      else
        if !f.unicode && c.toNat ≥ 128 then return ← bad i 1 "Unicode not allowed here"
        return (oneChar f c,i+1)
  termination_by structural fuel _ => fuel

  private def classLoop (s : Source) (f : Flags) :
      Nat → Nat → Nat → Bool → Bool → ClassAcc → Result (Pred × Nat)
    | 0, openAt, _, _, _, _ => bad openAt 1 "unclosed character class"
    | k+1, openAt, cursor, neg, first, acc => do
      let i := trivia s f cursor
      let some c := s[i]? | return ← bad openAt 1 "unclosed character class"
      if c == ']' && !first then return (negate neg acc.result, i+1)
      if let some op := opAt? s i then
        return ← classLoop s f k openAt (i+2) neg false ⟨some (op,acc.result),none⟩
      let (a,z) ← classMember s f k i
      let j := trivia s f z
      let next := trivia s f (j+1)
      if s[j]? == some '-' && s[j+1]? != some '-' && s[next]? != some ']' && next < s.size then
        let (b,stop) ← classMember s f k next
        let (some lo, some hi) := (a.endpoint,b.endpoint)
          | return ← bad i (stop-i) "invalid range boundary, must be a literal"
        if hi.toNat < lo.toNat then
          return ← bad i (stop-i) "invalid character class range, the start must be <= the end"
        let q := folded f (fun ch => between ch lo.toNat hi.toNat)
        classLoop s f k openAt stop neg false (acc.push q)
      else classLoop s f k openAt z neg false (acc.push a.test)
  termination_by structural fuel _ _ _ _ _ => fuel
end

def bracket (s : Source) (f : Flags) (i : Nat) : Result (Expr × Nat) := do
  let (neg,j) := afterOpen s f i
  let (p,z) ← classLoop s f (2 * (s.size - i) + 3) i j neg true {}
  return (.atom f.unicode p,z)

end Xsv.RegexAtom
