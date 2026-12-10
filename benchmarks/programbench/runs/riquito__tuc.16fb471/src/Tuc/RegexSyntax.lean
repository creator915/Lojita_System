import Tuc.RegexUnicode
import Tuc.RegexVM
namespace Tuc.RegexSyntax
open Tuc.RegexVM

abbrev Chars := Array Char
abbrev Pred := Nat → Bool

structure Flags where
  unicode : Bool := true
  insensitive : Bool := false
  multiline : Bool := false
  crlf : Bool := false
  dotall : Bool := false
  swapGreed : Bool := false
  verbose : Bool := false
  deriving Inhabited

structure Diag where
  start : Nat
  stop : Nat
  message : String
  other : Option (Nat × Nat) := none

abbrev Result := Except Diag

def err {α : Type} (s e : Nat) (msg : String) : Result α :=
  .error { start := s, stop := e, message := msg }

def atC (cs : Chars) (i : Nat) : Char := cs[i]?.getD (Char.ofNat 0)

def slice (cs : Chars) (s e : Nat) : String :=
  String.ofList (cs.extract s e).toList

def skipWhile (cs : Chars) (f : Char → Bool) (i : Nat) : Nat :=
  go (cs.size-i) i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | n+1, j => if f (atC cs j) then go n (j+1) else j

-- In x mode comments/space are insignificant at token boundaries,
-- including those in a bracket expression. Escapes see the raw input.
def skip (cs : Chars) (f : Flags) (i : Nat) : Nat :=
  if f.verbose then go (cs.size-i) i else i
where
  go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j =>
      let c := atC cs j
      if c == '#' then go k (skipWhile cs (· != '\n') (j+1))
      else if Tuc.RegexUnicode.white c.toNat then go k (j+1)
      else j

def asciiAlpha (n : Nat) : Bool := (65 <= n && n <= 90) || (97 <= n && n <= 122)
def asciiDigit (n : Nat) : Bool := 48 <= n && n <= 57
def asciiSpace (n : Nat) : Bool := n == 32 || (9 <= n && n <= 13)

private def asciiAlnum (n : Nat) : Bool := asciiAlpha n || asciiDigit n

def posix : String → Option Pred
  | "alnum" => some asciiAlnum
  | "alpha" => some asciiAlpha
  | "ascii" => some (· < 128)
  | "blank" => some fun n => n == 32 || n == 9
  | "cntrl" => some fun n => n < 32 || n == 127
  | "digit" => some asciiDigit
  | "graph" => some fun n => 33 <= n && n <= 126
  | "lower" => some fun n => 97 <= n && n <= 122
  | "print" => some fun n => 32 <= n && n <= 126
  | "punct" => some fun n => 33 <= n && n <= 126 && !asciiAlnum n
  | "space" => some asciiSpace
  | "upper" => some fun n => 65 <= n && n <= 90
  | "word" => some Tuc.RegexUnicode.asciiWord
  | "xdigit" => some fun n => asciiDigit n || (65 <= n && n <= 70) || (97 <= n && n <= 102)
  | _ => none

def folded (f : Flags) (p : Pred) : Pred :=
  if f.insensitive then Tuc.RegexUnicode.inCaseClosure f.unicode p else p

def negated (neg : Bool) (p : Pred) : Pred := if neg then fun n => !(p n) else p

inductive Leaf where
  | literal (cp : Nat) (byteEscape : Bool := false)
  | cls (test : Pred)
  | assertion (g : Guard)

def Leaf.expr (f : Flags) : Leaf → Expr
  | .cls p => .atom f.unicode p
  | .assertion g => .guard g
  | .literal cp raw =>
    if f.unicode || raw || cp < 128 then .atom f.unicode (folded f (· == cp))
    else (String.utf8EncodeChar (Char.ofNat cp)).foldr
      (fun b r => Expr.seq (.atom false (· == b.toNat)) r) .eps

private def incomplete := "incomplete escape sequence, reached end of pattern prematurely"

private def hexValue (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 <= n && n <= 57 then some (n-48)
  else if 65 <= n && n <= 70 then some (n-55)
  else if 97 <= n && n <= 102 then some (n-87)
  else none

private def hexDigits (cs : Chars) (j count : Nat) : Result Nat :=
  go count j 0
where
  go : Nat → Nat → Nat → Result Nat
    | 0, _, a => .ok a
    | k+1, i, a =>
      if i >= cs.size then err i i incomplete
      else match hexValue (atC cs i) with
      | none => err i (i+1) "invalid hexadecimal digit"
      | some v => go k (i+1) (min 0x110000 (a*16+v))

private def hexEscape (cs : Chars) (start : Nat) (tag : Char) : Result (Leaf × Nat) := do
  let j := start+2
  let braced := atC cs j == '{'
  let count := if tag == 'x' then 2 else if tag == 'u' then 4 else 8
  let (cp, stop) ← if braced then do
      let close := skipWhile cs (· != '}') (j+1)
      if close == j+1 && close < cs.size then err j (close+1) "hexadecimal literal empty"
      else
        let v ← hexDigits cs (j+1) (close-j-1)
        if close >= cs.size then err j close incomplete else pure (v, close+1)
    else do
      let v ← hexDigits cs j count
      pure (v, j+count)
  if cp > 0x10FFFF || (0xD800 <= cp && cp <= 0xDFFF) then
    err (if braced then j+1 else j) (if braced then stop-1 else stop) "hexadecimal literal is not a Unicode scalar value"
  else return (.literal cp (!braced && tag == 'x'), stop)

private def perl (f : Flags) (tag : Char) : Pred :=
  let p := match tag.toLower with
    | 's' => if f.unicode then Tuc.RegexUnicode.white else asciiSpace
    | 'd' => if f.unicode then Tuc.RegexUnicode.decimal else asciiDigit
    | _ => if f.unicode then Tuc.RegexUnicode.word else Tuc.RegexUnicode.asciiWord
  negated tag.isUpper (folded f p)

private def propEscape (cs : Chars) (f : Flags) (i : Nat) (neg : Bool) : Result (Leaf × Nat) := do
  let j := i+2
  if j >= cs.size then return ← err j j incomplete
  let braced := atC cs j == '{'
  let endName := if braced then skipWhile cs (· != '}') (j+1) else j+1
  if braced && endName >= cs.size then return ← err endName endName incomplete
  let nm := slice cs (if braced then j+1 else j) endName
  let stop := if braced then endName+1 else endName
  if !f.unicode then return ← err i stop "Unicode not allowed here"
  let (nm, neg) := match nm.splitOn "!=" with
    | [a,b] => (a ++ "=" ++ b, !neg)
    | _ => (nm, neg)
  let some p := Tuc.RegexUnicode.property nm | err i stop (Tuc.RegexUnicode.propertyFailure nm)
  return (.cls (negated neg (folded f p)), stop)

private def boundEscape (cs : Chars) (f : Flags) (i : Nat) : Result (Leaf × Nat) := do
  let j := i+2
  if atC cs j == '{' && j+1 == cs.size then
    return ← err i cs.size "found either the beginning of a special word boundary or a bounded repetition on a \\b with an opening brace, but no closing brace"
  if atC cs j != '{' || (!(atC cs (j+1)).isAlpha && atC cs (j+1) != '-') then
    return (.assertion (.boundary .change f.unicode), j)
  let e := skipWhile cs (fun c => c.isAlpha || c == '-') (j+1)
  let k : Option WordPos := match slice cs (j+1) e with
    | "start" => some .start | "end" => some .stop
    | "start-half" => some .startHalf | "end-half" => some .stopHalf
    | _ => none
  if atC cs e != '}' then return ← err j e "special word boundary assertion is either unclosed or contains an invalid character"
  let some kind := k | err (j+1) e "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
  return (.assertion (.boundary kind f.unicode), e+1)

def escape (cs : Chars) (f : Flags) (i : Nat) : Result (Leaf × Nat) := do
  let c := atC cs (i+1)
  let endPos := i+2
  if i+1 >= cs.size then return ← err i (i+1) incomplete
  match c with
  | 'a' => return (.literal 7, endPos)
  | 'f' => return (.literal 12, endPos)
  | 't' => return (.literal 9, endPos)
  | 'n' => return (.literal 10, endPos)
  | 'r' => return (.literal 13, endPos)
  | 'v' => return (.literal 11, endPos)
  | 'x' | 'u' | 'U' => hexEscape cs i c
  | 'p' | 'P' => propEscape cs f i (c == 'P')
  | 's' | 'S' | 'w' | 'W' | 'd' | 'D' => return (.cls (perl f c), endPos)
  | 'A' => return (.assertion (.bol false false), endPos)
  | 'z' => return (.assertion (.eol false false), endPos)
  | 'b' => boundEscape cs f i
  | 'B' => return (.assertion (.boundary .same f.unicode), endPos)
  | '<' => return (.assertion (.boundary .start f.unicode), endPos)
  | '>' => return (.assertion (.boundary .stop f.unicode), endPos)
  | _ =>
    if c.isDigit then err i endPos "backreferences are not supported"
    else if c.toNat < 128 && !c.isAlpha then return (.literal c.toNat, endPos)
    else err i endPos "unrecognized escape sequence"

end Tuc.RegexSyntax
