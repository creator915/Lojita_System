import Spin.Types
import Spin.Runes
import Spin.TomlBase
import Spin.TomlLex
namespace Spin.RxBase

open Spin.Types Spin.TomlBase

inductive Node where
  | empty
  | lit (test : Char → Bool)
  | anchor (test : Chars → Nat → Bool)
  | seq (l r : Node)
  | alt (l r : Node)
  | cap (r : Node)
  | repeat (r : Node) (least : Nat) (most : Option Nat) (greedy : Bool)
  deriving Inhabited

structure Flags where
  insensitive : Bool := false
  multiline : Bool := false
  dotNL : Bool := false
  verbose : Bool := false
  unicode : Bool := true
  swap : Bool := false
  crlf : Bool := false
  deriving Inhabited

def bothAt {α : Type} (p q : Loc) (msg : String) : Result α := .error ⟨q,msg,some p⟩

def rxErr (pat : String) (e : Diag) : String :=
  let ls := pat.splitOn "\n"
  let before := (pat.take e.lo).toString.splitOn "\n"
  let ln := before.length
  let col := (before.getLast?.getD "").length
  let caret := String.ofList (List.replicate (max 1 (e.hi-e.lo)) '^')
  let mark := match e.related with
    | some p =>
      let old := (pat.take p.lo).toString.splitOn "\n"
      if old.length == ln && p.hi ≤ e.lo then
        spaces (old.getLast?.getD "").length ++ String.ofList (List.replicate (max 1 (p.hi-p.lo)) '^') ++
          spaces (e.lo-p.hi) ++ caret
      else spaces col ++ caret
    | none => spaces col ++ caret
  let lines := if ls.length ≤ 1 then ["    " ++ pat, "    " ++ mark] else Id.run do
    let border := String.ofList (List.replicate 79 '~')
    let mut res := [border]
    for (line,i) in ls.zipIdx do
      let idx := toString (i+1) ++ ": "
      res := (idx ++ line) :: res
      if i+1 == ln then res := (spaces idx.length ++ mark) :: res
      else if let some p := e.related then
        let old := (pat.take p.lo).toString.splitOn "\n"
        if old.length == i+1 then res := (spaces (idx.length+(old.getLast?.getD "").length) ++ String.ofList (List.replicate (max 1 (p.hi-p.lo)) '^')) :: res
    return (border :: res).reverse
  let lines := lines ++ ["error: " ++ e.msg]
  "Error:   × Regex error: regex parse error:\n" ++
    String.join ((lines.flatMap wrapped).map fun l => "  │ " ++ l ++ "\n") ++
    "  ╰─▶ regex parse error:\n" ++
    String.join ((lines.flatMap (fun l => wrapAux 72 (l.length+1) l.toList)).map fun l => "      " ++ l ++ "\n") ++
    "  help: Verify that your regex pattern is valid.\n\n"

def intRange (lo hi : Nat) (c : Char) := lo ≤ c.toNat && c.toNat ≤ hi

def digit (u : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c.isDigit else u && Spin.Runes.digit c

def space (u : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c == ' ' || intRange 9 13 c else u && Spin.Runes.space c

def letter (u : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlpha else u && Spin.Runes.alphabetic c

def wordChar (u : Bool) (c : Char) : Bool :=
  if c.toNat < 128 then c.isAlphanum || c == '_' else u && Spin.Runes.word c

def testWord (u : Bool) (kind : String) (s : Chars) (i : Nat) : Bool :=
  let l := i > 0 && wordChar u (atC s (i-1))
  let r := i < s.size && wordChar u (atC s i)
  match kind with
  | "start" => !l && r | "end" => l && !r | "start-half" => !l | "end-half" => !r
  | "not" => l == r | _ => l != r

structure UnitPat where
  plain : Option Char
  test : Char → Bool
  deriving Inhabited

def withCase (f : Flags) (p : Char → Bool) :=
  if f.insensitive then Spin.Runes.caseless f.unicode p else p

def chr (f : Flags) (c : Char) : UnitPat :=
  ⟨some c, withCase f (· == c)⟩

def asciiTest : String → Option (Char → Bool)
  | "alnum" => some Char.isAlphanum | "alpha" => some Char.isAlpha
  | "ascii" => some (·.toNat < 128) | "blank" => some (fun c => c == ' ' || c == '\t')
  | "cntrl" => some (fun c => c.toNat < 32 || c.toNat == 127)
  | "digit" => some Char.isDigit | "lower" => some Char.isLower | "upper" => some Char.isUpper
  | "print" => some (intRange 32 126) | "graph" => some (intRange 33 126)
  | "punct" => some (fun c => intRange 33 126 c && !c.isAlphanum)
  | "space" => some (space false) | "word" => some (wordChar false)
  | "xdigit" => some (fun c => (Spin.TomlLex.hexDigit c).isSome)
  | _ => none

def inverse (neg : Bool) (p : Char → Bool) := fun c => neg != p c

def escUnit (s : Chars) (f : Flags) (i : Nat) : Result (UnitPat × Nat) := do
  let j := i+1
  let c := atC s j
  let incomplete := "incomplete escape sequence, reached end of pattern prematurely"
  if j ≥ s.size then return ← failAt i j incomplete
  if c.isDigit then return ← failAt i (j+1) "backreferences are not supported"
  if let some v := [('a','\x07'),('f','\x0c'),('t','\t'),('r','\r'),('n','\n'),('v','\x0b')].lookup c then
    return (chr f v,j+1)
  let p? := match c.toLower with
    | 's' => some (space f.unicode)
    | 'w' => some (wordChar f.unicode)
    | 'd' => some (digit f.unicode)
    | _ => none
  if let some p := p? then
    if !f.unicode && c.isUpper then return ← failAt i (j+1) "pattern can match invalid UTF-8"
    return (⟨none,inverse c.isUpper p⟩,j+1)
  if c == 'p' || c == 'P' then
    let a := j+1
    if a ≥ s.size then return ← failAt a a incomplete
    let braces := atC s a == '{'
    let start := if braces then a+1 else a
    let stop := if braces then span (· != '}') s start else start+1
    let endIdx := if braces then stop+1 else stop
    if stop ≥ s.size && braces then return ← failAt i stop "incomplete escape sequence, reached end of pattern prematurely"
    if !f.unicode then return ← failAt i endIdx "Unicode not allowed here"
    match Spin.Runes.property (sub s start stop) with
    | .ok p => return (⟨none,inverse c.isUpper (withCase f p)⟩,endIdx)
    | .error msg => return ← failAt i endIdx msg
  if c == 'x' || c == 'u' || c == 'U' then
    let braces := atC s (j+1) == '{'
    let start := if braces then j+2 else j+1
    let endIdx := if braces then span (· != '}') s start
      else start + (if c == 'x' then 2 else if c == 'u' then 4 else 8)
    for k in [start:endIdx] do
      if k ≥ s.size then return ← failAt k k incomplete
      if (Spin.TomlLex.hexDigit (atC s k)).isNone then return ← failAt k (k+1) "invalid hexadecimal digit"
    if endIdx ≥ s.size && braces then return ← failAt endIdx endIdx incomplete
    if endIdx == start then return ← failAt (start-1) (endIdx+1) "hexadecimal literal empty"
    let d := (Spin.TomlLex.digitsVal 16 (s.extract start endIdx).toList).getD 0
    if d > 0x10ffff || (0xd800 ≤ d && d ≤ 0xdfff) then
      return ← failAt start endIdx "hexadecimal literal is not a Unicode scalar value"
    if c == 'x' && !braces && d ≥ 128 && !f.unicode then
      return ← failAt i endIdx "pattern can match invalid UTF-8"
    return (chr f (Char.ofNat d), if braces then endIdx+1 else endIdx)
  if c.isAlpha || c.toNat ≥ 128 then return ← failAt i (j+1) "unrecognized escape sequence"
  pure (chr f c,j+1)

def verboseSkipAux (s : Chars) : Nat → Nat → Nat
  | 0,i => i
  | n+1,i =>
    let j := span (space true) s i
    if atC s j == '#' then verboseSkipAux s n (span (· != '\n') s j) else j

def skip (s : Chars) (f : Flags) (i : Nat) :=
  if f.verbose then verboseSkipAux s (s.size-i+1) i else i

end Spin.RxBase


