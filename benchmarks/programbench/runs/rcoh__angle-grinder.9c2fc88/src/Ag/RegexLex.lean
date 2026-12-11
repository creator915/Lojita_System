import Ag.RegexBase
namespace Ag.RegexLex
open Ag.RegexBase

abbrev Input := Array Char

def part (s : Input) (i j : Nat) : String := String.ofList (s.extract i j).toList

def invalid {α : Type} (i endPos : Nat) (msg : String) : Except Issue α :=
  .error { atPos := i, width := max 1 (endPos-i), msg := msg }

def spanAux (s : Input) (p : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if s[i]?.any p then spanAux s p n (i+1) else i

def span (s : Input) (i : Nat) (p : Char → Bool) := spanAux s p (s.size-i) i

def spaceAux (s : Input) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | n+1, i, comment =>
    match s[i]? with
    | none => i
    | some c =>
      if comment then spaceAux s n (i+1) (c != '\n')
      else if c == '#' then spaceAux s n (i+1) true
      else if spaceCode c.toNat true then spaceAux s n (i+1) false else i

def skip (s : Input) (f : Flags) (i : Nat) : Nat :=
  if f.extended then spaceAux s (s.size-i) i false else i

def posix? : String → Option Family
  | "alnum" => some .alnum
  | "alpha" => some .alpha
  | "ascii" => some .ascii
  | "blank" => some .blank
  | "cntrl" => some .cntrl
  | "digit" => some .digit
  | "graph" => some .graph
  | "lower" => some .lower
  | "print" => some .print
  | "punct" => some .punct
  | "space" => some .space
  | "upper" => some .upper
  | "word" => some .word
  | "xdigit" => some .xdigit
  | _ => none

def propKey (s : String) : String :=
  String.ofList (s.toList.filterMap fun c =>
    if c == '_' || c == '-' || spaceCode c.toNat false then none else some c.toLower)

def property? (text : String) : Option CSet :=
  let name := propKey text
  let name := (name.splitOn "=").getLast?.getD name
  match name with
  | "nd" | "n" | "digit" | "decimalnumber" | "decimaldigitnumber" | "number" =>
    some (.prop .digit true)
  | "l" | "letter" | "alphabetic" | "alpha" => some (.prop .alpha true)
  | "ll" | "lowercase" | "lowercaseletter" => some (.prop .lower true)
  | "lu" | "uppercase" | "uppercaseletter" => some (.prop .upper true)
  | "space" | "whitespace" => some (.prop .space true)
  | "m" | "mark" => some (.prop .mark true)
  | "ascii" => some (.prop .ascii true)
  | "any" => some (.neg .empty)
  | "greek" | "grek" => some (.union (.range 0x370 0x3FF) (.range 0x1F00 0x1FFF))
  | "latin" | "latn" => some (.union (.prop .alpha false)
      (.union (.range 0xC0 0x2B8) (.range 0x1E00 0x1EFF)))
  | "cyrillic" | "cyrl" => some (.range 0x400 0x52F)
  | "arabic" | "arab" => some (.union (.range 0x600 0x6FF) (.range 0x750 0x77F))
  | "hebrew" | "hebr" => some (.range 0x590 0x5FF)
  | "han" | "hani" => some (.union (.range 0x3400 0x4DBF)
      (.union (.range 0x4E00 0x9FFF) (.range 0x20000 0x2FA1F)))
  | "hiragana" | "hira" => some (.range 0x3041 0x309F)
  | "katakana" | "kana" => some (.range 0x30A1 0x30FF)
  | "hangul" | "hang" => some (.union (.range 0x1100 0x11FF) (.range 0xAC00 0xD7A3))
  | _ => none

inductive Esc where
  | lit (c : Char)
  | set (s : CSet)
  | guard (a : Anchor)

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-48)
  else if within c.toNat 65 70 then some (c.toNat-55)
  else if within c.toNat 97 102 then some (c.toNat-87) else none

def hexEscape (s : Input) (i digits : Nat) : Except Issue (Esc × Nat) := do
  let j := i+2
  let braced := s[j]? == some '{'
  let k := j + (if braced then 1 else 0)
  let z := if braced then span s k (fun c => (hexVal c).isSome) else min s.size (k+digits)
  if z == k || (!braced && z < k+digits) then
    return ← invalid i z "incomplete escape sequence, reached end of pattern prematurely"
  if braced && s[z]? != some '}' then
    return ← invalid k (z+1) "invalid hexadecimal digit"
  let mut n := 0
  for c in s.extract k z do
    let some d := hexVal c | return ← invalid k z "invalid hexadecimal digit"
    n := n*16+d
  let endPos := z+(if braced then 1 else 0)
  if n > 0x10FFFF || within n 0xD800 0xDFFF then
    return ← invalid i endPos "hexadecimal literal is not a Unicode scalar value"
  return (.lit (Char.ofNat n),endPos)

def wordGuard (s : Input) (i : Nat) : Except Issue (Esc × Nat) :=
  if s[i+2]? != some '{' then .ok (.guard .wordBoundary,i+2) else
  let j := span s (i+3) (fun c => c.isAlpha || c == '-')
  if s[j]? != some '}' then .ok (.guard .wordBoundary,i+2) else
  match part s (i+3) j with
  | "start" => .ok (.guard .wordStart,j+1)
  | "end" => .ok (.guard .wordEnd,j+1)
  | "start-half" => .ok (.guard .startHalf,j+1)
  | "end-half" => .ok (.guard .endHalf,j+1)
  | _ => .ok (.guard .wordBoundary,i+2)

def escape (s : Input) (i : Nat) (f : Flags) : Except Issue (Esc × Nat) := do
  let some c := s[i+1]? | return ← invalid i (i+1) "incomplete escape sequence, reached end of pattern prematurely"
  let j := i+2
  match c with
  | 'a' => return (.lit (Char.ofNat 7),j)
  | 'f' => return (.lit (Char.ofNat 12),j)
  | 'v' => return (.lit (Char.ofNat 11),j)
  | 'n' => return (.lit '\n',j)
  | 'r' => return (.lit '\r',j)
  | 't' => return (.lit '\t',j)
  | 'x' => hexEscape s i 2
  | 'u' => hexEscape s i 4
  | 'U' => hexEscape s i 8
  | 'b' => wordGuard s i
  | 'B' => return (.guard .nonBoundary,j)
  | '<' => return (.guard .wordStart,j)
  | '>' => return (.guard .wordEnd,j)
  | 'A' => return (.guard .startText,j)
  | 'z' => return (.guard .endText,j)
  | 'w' => return (.set (.prop .word f.unicode),j)
  | 'W' => return (.set (.neg (.prop .word f.unicode)),j)
  | 'd' => return (.set (.prop .digit f.unicode),j)
  | 'D' => return (.set (.neg (.prop .digit f.unicode)),j)
  | 's' => return (.set (.prop .space f.unicode),j)
  | 'S' => return (.set (.neg (.prop .space f.unicode)),j)
  | 'p' | 'P' =>
    let (name,z) ← if s[j]? == some '{' then do
        let k := span s (j+1) (· != '}')
        if s[k]? != some '}' then return ← invalid i k "incomplete escape sequence, reached end of pattern prematurely"
        pure (part s (j+1) k,k+1)
      else do
        let some ch := s[j]? | return ← invalid i j "incomplete escape sequence, reached end of pattern prematurely"
        pure (String.singleton ch,j+1)
    if !f.unicode then return ← invalid i z "Unicode not allowed here"
    let some p := property? name | return ← invalid i z "Unicode property not found"
    return (.set (if c == 'p' then p else .neg p),z)
  | _ =>
    if c.isDigit then return ← invalid i j "backreferences are not supported"
    if c.isAlpha || c.toNat ≥ 128 then return ← invalid i j "unrecognized escape sequence"
    return (.lit c,j)

structure Element where
  set : CSet
  literal : Option Char

def element (s : Input) (i : Nat) (f : Flags) : Except Issue (Element × Nat) := do
  let some c := s[i]? | return ← invalid i i "unclosed character class"
  if c != '\\' then return (⟨.one c,some c⟩,i+1)
  let (e,j) ← escape s i f
  match e with
  | .lit v => return (⟨.one v,some v⟩,j)
  | .set p => return (⟨p,none⟩,j)
  | .guard _ => invalid i j "invalid escape sequence found in character class"

inductive Bin where | inter | sub | xor

def binOp (s : Input) (i : Nat) : Option Bin :=
  if s[i]? != s[i+1]? then none else
    match s[i]? with
    | some '&' => some .inter
    | some '-' => some .sub
    | some '~' => some .xor
    | _ => none

structure Bracket where
  start : Nat
  inverted : Bool
  acc : CSet := .empty
  lhs : Option (CSet × Bin) := none
  initial : Bool := true

def Bracket.finish (b : Bracket) : CSet :=
  match b.lhs with
  | none => b.acc
  | some (s,.inter) => .inter s b.acc
  | some (s,.sub) => .sub s b.acc
  | some (s,.xor) => .xor s b.acc

def Bracket.add (b : Bracket) (p : CSet) : Bracket :=
  { b with initial := false, acc := match b.acc with
    | .empty => p
    | s => .union s p }

def newBracket (s : Input) (f : Flags) (i : Nat) : Bracket × Nat :=
  let k := skip s f (i+1)
  let neg := s[k]? == some '^'
  (⟨i,neg,.empty,none,true⟩,if neg then k+1 else k)

def asciiBracket? (s : Input) (i : Nat) : Option (CSet × Nat) := do
  if s[i+1]? != some ':' then none else
  let neg := s[i+2]? == some '^'
  let a := i + (if neg then 3 else 2)
  let z := span s a Char.isAlpha
  if s[z]? != some ':' || s[z+1]? != some ']' then none else
  let fam ← posix? (part s a z)
  let p := CSet.prop fam false
  return (if neg then .neg p else p,z+2)

def bracketLoop (s : Input) (f : Flags) :
    Nat → Nat → Bracket → List Bracket → Except Issue (CSet × Nat)
  | 0, _, b, _ => invalid b.start (b.start+1) "unclosed character class"
  | n+1, pos, b, stack => do
    let i := skip s f pos
    let some c := s[i]? | return ← invalid b.start (b.start+1) "unclosed character class"
    if c == ']' && !b.initial then
      let p := if b.inverted then .neg b.finish else b.finish
      match stack with
      | [] => return (p,i+1)
      | parent :: rest => return ← bracketLoop s f n (i+1) (parent.add p) rest
    if let some op := binOp s i then
      return ← bracketLoop s f n (i+2)
        { b with acc := .empty, lhs := some (b.finish,op), initial := false } stack
    if c == '[' then
      if let some (p,j) := asciiBracket? s i then
        return ← bracketLoop s f n j (b.add p) stack
      let (inner,j) := newBracket s f i
      return ← bracketLoop s f n j inner (b::stack)
    let (a,j) ← element s i f
    let j := skip s f j
    if s[j]? == some '-' && s[j+1]? != some '-' then
      let k := skip s f (j+1)
      if s[k]?.isSome && s[k]? != some ']' then
        let (h,z) ← element s k f
        let some lo := a.literal | return ← invalid i j "invalid range boundary, must be a literal"
        let some hi := h.literal | return ← invalid k z "invalid range boundary, must be a literal"
        if s[k]? == some '[' then return ← invalid k z "invalid range boundary, must be a literal"
        if lo.toNat > hi.toNat then return ← invalid i z "invalid character class range, the start must be <= the end"
        return ← bracketLoop s f n z (b.add (.range lo.toNat hi.toNat)) stack
    bracketLoop s f n j (b.add a.set) stack

def bracket (s : Input) (i : Nat) (f : Flags) : Except Issue (CSet × Nat) :=
  let (b,j) := newBracket s f i
  bracketLoop s f (s.size+1-j) j b []

end Ag.RegexLex
