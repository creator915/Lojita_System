import Hck.RegexAst
import Hck.Unicode
namespace Hck.RegexReader

open Hck.RegexAst

abbrev Input := Array Char
structure Err where
  pos : Nat
  width : Nat
  msg : String
  other : Option Nat := none
  deriving Inhabited

def errAt {α : Type} (pos : Nat) (msg : String) (width : Nat := 1) : Except Err α :=
  .error ⟨pos, width, msg, none⟩

def doubleErr {α : Type} (other pos : Nat) (msg : String) (width : Nat := 1) : Except Err α :=
  .error ⟨pos, width, msg, some other⟩

def ch (r : Input) (i : Nat) : Char := r[i]?.getD '\x00'

def takeAux (r : Input) (ok : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | k+1, i => if ok (ch r i) then takeAux r ok k (i+1) else i

def takeWhile (r : Input) (ok : Char → Bool) (i : Nat) := takeAux r ok (r.size-i) i
def slice (r : Input) (i j : Nat) := String.ofList (r.extract i j).toList

def skipAux (r : Input) : Nat → Nat → Bool → Nat
  | 0, i, _ => i
  | k+1, i, comment =>
    let c := ch r i
    if comment || c == '#' then skipAux r k (i+1) (c != '\n')
    else if white c.toNat then skipAux r k (i+1) false else i

def skip (r : Input) (f : Flags) (i : Nat) :=
  if f.extended then skipAux r (r.size-i) i false else i

def posixProp : String → Option PropKind
  | "alnum" => some .alnum
  | "alpha" => some .letter
  | "ascii" => some .ascii
  | "blank" => some .blank
  | "cntrl" => some .control
  | "digit" => some .digit
  | "graph" => some .graph
  | "lower" => some .lower
  | "print" => some .print
  | "punct" => some .punct
  | "space" => some .space
  | "upper" => some .upper
  | "word" => some .word
  | "xdigit" => some .hex
  | _ => none

def uniProp (name : String) : Option Chars := do
  let normalized := String.ofList <| name.toList.filterMap fun c =>
    if c == '_' || c == '-' || white c.toNat then none
    else some (if c == ':' then '=' else c.toLower)
  let key := match normalized.splitOn "=" with
    | [p,v] =>
      let p := match p with
        | "generalcategory" => "gc" | "script" => "sc"
        | "scriptextensions" => "scx" | _ => p
      p ++ "=" ++ v
    | _ => normalized
  let bounds ← (Hck.Unicode.lookup key).orElse fun _ =>
    if key.startsWith "is" then Hck.Unicode.lookup (key.drop 2).toString else none
  return .table bounds

def hexVal (c : Char) : Nat :=
  if c ≤ '9' then c.toNat-48 else c.toLower.toNat-87

def hexValue (r : Input) (i j : Nat) : Nat :=
  (r.extract i j).foldl (fun n c => min 0x110000 (n*16 + hexVal c)) 0

inductive Piece where
  | lit (n : Nat) (raw : Bool)
  | chars (set : Chars)
  | guard (g : Guard)
  deriving Inhabited

def parseHex (r : Input) (start : Nat) (c : Char) : Except Err (Piece × Nat) := do
  let i := start+2
  let braced := ch r i == '{'
  let a := if braced then i+1 else i
  let len := if c == 'x' then 2 else if c == 'u' then 4 else 8
  let stop := if braced then takeWhile r (fun t => asciiHex t.toNat) a else a+len
  if braced then
    if stop == r.size then
      return ← errAt start "incomplete escape sequence, reached end of pattern prematurely" (stop-start)
    if ch r stop != '}' then return ← errAt stop "invalid hexadecimal digit"
    if a == stop then return ← errAt i "hexadecimal literal empty" (stop+1-i)
  else
    let count := takeAux r (fun t => asciiHex t.toNat) (min len (r.size-a)) a
    if count < stop then
      if count ≥ r.size then
        return ← errAt start "incomplete escape sequence, reached end of pattern prematurely" (count-start)
      return ← errAt count "invalid hexadecimal digit"
  let n := hexValue r a stop
  let j := if braced then stop+1 else stop
  if n > 0x10FFFF || between n 0xD800 0xDFFF then
    return ← errAt start "hexadecimal literal is not a Unicode scalar value" (j-start)
  return (.lit n (c == 'x' && !braced), j)

def perl (p : PropKind) (uni inv : Bool) : Piece :=
  let cl := Chars.prop p uni
  .chars (if inv then .neg cl else cl)

def specialBoundary (name : String) : Option WordTest :=
  match name with
  | "start" => some .startWord
  | "end" => some .endWord
  | "start-half" => some .leftHalf
  | "end-half" => some .rightHalf
  | _ => none

def escape (r : Input) (f : Flags) (i : Nat) : Except Err (Piece × Nat) := do
  if i+1 ≥ r.size then return ← errAt i "incomplete escape sequence, reached end of pattern prematurely"
  let c := ch r (i+1)
  let j := i+2
  match c with
  | 't' => return (.lit 9 false, j)
  | 'n' => return (.lit 10 false, j)
  | 'r' => return (.lit 13 false, j)
  | 'v' => return (.lit 11 false, j)
  | 'f' => return (.lit 12 false, j)
  | 'a' => return (.lit 7 false, j)
  | 'x' | 'u' | 'U' => parseHex r i c
  | 'd' | 'D' => return (perl .digit f.unicode (c == 'D'), j)
  | 'w' | 'W' => return (perl .word f.unicode (c == 'W'), j)
  | 's' | 'S' => return (perl .space f.unicode (c == 'S'), j)
  | 'A' => return (.guard .startText, j)
  | 'z' => return (.guard .endText, j)
  | 'b' =>
    if ch r j == '{' && (ch r (j+1)).isAlpha then
      let t := takeWhile r (fun v => v.isAlpha || v == '-') (j+1)
      if ch r t == '}' then
        if let some k := specialBoundary (slice r (j+1) t) then return (.guard (.word k f.unicode), t+1)
        return ← errAt (j+1) "unrecognized special word boundary assertion" (t-j-1)
    return (.guard (.word .boundary f.unicode), j)
  | 'B' => return (.guard (.word .nonBoundary f.unicode), j)
  | '<' => return (.guard (.word .startWord f.unicode), j)
  | '>' => return (.guard (.word .endWord f.unicode), j)
  | 'p' | 'P' =>
    let braced := ch r j == '{'
    let a := if braced then j+1 else j
    let e := if braced then takeWhile r (· != '}') a else a+1
    if a ≥ r.size || (braced && e == r.size) then
      return ← errAt i "incomplete escape sequence, reached end of pattern prematurely" (r.size-i)
    let next := if braced then e+1 else e
    if !f.unicode then return ← errAt i "Unicode not allowed here" (next-i)
    let name := slice r a e
    let key := name.replace "!=" "="
    let some set := uniProp key | do
      let prop := ((key.replace ":" "=").splitOn "=").head!
      let norm := ((prop.toLower.replace "_" "").replace " " "").replace "-" ""
      let known := ["gc","generalcategory","script","sc","scx","scriptextensions",
                    "blk","block","age","graphemeclusterbreak","gcb","wb","wordbreak",
                    "sb","sentencebreak"].contains norm || (Hck.Unicode.lookup norm).isSome
      let msg := if prop != key && known then "Unicode property value not found" else "Unicode property not found"
      return ← errAt i msg (next-i)
    return (.chars (if c == 'P' then .neg set else set), next)
  | _ =>
    if asciiDigit c.toNat then return ← errAt i "backreferences are not supported" 2
    if (c.toNat < 128 && !asciiLetter c.toNat && (c.toNat ≥ 32 || white c.toNat)) then
      return (.lit c.toNat false, j)
    return ← errAt i "unrecognized escape sequence" 2

def posixClass (r : Input) (i : Nat) : Option (Chars × Nat) := do
  if ch r (i+1) != ':' then none else
    let inv := ch r (i+2) == '^'
    let a := if inv then i+3 else i+2
    let e := takeWhile r (·.isAlpha) a
    if ch r e != ':' || ch r (e+1) != ']' then none else
      let p ← posixProp (slice r a e)
      let c := Chars.prop p false
      return (if inv then .neg c else c, e+2)

structure CItem where
  set : Chars
  literal : Option Nat

def classItem (r : Input) (f : Flags) (nested : Nat → Except Err (Chars × Nat)) (i : Nat) : Except Err (CItem × Nat) := do
  match ch r i with
  | '[' =>
    let (v,j) ← match posixClass r i with
      | some x => pure x
      | none => nested i
    return (⟨v,none⟩,j)
  | '\\' =>
    let (v,j) ← escape r f i
    match v with
    | .guard _ => errAt i "invalid escape sequence found in character class" (j-i)
    | .chars c => return (⟨c,none⟩,j)
    | .lit n raw =>
      if !f.unicode && n ≥ 128 && !raw then return ← errAt i "Unicode not allowed here" (j-i)
      return (⟨.range n n,some n⟩,j)
  | c =>
    if !f.unicode && c.toNat ≥ 128 then return ← errAt i "Unicode not allowed here"
    return (⟨.range c.toNat c.toNat,some c.toNat⟩,i+1)

def classOp (hold : Option (Chars × Char)) (rhs : Chars) :=
  match hold with
  | none => rhs
  | some (lhs,'&') => Chars.inter lhs rhs
  | some (lhs,'-') => .diff lhs rhs
  | some (lhs,_) => .xorSet lhs rhs

def classLoop (r : Input) (f : Flags) (start : Nat) (token : Nat → Except Err (CItem × Nat)) :
    Nat → Nat → Bool → Option Chars → Option (Chars × Char) → Except Err (Chars × Nat)
  | 0, _, _, _, _ => errAt start "unclosed character class"
  | k+1, pos, first, part, hold => do
    let i := skip r f pos
    if i ≥ r.size then return ← errAt start "unclosed character class" (let a := if ch r (start+1) == '^' then 2 else 1; if ch r (start+a) == ']' then a+1 else a)
    let c := ch r i
    if c == ']' && !first then return (classOp hold (part.getD .empty),i+1)
    if !first && (c == '&' || c == '-' || c == '~') && ch r (i+1) == c then
      return ← classLoop r f start token k (i+2) false none (some (classOp hold (part.getD .empty), c))
    let (a, j) ← token i
    let p := skip r f j
    let b := skip r f (p+1)
    let (unit, stop) ←
      if ch r p == '-' && ch r (p+1) != '-' && b < r.size && ch r b != ']' then do
        let (rhs,e) ← token b
        let some lo := a.literal | errAt i "invalid range boundary, must be a literal" (j-i)
        let some hi := rhs.literal | errAt b "invalid range boundary, must be a literal" (e-b)
        if hi < lo then errAt i "invalid character class range, the start must be <= the end" (e-i)
        else pure (Chars.range lo hi,e)
      else pure (a.set,j)
    let joined := match part with | none => unit | some prev => Chars.union prev unit
    classLoop r f start token k stop false (some joined) hold

def classDepth (r : Input) (f : Flags) : Nat → Nat → Except Err (Chars × Nat)
  | 0, i => errAt i "exceed the maximum number of nested parentheses/brackets (250)"
  | k+1, i => do
    let a := skip r f (i+1)
    let inv := ch r a == '^'
    let j := if inv then a+1 else a
    let (set,e) ← classLoop r f i (classItem r f (classDepth r f k)) (r.size-j+1) j true none none
    return (if inv then .neg set else set,e)

def readClass (r : Input) (f : Flags) (i : Nat) := classDepth r f (min (r.size-i) 251) i

end Hck.RegexReader
