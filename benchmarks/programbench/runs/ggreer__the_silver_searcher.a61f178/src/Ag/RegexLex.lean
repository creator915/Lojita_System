import Ag.RegexBase
namespace Ag.RegexLex
open Ag.RegexBase

abbrev Lex (α : Type) := Except Fault α

def ch (q : ByteArray) (i : Nat) : Char := Char.ofNat (byteAt q i)

def scan (q : ByteArray) (i : Nat) (keep : Nat → Bool) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | k+1, j => if keep (byteAt q j) then go k (j+1) else j
  go (q.size - i) i

def slice (q : ByteArray) (i j : Nat) : String :=
  (String.fromUTF8? (q.extract i j)).getD ""

def number (q : ByteArray) (i j radix : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, v => v
    | n+1, atPos, v => go n (atPos+1) (min 16777216 (v * radix + hexValue (byteAt q atPos)))
  go (j-i) i 0

def ignored (q : ByteArray) (ext : Bool) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | n+1, j =>
      let k := scan q j space
      if ch q k == '#' then go n (min q.size (scan q (k+1) (· != 10) + 1)) else k
  if ext then go (q.size - i + 1) i else i

structure Bounds where
  lo : Nat
  hi : Option Nat

def quant (q : ByteArray) (i : Nat) : Lex (Option (Bounds × Nat)) := do
  match ch q i with
  | '*' => return some (⟨0, none⟩, i+1)
  | '+' => return some (⟨1, none⟩, i+1)
  | '?' => return some (⟨0, some 1⟩, i+1)
  | '{' =>
    let a := scan q (i+1) digit
    if a == i+1 then return none
    let comma := ch q a == ','
    let j := if comma then scan q (a+1) digit else a
    if ch q j != '}' then return none
    let lo := number q (i+1) a 10
    let hi := if comma then
        (if j == a+1 then none else some (number q (a+1) j 10))
      else some lo
    if lo > 65535 || hi.any (· > 65535) then return ← bad j "number too big in {} quantifier"
    if hi.any (· < lo) then return ← bad j "numbers out of order in {} quantifier"
    return some (⟨lo, hi⟩, j+1)
  | _ => return none

def swapCase (n : Nat) : Nat :=
  if 97 ≤ n && n ≤ 122 then n - 32 else lower n

def cased (ci : Bool) (p : Nat → Bool) (n : Nat) : Bool :=
  p n || (ci && p (swapCase n))

def posixPred : String → Option (Nat → Bool)
  | "alnum" => some fun n => alpha n || digit n
  | "alpha" => some alpha
  | "ascii" => some (· < 128)
  | "blank" => some fun n => n == 9 || n == 32
  | "cntrl" => some fun n => n < 32 || n == 127
  | "digit" => some digit
  | "graph" => some fun n => 33 ≤ n && n ≤ 126
  | "lower" => some fun n => 97 ≤ n && n ≤ 122
  | "print" => some fun n => 32 ≤ n && n ≤ 126
  | "punct" => some fun n => 33 ≤ n && n ≤ 126 && !(alpha n || digit n)
  | "space" => some space
  | "upper" => some fun n => 65 ≤ n && n ≤ 90
  | "word" => some wordByte
  | "xdigit" => some hexDigit
  | _ => none

def escPred (c : Char) : Option (Nat → Bool) :=
  let p : Option (Nat → Bool) := match c.toLower with
    | 'd' => some digit
    | 's' => some space
    | 'w' => some wordByte
    | 'h' => some fun n => n == 32 || n == 9 || n == 160
    | 'v' => some fun n => (10 ≤ n && n ≤ 13) || n == 133
    | _ => none
  p.map fun f n => f n != c.isUpper

/-- Common property tests restricted to the byte character domain. -/
def property (s : String) : Option (Nat → Bool) := Id.run do
  let lu := fun n => (65 ≤ n && n ≤ 90) || (192 ≤ n && n ≤ 214) || (216 ≤ n && n ≤ 222)
  let ll := fun n => (97 ≤ n && n ≤ 122) || n == 181 || (223 ≤ n && n ≤ 246) || (248 ≤ n && n ≤ 255)
  let l := fun n => lu n || ll n || n == 170 || n == 186
  let num := fun n => digit n || n == 178 || n == 179 || n == 185 || (188 ≤ n && n ≤ 190)
  match s with
  | "L" | "Letter" | "Latin" => return some l
  | "Lu" | "Uppercase_Letter" => return some lu
  | "Ll" | "Lowercase_Letter" => return some ll
  | "N" | "Number" => return some num
  | "Nd" | "Decimal_Number" => return some digit
  | "Xan" => return some fun n => l n || num n
  | "Xwd" => return some fun n => l n || num n || n == 95
  | "Z" | "Zs" => return some fun n => n == 32 || n == 160
  | "Xsp" | "Xps" => return some fun n => space n || n == 133 || n == 160
  | "ASCII" => return some (· < 128)
  | "Any" => return some fun _ => true
  | _ => return none

def propEscape (q : ByteArray) (i : Nat) : Lex ((Nat → Bool) × Nat) := do
  let braced := ch q (i+1) == '{'
  let neg := braced && ch q (i+2) == '^'
  let a := i + (if braced then (if neg then 3 else 2) else 1)
  let j := if braced then scan q a (· != 125) else min q.size (a+1)
  if a ≥ j || (braced && ch q j != '}') then
    return ← bad i "malformed \\P or \\p sequence"
  let some p := property (slice q a j) | return ← bad j "unknown property name after \\P or \\p"
  return ((fun n => p n != (neg != (ch q i == 'P'))), if braced then j+1 else j)

def escapedByte (q : ByteArray) (i : Nat) : Lex (Nat × Nat) := do
  if i ≥ q.size then return ← bad i "\\ at end of pattern"
  match ch q i with
  | 'a' => return (7,i+1)
  | 'b' => return (8,i+1)
  | 'e' => return (27,i+1)
  | 'f' => return (12,i+1)
  | 'n' => return (10,i+1)
  | 'r' => return (13,i+1)
  | 't' => return (9,i+1)
  | 'c' =>
    if i+1 ≥ q.size then return ← bad (i+1) "\\c at end of pattern"
    let n := byteAt q (i+1)
    let v := if 97 ≤ n && n ≤ 122 then n-32 else n
    return (v ^^^ 64, i+2)
  | 'x' =>
    if ch q (i+1) == '{' then
      let j := scan q (i+2) hexDigit
      if j > i+2 && ch q j == '}' then
        let n := number q (i+2) j 16
        if n > 255 then return ← bad j "character value in \\x{} or \\o{} is too large"
        return (n, j+1)
    let j := min (i+3) (scan q (i+1) hexDigit)
    return (number q (i+1) j 16, j)
  | 'o' =>
    let a := i+2
    let j := scan q a (fun n => 48 ≤ n && n ≤ 55)
    if ch q (i+1) != '{' || j == a || ch q j != '}' then
      return ← bad i "missing opening brace after \\o"
    let n := number q a j 8
    if n > 255 then return ← bad j "character value in \\x{} or \\o{} is too large"
    return (n,j+1)
  | 'L' | 'l' | 'U' | 'u' => return ← bad i "PCRE does not support \\L, \\l, \\N{name}, \\U, or \\u"
  | _ =>
    let n := byteAt q i
    if 48 ≤ n && n ≤ 55 then
      let j := min (i+3) (scan q i fun b => 48 ≤ b && b ≤ 55)
      return ((number q i j 8) % 256, j)
    return (n,i+1)

inductive Piece where
  | one (n : Nat)
  | dash
  | set (p : Nat → Bool)

structure Token where
  piece : Piece
  pos : Nat

def Piece.one? : Piece → Option Nat
  | .one v => some v
  | .dash => some 45
  | .set _ => none

def Piece.pred (ci : Bool) : Piece → Nat → Bool
  | .one v => cased ci (· == v)
  | .dash => (· == 45)
  | .set p => p

def classParts (ci : Bool) (ts : List Token) : Lex (List (Nat → Bool)) := do
  match ts with
  | a :: b :: c :: rest =>
    if let .dash := b.piece then
      if let some lo := a.piece.one? then
        if let some hi := c.piece.one? then
          if lo > hi then return ← bad c.pos "range out of order in character class"
          return (cased ci fun n => lo ≤ n && n ≤ hi) :: (← classParts ci rest)
    return a.piece.pred ci :: (← classParts ci (b :: c :: rest))
  | xs => return xs.map fun t => t.piece.pred ci
termination_by ts.length

def posixEnd (q : ByteArray) (a : Nat) (tag : Char) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | k+1, i => if ch q i == tag && ch q (i+1) == ']' then some i else go k (i+1)
  go (q.size - a) a

def classRead (q : ByteArray) (i : Nat) (f : Flags) : Lex (Rx × Nat) := do
  let neg := ch q (i+1) == '^'
  let a := if neg then i+2 else i+1
  let rec go (fuel j : Nat) (quoted : Bool) (acc : List Token) : Lex (Rx × Nat) := do
    match fuel with
    | 0 => return ← bad q.size "missing terminating ] for character class"
    | k+1 =>
      if j ≥ q.size then return ← bad q.size "missing terminating ] for character class"
      let c := ch q j
      if !quoted && c == ']' && !acc.isEmpty then
        let ps ← classParts f.ci acc.reverse
        return (.atom (.set (makeTable fun n => ps.any (fun p => p n) != neg)), j+1)
      if c == '\\' then
        let e := ch q (j+1)
        if quoted && e == 'E' then return ← go k (j+2) false acc
        if !quoted then
          if e == 'Q' then return ← go k (j+2) true acc
          if e == 'E' then return ← go k (j+2) false acc
          if let some p := escPred e then return ← go k (j+2) false (⟨.set p,j+1⟩ :: acc)
          if e == 'p' || e == 'P' then
            let (p,ePos) ← propEscape q (j+1)
            return ← go k ePos false (⟨.set p,j+1⟩ :: acc)
          let (n,ePos) ← escapedByte q (j+1)
          return ← go k ePos false (⟨.one n,ePos-1⟩ :: acc)
      if !quoted && c == '[' then
        let tag := ch q (j+1)
        if tag == ':' || tag == '.' || tag == '=' then
          if let some ePos := posixEnd q (j+2) tag then
            if tag != ':' then return ← bad j "POSIX collating elements are not supported"
            let inv := ch q (j+2) == '^'
            let s := slice q (if inv then j+3 else j+2) ePos
            let some p := posixPred s | return ← bad (j+2) "unknown POSIX class name"
            let t : Token := ⟨.set (fun n => cased f.ci p n != inv), ePos+1⟩
            return ← go k (ePos+2) false (t::acc)
      let piece := if c == '-' && !quoted then Piece.dash else .one (byteAt q j)
      return ← go k (j+1) quoted (⟨piece,j⟩::acc)
  go (q.size-a+1) a false []

def keyRead (q : ByteArray) (a j caps : Nat) : Lex Key := do
  if a == j then return ← bad j "subpattern name expected"
  let rel := ch q a == '-'
  let k := if rel then a+1 else a
  if k < j && scan q k digit == j then
    let n := number q k j 10
    return .num (if rel then caps+1-n else n)
  if scan q a wordByte != j || digit (byteAt q a) then
    return ← bad a "invalid subpattern name"
  return .name (slice q a j)

def escapedRef (q : ByteArray) (i caps : Nat) (f : Flags) : Lex (Rx × Nat) := do
  let c := ch q (i+1)
  let closer := match c with
    | '<' => some '>'
    | '{' => some '}'
    | '\'' => some '\''
    | _ => none
  if let some d := closer then
    let j := scan q (i+2) (· != d.toNat)
    if j ≥ q.size then return ← bad j "missing terminator in subpattern name"
    let key ← keyRead q (i+2) j caps
    return (.ref key f.ci, j+1)
  if ch q i == 'g' then
    let a := if c == '-' then i+2 else i+1
    let j := scan q a digit
    if j > a then return (.ref (← keyRead q (i+1) j caps) f.ci,j)
  if ch q i == 'k' then return ← bad i "\\k is not followed by a braced, angle-bracketed, or quoted name"
  return ← bad i "a numbered reference must not be zero"

def escape (q : ByteArray) (i caps : Nat) (f : Flags) : Lex (Rx × Nat) := do
  let c := ch q i
  if let some p := escPred c then return (.atom (.set (makeTable p)), i+1)
  match c with
  | 'b' => return (.mark (.boundary true),i+1)
  | 'B' => return (.mark (.boundary false),i+1)
  | 'A' => return (.mark .bos,i+1)
  | 'z' => return (.mark .eos,i+1)
  | 'Z' => return (.mark .beforeLastLF,i+1)
  | 'G' => return (.mark .origin,i+1)
  | 'K' => return (.resetStart,i+1)
  | 'C' => return (.atom (.dot true),i+1)
  | 'N' => return (.atom (.dot false),i+1)
  | 'R' =>
    let crlf := Rx.cat (litRx 13 f) (litRx 10 f)
    let other := Rx.atom (.set (makeTable fun n => (10 ≤ n && n ≤ 13) || n == 133))
    return (.atomic (.alt crlf other),i+1)
  | 'g' | 'k' => escapedRef q i caps f
  | 'p' | 'P' =>
    let (p,j) ← propEscape q i
    return (.atom (.set (makeTable p)),j)
  | _ =>
    if digit (byteAt q i) && c != '0' then
      let j := scan q i digit
      let n := number q i j 10
      if n < 10 || n ≤ caps then return (.ref (.num n) f.ci,j)
    let (n,j) ← escapedByte q i
    return (litRx n f,j)

end Ag.RegexLex

