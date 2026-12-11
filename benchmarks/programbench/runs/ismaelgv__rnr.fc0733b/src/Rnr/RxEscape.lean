import Rnr.RxBase
import Rnr.RxResolve
import Rnr.RxUnicode
namespace Rnr.RxEscape

open Rnr.RxBase Rnr.RxUnicode

inductive Item where
  | literal (c : Char)
  | chars (test : Pred) (cost : Nat := 4)
  | assertion (k : Look)
  deriving Inhabited

def Item.expr (it : Item) (f : Flags) : Expr :=
  match it with
  | .literal c => lit f c
  | .chars p w => .atom p w
  | .assertion k => .look k f

def incomplete := "incomplete escape sequence, reached end of pattern prematurely"
def invalidUtf := "pattern can match invalid UTF-8"
def noUnicode := "Unicode not allowed here"

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-48)
  else if inRange 'a' 'f' c.toLower then some (c.toLower.toNat-87)
  else none

def hexEscape (f : Flags) (s : Input) (i : Nat) (kind : Char) (inClass : Bool) : Parse (Item × Nat) := do
  let k := skip f.verbose s (i+2)
  let braced := atChar s k == '{'
  let digits := if kind == 'x' then 2 else if kind == 'u' then 4 else 8
  let mut j := if braced then skip f.verbose s (k+1) else k
  let first := j
  let mut finish := j
  let mut n := 0
  let mut got := 0
  for _ in [:if braced then s.size - j + 1 else digits] do
    if j ≥ s.size then return ← bad (if braced then k else j) j incomplete
    let c := atChar s j
    if braced && c == '}' then break
    let some d := hexVal c | return ← bad j (j+1) "invalid hexadecimal digit"
    got := got + 1
    n := min 0x110000 (n*16+d)
    finish := j+1
    j := skip f.verbose s finish
  if got == 0 then return ← bad k (j+1) "hexadecimal literal empty"
  if (n ≥ 0xD800 && n ≤ 0xDFFF) || n ≥ 0x110000 then
    return ← bad first finish "hexadecimal literal is not a Unicode scalar value"
  let e := if braced then j+1 else finish
  if f.validate && !f.unicode && n ≥ 128 then
    if kind == 'x' && !braced then return ← bad i e invalidUtf
    if inClass then return ← bad i e noUnicode
  return (.literal (Char.ofNat n), e)

def propEscape (f : Flags) (s : Input) (i : Nat) (neg : Bool) : Parse (Item × Nat) := do
  let j := skip f.verbose s (i+2)
  if j ≥ s.size then return ← bad j j incomplete
  let (name, e) ← if atChar s j == '{' then do
    let mut n := j+1
    let mut cs := #[]
    for _ in [:s.size - j + 1] do
      n := skip f.verbose s n
      if n ≥ s.size then return ← bad n n incomplete
      if atChar s n == '}' then break
      cs := cs.push (atChar s n)
      n := n+1
    pure (String.ofList cs.toList, n+1)
  else if atChar s j == '\\' then bad j (j+1) "invalid Unicode character class"
  else pure (String.singleton (atChar s j), j+1)
  if f.validate && !f.unicode then return ← bad i e noUnicode
  match Rnr.RxResolve.property name with
  | .error msg => if f.validate then bad i e msg else pure (.chars (fun _ => false),e)
  | .ok (rs, _) =>
    let p := foldPred f (member rs)
    return (.chars (if neg then fun c => !(p c) else p) (max 4 (7 * rs.size)), e)

def boundaryEscape (s : Input) (i : Nat) : Parse (Item × Nat) := do
  let b := i+2
  if atChar s b != '{' then return (.assertion .boundary, b)
  let j := b+1
  if j ≥ s.size then
    return ← bad i j "found either the beginning of a special word boundary or a bounded repetition on a \\b with an opening brace, but no closing brace"
  let e := adv s j (fun c => c.isAlpha || c == '-')
  if e == j then return (.assertion .boundary, b)
  if atChar s e != '}' then
    return ← bad b e "special word boundary assertion is either unclosed or contains an invalid character"
  let k ← match part s j e with
    | "start" => pure Look.wordStart
    | "end" => pure Look.wordEnd
    | "start-half" => pure Look.startHalf
    | "end-half" => pure Look.endHalf
    | _ => bad j e "unrecognized special word boundary assertion, valid choices are: start, end, start-half or end-half"
  return (.assertion k, e+1)

def escaped (f : Flags) (s : Input) (i : Nat) (inClass : Bool) : Parse (Item × Nat) := do
  if i+1 ≥ s.size then return ← bad i (i+1) incomplete
  let k := atChar s (i+1)
  let next := i+2
  let pair ← match k with
    | 'x' | 'u' | 'U' => hexEscape f s i k inClass
    | 'p' | 'P' => propEscape f s i (k == 'P')
    | 'd' | 's' | 'w' | 'D' | 'S' | 'W' =>
      if f.validate && !f.unicode && k.isUpper then bad i next invalidUtf else
      let cost := if !f.unicode then (if k == 'd' then 9 else 12) else
        match k with
        | 'w' => 6260
        | 'W' => 5812
        | 'd' => 640
        | 'D' => 1594
        | 's' => 85
        | _ => 241
      pure (.chars (perlClass f k) cost, next)
    | 'A' => pure (.assertion .start, next)
    | 'z' => pure (.assertion .stop, next)
    | 'b' => boundaryEscape s i
    | 'B' => pure (.assertion .nonboundary, next)
    | '<' => pure (.assertion .wordStart, next)
    | '>' => pure (.assertion .wordEnd, next)
    | 'a' => pure (.literal '\x07', next)
    | 'f' => pure (.literal '\x0c', next)
    | 't' => pure (.literal '\t', next)
    | 'n' => pure (.literal '\n', next)
    | 'r' => pure (.literal '\r', next)
    | 'v' => pure (.literal '\x0b', next)
    | c =>
      if c.isDigit then bad i next "backreferences are not supported"
      else if c.toNat < 128 && !c.isAlpha then pure (.literal c, next)
      else bad i next "unrecognized escape sequence"
  if inClass then
    if let .assertion _ := pair.1 then return ← bad i pair.2 "invalid escape sequence found in character class"
  return pair

end Rnr.RxEscape
