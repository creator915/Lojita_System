import Sd.Types
namespace Sd.Subst

open Sd.Types

inductive Piece where
  | literal (bytes : ByteArray)
  | capture (index : Nat)
  deriving Inhabited

structure Template where
  pieces : Array Piece
  deriving Inhabited

private def literalTemplate (bytes : ByteArray) : Template :=
  ⟨if bytes.size == 0 then #[] else #[.literal bytes]⟩

private def shortEscape : Char → Option Char
  | 'n'  => some '\n'
  | 'r'  => some '\r'
  | 't'  => some '\t'
  | '\\' => some '\\'
  | '"'  => some '"'
  | '\'' => some '\''
  | _    => none

private def hex? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else none

private def twoHex? (a b : Char) : Option Nat := do
  let x ← hex? a
  let y ← hex? b
  return 16*x + y

private def bmpHex? (a b c d : Char) : Option Nat := do
  let high ← twoHex? a b
  let low ← twoHex? c d
  let n := high*256 + low
  if 0xd800 ≤ n && n ≤ 0xdfff then none else some n

-- A successful fixed-width hex escape also consumes the next character if
-- present. On failure, retain the introducer and resume at the would-be digits.
private def unescapeChars : List Char → List Char → String
  | [], rev => String.ofList rev.reverse
  | '\\' :: 'x' :: a :: b :: tail, rev =>
    match twoHex? a b with
    | none => unescapeChars (a :: b :: tail) ('x' :: '\\' :: rev)
    | some n =>
      match tail with
      | [] => String.ofList (Char.ofNat n :: rev).reverse
      | _ :: cs => unescapeChars cs (Char.ofNat n :: rev)
  | '\\' :: 'u' :: a :: b :: c :: d :: tail, rev =>
    match bmpHex? a b c d with
    | none => unescapeChars (a :: b :: c :: d :: tail) ('u' :: '\\' :: rev)
    | some n =>
      match tail with
      | [] => String.ofList (Char.ofNat n :: rev).reverse
      | _ :: cs => unescapeChars cs (Char.ofNat n :: rev)
  | '\\' :: c :: cs, rev =>
    match shortEscape c with
    | some v => unescapeChars cs (v :: rev)
    | none => unescapeChars cs (c :: '\\' :: rev)
  | c :: cs, rev => unescapeChars cs (c :: rev)

private def unescape (s : String) : String :=
  if s.contains '\\' then unescapeChars s.toList [] else s

-- Append [lo,hi) directly to the growing buffer. Inexact allocation permits
-- spare capacity; there is no intermediate byte array for a capture or gap.
private def appendRange (out src : ByteArray) (lo hi : Nat) : ByteArray :=
  let stop := min hi src.size
  if lo < stop then src.copySlice lo out out.size (stop - lo) false else out

private def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def nameByte (b : UInt8) : Bool :=
  digit b || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

private def scanWhile (p : UInt8 → Bool) (s : ByteArray) (lo hi : Nat) : Nat := Id.run do
  for i in [lo:hi] do
    if !p (s[i]?.getD 0) then return i
  return hi

private def sliceString (s : ByteArray) (lo hi : Nat) : String :=
  (String.fromUTF8? (s.extract lo hi)).getD ""

-- Saturating at bound+1 lets even very long out-of-range indices compile
-- to a missing capture, without constructing arbitrarily large integers.
private def numeric? (s : ByteArray) (lo hi bound : Nat) : Option Nat := Id.run do
  if hi ≤ lo then return none
  let mut n := 0
  for i in [lo:hi] do
    let b := s[i]?.getD 0
    if !digit b then return none
    n := min (bound+1) (n*10 + (b.toNat-48))
  return some n

private def resolve (pat : Pat) (s : ByteArray) (lo hi : Nat) : Option Nat :=
  let firstDigit := if s[lo]? == some 43 then lo+1 else lo
  match numeric? s firstDigit hi pat.groups with
  | some n => if n ≤ pat.groups then some n else none
  | none =>
    if lo == hi || pat.names.isEmpty then none
    else
      let name := sliceString s lo hi
      (pat.names.find? (fun e => e.1 == name)).map Prod.snd

private def ambiguity (s : String) (bs : ByteArray) (lo splitAt hi : Nat) : String :=
  let number := sliceString bs lo splitAt
  let following := sliceString bs splitAt hi
  let spaces := String.ofList (List.replicate (sliceString bs 0 lo).length ' ')
  let marks := String.ofList (List.replicate (hi-lo) '^')
  "error: The numbered capture group `$" ++ number ++
    "` in the replacement text is ambiguous.\nhint: Use curly braces to disambiguate it `${" ++
    number ++ "}" ++ following ++ "`.\n" ++ (((s.replace "\n" "␊").replace "\r" "␍").replace "\t" "␉") ++ "\n" ++ spaces ++ marks ++ "\n"

private def flush (pieces : Array Piece) (pending : ByteArray) : Array Piece :=
  if pending.size == 0 then pieces else pieces.push (.literal pending)

private def interpolate (s : String) (pat : Pat) (validate : Bool) : Except String Template := do
  let bs := s.toUTF8
  if !s.contains '$' then return literalTemplate bs
  let mut pieces : Array Piece := #[]
  let mut pending := ByteArray.empty
  let mut literalStart := 0
  let mut noMoreClose := false
  for i in [:bs.size] do
    if i < literalStart || bs[i]? != some 36 then continue
    if bs[i+1]? == some 36 then
      pending := appendRange pending bs literalStart (i+1)
      literalStart := i+2
      continue
    let braced := bs[i+1]? == some 123
    if braced && noMoreClose then continue
    let lo := if braced then i+2 else i+1
    let hi := if braced then scanWhile (· != 125) bs lo bs.size
              else scanWhile nameByte bs lo bs.size
    if braced && hi == bs.size then
      noMoreClose := true
      continue
    if !braced && lo == hi then continue
    if !braced && validate then
      let d := scanWhile digit bs lo hi
      if lo < d && d < hi then
        throw (ambiguity s bs lo d hi)
    pending := appendRange pending bs literalStart i
    if let some n := resolve pat bs lo hi then
      pieces := (flush pieces pending).push (.capture n)
      pending := ByteArray.empty
    literalStart := if braced then hi+1 else hi
  pending := appendRange pending bs literalStart bs.size
  return ⟨flush pieces pending⟩

def compile (opts : Options) (pat : Pat) : Except String Template :=
  if opts.fixed then .ok (literalTemplate opts.replacement.toUTF8)
  else if opts.replacement.contains '\\' then do
    let _ ← interpolate opts.replacement pat true
    interpolate (unescape opts.replacement) pat false
  else interpolate opts.replacement pat true

private def emit (tmpl : Template) (src : ByteArray) (h : Hit) (dst : ByteArray) :
    ByteArray := Id.run do
  let mut out := dst
  for piece in tmpl.pieces do
    match piece with
    | .literal bytes => out := appendRange out bytes 0 bytes.size
    | .capture 0 => out := appendRange out src h.lo h.hi
    | .capture n =>
      if let some (some (lo, hi)) := h.caps[n]? then
        out := appendRange out src lo hi
  return out

-- The matcher supplies the selected, ordered, nonoverlapping hits. In
-- particular the untouched suffix is appended even if matching stopped early.
def render (tmpl : Template) (input : ByteArray) (hits : List Hit) : ByteArray :=
  match hits with
  | [] => input
  | _ :: _ => Id.run do
    let mut out := ByteArray.emptyWithCapacity input.size
    let mut cursor := 0
    for hit in hits do
      out := appendRange out input cursor hit.lo
      out := emit tmpl input hit out
      cursor := hit.hi
    return appendRange out input cursor input.size

@[simp] theorem render_no_hits (tmpl : Template) (input : ByteArray) :
    render tmpl input [] = input := rfl

structure Cursor where
  fromPos : Nat := 0
  bytes : ByteArray := ByteArray.empty

def pushHit (tmpl : Template) (input : ByteArray) (st : Cursor) (hit : Hit) : Cursor :=
  ⟨hit.hi, emit tmpl input hit (appendRange st.bytes input st.fromPos hit.lo)⟩

def finish (input : ByteArray) (st : Cursor) : ByteArray :=
  if st.fromPos == 0 && st.bytes.isEmpty then input
  else appendRange st.bytes input st.fromPos input.size

end Sd.Subst
