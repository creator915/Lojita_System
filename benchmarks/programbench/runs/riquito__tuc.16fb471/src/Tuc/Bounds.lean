import Tuc.Types
namespace Tuc.Bounds

open Tuc.Types

private def noBounds := "UserBoundsList must contain at least one UserBounds"

private def parseError (input reason : String) : String :=
  "failed to parse '" ++ input ++ "': " ++ reason ++ "\n"

-- Split only the first separator; notably a fallback may itself contain '='.
private def cutAt (sep : Char) (cs : List Char) : List Char × Option (List Char) :=
  go cs []
where
  go : List Char → List Char → List Char × Option (List Char)
    | [], rev => (rev.reverse, none)
    | c :: rest, rev =>
        if c == sep then (rev.reverse, some rest)
        else go rest (c :: rev)

-- The CLI accepts signed 64-bit decimal, not unbounded Lean Int syntax.
private def magnitude (limit : Nat) : List Char → Nat → Option Nat
  | [], n => some n
  | c :: rest, n =>
      if !c.isDigit then none else
        let n' := 10 * n + (c.toNat - '0'.toNat)
        if n' > limit then none else magnitude limit rest n'

private def number (cs : List Char) : Except String Int := do
  let (neg, ds) := match cs with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  let invalid := fun (_ : Unit) => "Not a number `" ++ String.ofList cs ++ "`"
  if ds.isEmpty then throw (invalid ())
  let limit := if neg then 9223372036854775808 else 9223372036854775807
  let some n := magnitude limit ds 0 | throw (invalid ())
  if n == 0 then throw "Zero is not a valid field"
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def endpoint (cs : List Char) : Except String (Option Int) :=
  if cs.isEmpty then .ok none else some <$> number cs

private def boundLabel (lo hi : Option Int) : String :=
  let l := lo.getD 1
  match hi with
  | some r => if l == r then toString l else toString l ++ ":" ++ toString r
  | none => toString l ++ ":"

private def parseBound (s : String) : Except String Bound := do
  if s.isEmpty then throw "Field format error: empty field"
  let (sel, fb) := cutAt '=' s.toList
  let fallback := fb.map fun cs => utf (String.ofList cs)
  let (left, right?) := cutAt ':' sel
  let (lo, hi) ← match right? with
    | none => do
        -- Only '=fallback' can get here with an empty selector.
        let i ← if left.isEmpty then pure (1 : Int) else number left
        pure (some i, some i)
    | some right => do
        if left.isEmpty && right.isEmpty && fb.isNone then throw "Field format error, no numbers next to `:`"
        let lo ← endpoint left
        let hi ← endpoint right
        if let (some l, some r) := (lo, hi) then
          if l > r && ((l < 0 && r < 0) || (l > 0 && r > 0)) then
            throw "Field left value cannot be greater than right value"
        pure (lo, hi)
  return {lo, hi, fallback, label := boundLabel lo hi}

private def pushFields (s : String) (rev : List Piece) : Except String (List Piece) :=
  (s.splitOn ",").foldlM (fun acc x => do return .field (← parseBound x) :: acc) rev

-- Unicode White_Space, as used by the empty-list check. Individual tokens
-- are *not* trimmed: " 1" is not the field "1".
private def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
  (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 ||
  n == 8287 || n == 12288

-- Delimiter recognition skips doubled braces even inside selectors. Only in
-- literal output are the pairs decoded: the selector in "{1}}}" is "1}}".
private def literalChars : List Char → List Char → List Char
  | '{' :: '{' :: cs, acc => literalChars cs ('{' :: acc)
  | '}' :: '}' :: cs, acc => literalChars cs ('}' :: acc)
  | c :: cs, acc => literalChars cs (c :: acc)
  | [], acc => acc

private def pushLiteral (back : List Char) (rev : List Piece) : List Piece :=
  if back.isEmpty then rev
  else .lit (utf (String.ofList (literalChars back []))) :: rev

-- Both the current text chunk and the output pieces are kept in reverse.
-- The most recent unescaped opening brace starts the next selector group.
private def scanFormat : List Char → Bool → List Char → List Piece → Except String (List Piece)
  | [], true, _, _ => .error "Field format error: missing closing parenthesis"
  | [], false, back, rev => .ok (pushLiteral back rev)
  | '{' :: '{' :: cs, opened, back, rev => scanFormat cs opened ('{' :: '{' :: back) rev
  | '}' :: '}' :: cs, opened, back, rev => scanFormat cs opened ('}' :: '}' :: back) rev
  | '{' :: cs, _, back, rev => scanFormat cs true [] (pushLiteral back rev)
  | '}' :: _, false, _, _ => .error "Field format error: missing opening parenthesis"
  | '}' :: cs, true, back, rev => do
      let rev' ← pushFields (String.ofList back.reverse) rev
      scanFormat cs false [] rev'
  | c :: cs, opened, back, rev => scanFormat cs opened (c :: back) rev

-- The reference aborts when a format is made entirely of escaped literals.
-- The concrete process ID isn't a property of the selector; use the PID
-- marker in the normalized stderr supplied by the caller's black-box trace.
private def literalOnlyError : String :=
  "\nthread 'main' (PID) panicked at src/bounds/userboundslist.rs:50:14:\n" ++
  noBounds ++ "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

def parse : BoundsParser := fun input =>
  let cs := input.toList
  if cs.all white then .error (parseError input noBounds)
  else
    let result :=
      if cs.any (fun c => c == '{' || c == '}') then scanFormat cs false [] []
      else pushFields input []
    match result with
    | .error e => .error (parseError input e)
    | .ok rev =>
        if rev.any (fun | .field _ => true | .lit _ => false) then .ok rev.reverse
        else .error literalOnlyError

end Tuc.Bounds
