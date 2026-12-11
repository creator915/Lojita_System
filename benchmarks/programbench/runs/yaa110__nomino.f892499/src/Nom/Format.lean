import Nom.Types
namespace Nom.Format

open Nom.Types (Groups)

/-- A slot contains its resolved group key; only a requested width reformats its value. -/
inductive Piece where
  | literal (text : String)
  | slot (key : String) (width : Option Nat)
  deriving Inhabited, Repr, DecidableEq

abbrev Fmt := List Piece

private def errorMsg (s : String) : String := "[output-format] " ++ s

-- Parse a machine-sized unsigned decimal field (group index or width).
private def unsignedField? (cs : List Char) : Option Nat :=
  let digits := match cs with
    | '+' :: ds => ds
    | ds => ds
  if digits.isEmpty then none else go 0 digits
where
  go (acc : Nat) : List Char → Option Nat
    | [] => some acc
    | c :: rest =>
      if !c.isDigit then none else
        let n := 10 * acc + (c.toNat - '0'.toNat)
        if n > 18446744073709551615 then none else go n rest

private def parseSlot (body : List Char) (next : Nat) : Except String (Piece × Nat) := do
  let name := body.takeWhile (· != ':')
  -- Skip just the first colon. A second colon belongs to the width text.
  let pad := body.drop (name.length + 1)
  let width ←
    if pad.isEmpty then pure none
    else match unsignedField? pad with
      | some w => pure (some w)
      | none => throw (errorMsg ("unable to parse padding of '" ++ String.ofList pad ++ "'"))
  if name.isEmpty then
    return (.slot (toString next) width, next + 1)
  let key := match unsignedField? name with
    | some i => toString i
    | none => String.ofList name
  return (.slot key width, next)

private def flush (buf : List Char) (pieces : Fmt) : Fmt :=
  if buf.isEmpty then pieces else .literal (String.ofList buf.reverse) :: pieces

private def scan (pos next : Nat) (inside : Bool) (buf : List Char) (pieces : Fmt) :
    List Char → Except String Fmt
  | [] | ['\\'] =>
    if inside then .error (errorMsg "all opened placeholders must be closed by '}'")
    else .ok (flush buf pieces).reverse
  | '\\' :: c :: cs =>
    if c == '{' || c == '}' || c == '\\' then
      scan (pos + 2) next inside (c :: buf) pieces cs
    else
      .error (errorMsg ("invalid escape character of '" ++ String.singleton c ++ "' at '" ++
        toString (pos + 1) ++ "'"))
  | '{' :: cs =>
    if inside then scan (pos + 1) next true ('{' :: buf) pieces cs
    else scan (pos + 1) next true [] (flush buf pieces) cs
  | '}' :: cs =>
    if !inside then .error (errorMsg "an unopened placeholder could not be closed by '}'")
    else do
      let (p, next') ← parseSlot buf.reverse next
      scan (pos + 1) next' false [] (p :: pieces) cs
  | c :: cs => scan (pos + 1) next inside (c :: buf) pieces cs

def compile (s : String) : Except String Fmt :=
  scan 0 1 false [] [] s.toList

private def lookup (key : String) : Groups → String
  | [] => ""
  | (k, v) :: rest => if key == k then v else lookup key rest

private def padded (s : String) (w : Nat) : String :=
  match unsignedField? s.toList with
  | none => s
  | some n =>
    let digits := toString n
    String.ofList (List.replicate (w - digits.length) '0') ++ digits

def render (f : Fmt) (g : Groups) : String :=
  f.foldl (fun out p => out ++ (match p with
    | .literal s => s
    | .slot k none => lookup k g
    | .slot k (some w) => padded (lookup k g) w)) ""

-- Whitespace separates digit runs but does not participate in the primary comparison.
private def sortSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 ||
    n == 0x202F || n == 0x205F || n == 0x3000

-- Non-zero-leading runs compare by magnitude (length, then digits). For a
-- leading zero, align the runs on the left: e.g. "0002" < "02" < "2".
private def digitCmp (a : Char) (as' : List Char) (b : Char) (bs : List Char) : Ordering :=
  let sizeCmp := if a == '0' || b == '0' then Ordering.eq else compare as'.length bs.length
  match sizeCmp with
  | .eq => compare (a :: as') (b :: bs)
  | o => o

private def naturalCmp : (xs ys : List Char) → Ordering
  | [], ys => if ys.all sortSpace then .eq else .lt
  | x :: xs, ys =>
    if sortSpace x then naturalCmp xs ys else
      match ys.dropWhile sortSpace with
      | [] => .gt
      | y :: tailY =>
        if x.isDigit && y.isDigit then
          let dx := xs.takeWhile Char.isDigit
          let dy := tailY.takeWhile Char.isDigit
          match digitCmp x dx y dy with
          | .eq => naturalCmp (xs.drop dx.length) (tailY.drop dy.length)
          | o => o
        else
          match compare x y with
          | .eq => naturalCmp xs tailY
          | o => o
termination_by xs _ => xs.length
decreasing_by all_goals simp <;> omega

/-- Ascending natural comparison. A stable sort keeps directory iteration order
    when the primary keys (such as names differing only in spacing) compare equal. -/
def natLE (a b : String) : Bool :=
  match naturalCmp a.toList b.toList with
  | .lt => true
  | .eq => true
  | .gt => false

end Nom.Format
