import JsV.Types
import Std.Data.HashSet.Basic
namespace JsV.Scalar

open JsV.Types

/- A nonzero decimal is sign * coeff * 10^pow. Neither the first nor
   the last significant digit is zero. Zero has one representation. -/
private structure Decimal where
  neg : Bool
  coeff : Nat
  width : Nat
  pow : Int
  deriving Inhabited

private def exponent? : List Char → Option Int
  | '-' :: ds => (String.ofList ds).toNat?.map (fun n => -(Int.ofNat n))
  | '+' :: ds => (String.ofList ds).toNat?.map Int.ofNat
  | ds => (String.ofList ds).toNat?.map Int.ofNat

private def decimal? (s : String) : Option Decimal := do
  let (neg, body) := match s.toList with
    | '-' :: cs => (true, cs)
    | cs => (false, cs)
  let whole := body.takeWhile Char.isDigit
  guard (!whole.isEmpty && (whole == ['0'] || whole.head? != some '0'))
  let (frac, tail) ← match body.drop whole.length with
    | '.' :: cs =>
      let ds := cs.takeWhile Char.isDigit
      if ds.isEmpty then none else some (ds, cs.drop ds.length)
    | cs => some ([], cs)
  let e : Int ← match tail with
    | [] => some 0
    | 'e' :: ds | 'E' :: ds => exponent? ds
    | _ => none
  let allDigits := (whole ++ frac).dropWhile (· == '0')
  if allDigits.isEmpty then return ⟨false, 0, 1, 0⟩
  let digits := (allDigits.reverse.dropWhile (· == '0')).reverse
  let coeff := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
  return ⟨neg, coeff, digits.length,
    e - Int.ofNat frac.length + Int.ofNat (allDigits.length - digits.length)⟩

private def Decimal.magCmp (a b : Decimal) : Ordering :=
  if a.coeff == 0 || b.coeff == 0 then compare a.coeff b.coeff
  else match compare (a.pow + Int.ofNat a.width) (b.pow + Int.ofNat b.width) with
    | .eq =>
      -- The power used here is bounded by the size of the input mantissas.
      compare (a.coeff * 10 ^ (b.width - a.width)) (b.coeff * 10 ^ (a.width - b.width))
    | ord => ord

private def Decimal.cmp (a b : Decimal) : Ordering :=
  if a.neg != b.neg then (if a.neg then .lt else .gt)
  else if a.neg then b.magCmp a else a.magCmp b

/- Does d divide 10^k? Once d is one or coprime to ten, no more
   iterations are needed, even if k is a huge exponent. -/
private def dividesPowerOfTen (d : Nat) : Nat → Bool
  | 0 => d == 1
  | k+1 =>
    if d == 1 then true else
    let g := Nat.gcd d 10
    if g == 1 then false else dividesPowerOfTen (d / g) k

private def Decimal.multiple (a divisor : Decimal) : Bool :=
  if divisor.coeff == 0 then false
  else if a.coeff == 0 then true
  else if a.pow < divisor.pow then false
  else
    let d := divisor.coeff / Nat.gcd divisor.coeff a.coeff
    dividesPowerOfTen d (a.pow - divisor.pow).toNat

private def Decimal.key (d : Decimal) : String :=
  (if d.neg then "-" else "") ++ toString d.coeff ++ "e" ++ toString d.pow

/- Use an equality key separate from display: array order is significant,
   object member order is not, and JSON numbers are compared by value.
   The recursion follows the tree, with no rendering depth cutoff. -/
mutual
  private def valueKey : J → String
    | .nul => "null"
    | .bool b => if b then "true" else "false"
    | .num s => match decimal? s with
      | some d => d.key
      | none => "!" ++ quote s
    | .str s => quote s
    | .arr xs => "[" ++ String.intercalate "," (arrayKeys xs) ++ "]"
    | .obj fs =>
      let fields := (sortPairs (fieldKeys fs)).map fun (k, v) => quote k ++ ":" ++ v
      "{" ++ String.intercalate "," fields ++ "}"

  private def arrayKeys : List J → List String
    | [] => []
    | x :: xs => valueKey x :: arrayKeys xs

  private def fieldKeys : List (String × J) → List (String × String)
    | [] => []
    | (k, v) :: fs => (k, valueKey v) :: fieldKeys fs
end

def equal (a b : J) : Bool := valueKey a == valueKey b

private def hasDuplicate (seen : Std.HashSet String) : List J → Bool
  | [] => false
  | x :: xs =>
    let k := valueKey x
    if seen.contains k then true else hasDuplicate (seen.insert k) xs


private def number? : J → Option Decimal
  | .num s => decimal? s
  | _ => none

def integerValue (j : J) := (number? j).any (fun d => decide (d.pow ≥ 0))

private def hasType (cfg : Cfg) (i : J) (name : String) : Bool :=
  if name == "integer" then
    match i with
    | .num s =>
      (cfg.draft != 4 || !s.contains '.') && (decimal? s).any fun d => decide (d.pow ≥ 0)
    | _ => false
  else i.kind == name

private def string? : J → Option String
  | .str s => some s
  | _ => none

private def typeNode (cfg : Cfg) (i v : J) (l : Loc) : Option Node := do
  let names ← match v with
    | .str s => some [s]
    | .arr xs => xs.mapM string?
    | _ => none
  if names.any (hasType cfg i) then return leaf l "type"
  let names := names.eraseDups.mergeSort (· ≤ ·)
  match names with
  | [s] => return leaf l "type" [i.render ++ " is not of type " ++ quote s]
  | _ =>
    let start := i.render ++ " is not of types "
    let structured := start ++ "(" ++ String.intercalate ", " names ++ ")"
    let plain := start ++ String.intercalate ", " (names.map quote)
    return { (leaf l "type" [structured]) with msgs := [plain] }

private def enumDisplay : List J → String
  | [] => ""
  | [a] => a.render
  | [a,b] => a.render ++ " or " ++ b.render
  | [a,b,c] => a.render ++ ", " ++ b.render ++ " or " ++ c.render
  | a :: b :: c :: d :: rest =>
    a.render ++ ", " ++ b.render ++ " or " ++ toString (rest.length + 2) ++ " other candidates"

private def enumNode (i : J) (xs : List J) (l : Loc) : Node :=
  let needle := valueKey i
  if xs.any (fun x => valueKey x == needle) then leaf l "enum"
  else leaf l "enum" [i.render ++ " is not one of " ++ enumDisplay xs]

-- The integer fast path distinguishes serde's machine integers from
-- values read through the binary64 number accessor. Compute the latter's
-- nearest-even significand with integers, never via a decimal print/parse.
private def nativeInteger (s : String) : Bool :=
  s.length ≤ 20 && s.toInt?.any (fun n => -9223372036854775808 ≤ n && n ≤ 18446744073709551615)

private def roundedInteger? (n : Decimal) : Option Nat := Id.run do
  let order := n.pow + Int.ofNat n.width
  if n.coeff == 0 || order < -323 || (order == -323 && n.coeff * 2^1075 ≤ 10^n.pow.natAbs) then return some 0
  if order > 309 || order < 0 then return none
  let a := n.coeff * 10^n.pow.toNat
  let b := 10^(-n.pow).toNat
  if a * 2 < b then return none
  let e := a.log2 - b.log2
  let e := if a < b * 2^e then e-1 else e
  if e > 1023 then return none
  let num := a * 2^(52-e)
  let den := b * 2^(e-52)
  let q := num / den
  let r := (num % den) * 2
  let m := if r > den || (r == den && q%2 == 1) then q+1 else q
  if e == 1023 && m ≥ 2^53 || m % 2^(52-e) != 0 then return none
  return some (m * 2^(e-52) / 2^(52-e))

private def fastNumber (i v : J) (n limit : Decimal) (bound : Bool) : Decimal := Id.run do
  if limit.pow < 0 || nativeInteger i.render then return n
  let some m := roundedInteger? n | return n
  let fast := nativeInteger v.render && limit.magCmp ⟨false,9007199254740992,16,0⟩ != .gt
  if !fast && (m > 9007199254740992 || (bound && n.pow ≥ 0) || (!bound && m == 9007199254740992)) then return n
  return (decimal? ((if n.neg then "-" else "") ++ toString m)).getD n

private def numericBound (i v : J) (l : Loc) (low strict : Bool) : Option Node := do
  let limit ← number? v
  let errKey := match low, strict with
    | true, false => "minimum"
    | true, true => "exclusiveMinimum"
    | false, false => "maximum"
    | false, true => "exclusiveMaximum"
  let some n := number? i | return leaf l errKey
  if limit.pow < 0 && n.pow + Int.ofNat n.width > 309 then return leaf l errKey
  let ord := (fastNumber i v n limit true).cmp limit
  let fails := (strict && ord == .eq) || (if low then ord == .lt else ord == .gt)
  if !fails then return leaf l errKey
  let rel := match low, strict with
    | true, false => " is less than the minimum of "
    | true, true => " is less than or equal to the minimum of "
    | false, false => " is greater than the maximum of "
    | false, true => " is greater than or equal to the maximum of "
  return leaf l errKey [i.render ++ rel ++ v.render]

private def multipleNode (i v : J) (l : Loc) : Option Node := do
  let divisor ← number? v
  let some n := number? i | return leaf l "multipleOf"
  let n := fastNumber i v n divisor false
  if n.multiple divisor then return leaf l "multipleOf"
  return leaf l "multipleOf" [i.render ++ " is not a multiple of " ++ v.render]

private inductive UnitKind where
  | chars
  | items
  | props

private def measure : UnitKind → J → Option Nat
  | .chars, .str s => some s.length
  | .items, .arr xs => some xs.length
  | .props, .obj fs => some fs.length
  | _, _ => none

private def unitName : UnitKind → Bool → String
  | .chars, true => "character"
  | .chars, false => "characters"
  | .items, true => "item"
  | .items, false => "items"
  | .props, true => "property"
  | .props, false => "properties"

private def sizeRelation : UnitKind → Bool → String
  | .chars, true => " is shorter than "
  | .chars, false => " is longer than "
  | _, true => " has less than "
  | _, false => " has more than "

private def sizeNode (i v : J) (l : Loc) (key : String) (u : UnitKind) (low : Bool) :
    Option Node := do
  let limit ← number? v
  guard (limit.pow ≥ 0)
  let some size := measure u i | return leaf l key
  let maxU64 : Nat := 18446744073709551615
  let count := if limit.neg then 0 else if limit.pow + Int.ofNat limit.width > 20 then maxU64
    else min maxU64 (limit.coeff * 10^limit.pow.toNat)
  if (if low then size ≥ count else size ≤ count) then return leaf l key
  return leaf l key [i.render ++ sizeRelation u low ++ toString count ++ " " ++ unitName u (count == 1)]

private def missing (i : J) (names : List J) : List String :=
  names.filterMap fun
    | .str s => if i.has s then none else some (quote s ++ " is a required property")
    | _ => none

private def requiredNode (i : J) (names : List J) (l : Loc) : Node :=
  match i with
  | .obj _ => leaf l "required" (missing i names)
  | _ => leaf l "required"

private def dependentNode (i : J) (deps : List (String × J)) (l : Loc) : Node :=
  match i with
  | .obj _ =>
    let errs := (sortPairs deps).flatMap fun (k, v) =>
      if i.has k then missing i v.elems else []
    leaf l "dependentRequired" errs
  | _ => leaf l "dependentRequired"

private def enabled (v : J) : Bool := match v with | .bool true => true | _ => false

/- Evaluate one scalar (non-recursive) keyword. loc is the enclosing schema
   location. none means no evaluation node: absent, not this handler's keyword,
   or disabled (e.g. uniqueItems: false). Type-inapplicable assertions succeed
   with a leaf. Schema compilation and cross-keyword ordering are external. -/
def applyKey (cfg : Cfg) (schema inst : J) (loc : Loc) (key : String) : Option Node := do
  let v ← schema.get? key
  let l := loc.kw key
  match key with
  | "type" => typeNode cfg inst v l
  | "const" =>
    if cfg.draft == 4 then none
    else if equal inst v then some (leaf l key)
    else some (leaf l key [v.render ++ " was expected"])
  | "enum" =>
    match v with
    | .arr xs => some (enumNode inst xs l)
    | _ => none
  | "minimum" | "maximum" =>
    let low := key == "minimum"
    let ex := if low then "exclusiveMinimum" else "exclusiveMaximum"
    numericBound inst v l low (cfg.draft == 4 && enabled (schema.get ex))
  | "exclusiveMinimum" | "exclusiveMaximum" =>
    if cfg.draft == 4 then none else numericBound inst v l (key == "exclusiveMinimum") true
  | "multipleOf" => multipleNode inst v l
  | "minLength" => sizeNode inst v l key .chars true
  | "maxLength" => sizeNode inst v l key .chars false
  | "minItems" => sizeNode inst v l key .items true
  | "maxItems" => sizeNode inst v l key .items false
  | "minProperties" => sizeNode inst v l key .props true
  | "maxProperties" => sizeNode inst v l key .props false
  | "required" =>
    match v with
    | .arr xs => some (requiredNode inst xs l)
    | _ => none
  | "dependentRequired" =>
    match v with
    | .obj ds => if cfg.draft ≥ 2019 then some (dependentNode inst ds l) else none
    | _ => none
  | "uniqueItems" =>
    if !enabled v then none
    else if hasDuplicate {} inst.elems then some (leaf l key [inst.render ++ " has non-unique elements"])
    else some (leaf l key)
  | _ => none

end JsV.Scalar
