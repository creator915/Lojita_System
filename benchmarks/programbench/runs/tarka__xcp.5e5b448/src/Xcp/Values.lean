import Xcp.Types
namespace Xcp.Values
open Xcp.Types

private def max64 : Nat := 18446744073709551615

private def dropPlus (s : String) : List Char :=
  match s.toList with
  | '+' :: cs => cs
  | cs => cs

private def workers (s : String) : Except String Nat := do
  let invalid := "invalid digit found in string"
  if s.isEmpty then throw "cannot parse integer from empty string"
  let cs := dropPlus s
  if cs.isEmpty then throw invalid
  cs.foldlM (fun n c => do
    if !c.isDigit then throw invalid
    let k := 10 * n + (c.toNat - '0'.toNat)
    if k > max64 then throw "number too large to fit in target type"
    return k) 0

private def scale (unit : String) : Option Nat := do
  match unit.toLower.toList with
  | [] => return 1
  | 'b' :: rest => guard (rest.all (· == 'b')); return 1
  | c :: rest =>
    let units := ['k', 'm', 'g', 't', 'p', 'e']
    let i := units.idxOf c
    guard (i < units.length)
    if rest == ['i','b'] then return 1024 ^ (i+1)
    if (rest.dropWhile (· == c)) == ['b'] || rest.all (· == c) then
      return 1000 ^ (i+1)
    let group := String.singleton c
    if ((unit.splitOn (group ++ "ib")).all String.isEmpty) then return 1024 ^ (i+1)
    if ((unit.splitOn (group ++ "b")).all String.isEmpty) then return 1000 ^ (i+1)
    none

private def exponent (cs : List Char) : Int × List Char := Id.run do
  let 'e' :: tail := cs | return (0,cs)
  let (negative, rest) := match tail with
    | '-' :: t => (true,t)
    | '+' :: t => (false,t)
    | t => (false,t)
  let digits := rest.takeWhile Char.isDigit
  if digits.isEmpty then return (0,cs)
  let e := digits.foldl (fun a c => min 1000000 (10 * a + (c.toNat - '0'.toNat))) 0
  return (if negative then -(Int.ofNat e) else Int.ofNat e, rest.drop digits.length)

-- Work in decimal digits so both fractional SI units and powers of two
-- can be converted without losing precision on large integral sizes.
private def byteSize (s : String) : Option Nat := do
  let text := s.trimAscii.toString.toLower
  let cs := dropPlus text
  if cs == "inf".toList || cs == "infinity".toList then return max64
  if cs.take 3 == "nan".toList then
    let _ ← scale (String.ofList (cs.drop 3)).trimAsciiStart.toString
    return 0
  let whole := cs.takeWhile Char.isDigit
  let (frac, tail) := match cs.drop whole.length with
    | '.' :: rest => (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
    | rest => ([], rest)
  guard (!whole.isEmpty || !frac.isEmpty)
  let (exp, suffix) := exponent tail
  let factor ← scale (String.ofList suffix).trimAsciiStart.toString
  let digits := whole ++ frac
  let point := (Int.ofNat whole.length) + exp
  if point < 0 then
    guard (!suffix.isEmpty || digits.all (· == '0'))
    if point < -20 then return 0
  let left := digits.take point.toNat
  let right := List.replicate (-point).toNat '0' ++ digits.drop point.toNat
  guard (!suffix.isEmpty || right.all (· == '0'))
  let n := left.foldl (fun a c => min max64 (10 * a + (c.toNat - '0'.toNat))) 0
  let f := right.foldr (fun c a => ((c.toNat - '0'.toNat) * factor + a) / 10) 0
  return min max64 (n * factor * 10 ^ min 20 (point.toNat - digits.length) + f)

def setValue (o : Options) (key value : String) : Except String Options := do
  let v := value.toLower
  let unexpected := "Invalid arguments: Unexpected value for '" ++ key ++ "': " ++ value
  match key with
  | "workers" => return { o with workers := ← workers value }
  | "block-size" =>
    let some n := byteSize value | throw "could not interpret string as byte size"
    return { o with blockSize := n }
  | "driver" =>
    if v != "parfile" && v != "parblock" then throw ("Unknown driver: " ++ value)
    return { o with driver := v }
  | "backup" =>
    if !["none", "off", "auto", "numbered"].contains v then throw unexpected
    return { o with backup := if v == "off" then "none" else v }
  | "reflink" =>
    if !["auto", "never", "always"].contains v then throw unexpected
    return { o with reflink := v }
  | "target-directory" => return { o with target := some value }
  | _ => throw unexpected

end Xcp.Values
