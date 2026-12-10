import Richgo.UnicodeData
namespace Richgo.Unicode

private structure Span where
  lo : Nat
  hi : Nat
  dest : Nat := 0

private def natOf (s : String) : Nat := s.toNat?.getD 0

private def unpack (row : String) : Array Span := Id.run do
  let mut next := 0
  let mut rs := #[]
  if row.isEmpty then return rs
  for token in row.splitOn "," do
    let fields := token.splitOn "."
    let lo := next + natOf (fields.headD "0")
    let hi := lo + natOf (fields[1]?.getD "0")
    rs := rs.push { lo, hi, dest := natOf (fields[2]?.getD "0") }
    next := hi+1
  return rs

private def lookup (rs : Array Span) (n : Nat) : Option Span :=
  search (rs.size.log2+1) 0 rs.size
where
  search : Nat → Nat → Nat → Option Span
    | 0, _, _ => none
    | k+1, a, b => do
      let m := (a+b)/2
      let r ← rs[m]?
      if n < r.lo then search k a m
      else if n > r.hi then search k (m+1) b
      else some r

/-- Decode at regex compilation, not for each scalar in the log. -/
def property (name : String) : Option (Char → Bool) := do
  if name == "Any" then return fun _ => true
  let (_, row) ← Richgo.UnicodeData.properties.find? (fun kv => kv.1 == name)
  let rs := unpack row
  return fun c => (lookup rs c.toNat).isSome

private def foldTable : Array Span := unpack Richgo.UnicodeData.foldSteps

/-- Simple folding, including cycles that are not ASCII pairs (e.g. Greek
    sigma/final sigma). The encoded classes have at most four members. -/
def withFold (p : Char → Bool) (c : Char) : Bool :=
  p c || orbit 3 c.toNat
where
  orbit : Nat → Nat → Bool
    | 0, _ => false
    | k+1, n =>
      match lookup foldTable n with
      | none => false
      | some span =>
        let next := span.dest + (n - span.lo)
        next != c.toNat && (p (Char.ofNat next) || orbit k next)

end Richgo.Unicode
