import Tokei.Types
import Tokei.Catalog
import Tokei.JsonSyntax
namespace Tokei.JsonInput

open Tokei.Types Tokei.JsonSyntax

structure Summary where
  counts : Counts
  reports : List Report
  children : List (String × List Report)
  inaccurate : Bool

structure Archive where
  languages : List (String × Summary)
  total : Summary

-- Alongside display names, the archive reader accepts these case-sensitive enum
-- spellings. The CLI's case-insensitive type-filter lookup is not the same rule.
private abbrev language? := Tokei.Catalog.serializedName

private def uniqueField (fields : List (String × Value)) (key : String) : Option Value :=
  match fields.filter (fun p => p.1 == key) with
  | [(_,v)] => some v
  | _ => none

-- Serde structs accept objects and exact-length positional sequences. An object
-- may have extra members, but every required member must occur exactly once.
private def members (keys : List String) : Value → Option (List Value)
  | .obj fs => keys.mapM (uniqueField fs)
  | .arr xs => if xs.length == keys.length then some xs else none
  | _ => none

private def count? : Value → Option Nat
  | .num s => do
    guard (s.utf8ByteSize ≤ 20)
    let n ← s.toNat?
    guard (n ≤ 18446744073709551615)
    return n
  | _ => none

private def counts? (b c m : Value) : Option Counts := do
  return { blanks := ← count? b, code := ← count? c, comments := ← count? m }

private def insertField {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k,v)]
  | (a,b) :: xs => if a == k then (k,v) :: xs else (a,b) :: insertField k v xs

private def sorted {α : Type} (xs : List (String × α)) : List (String × α) :=
  xs.mergeSort (fun a b => Tokei.Catalog.rank a.1 ≤ Tokei.Catalog.rank b.1)

private def langEntries {α : Type} (read : String → Value → Option α)
    (fs : List (String × Value)) : Option (List (String × α)) := do
  let xs ← fs.foldlM (m := Option) (init := ([] : List (String × α))) fun acc (key, j) => do
    let k ← language? key
    let v ← read k j
    return insertField k v acc
  return sorted xs

private def langMap {α : Type} (read : String → Value → Option α) : Value → Option (List (String × α))
  | .obj fs => langEntries read fs
  | _ => none

-- The reference JSON reader permits at most 127 simultaneously visited
-- containers. Stats visit two: the record and its blobs map (even when empty).
private def readStats : Nat → Value → Option Stats
  | d + 2, v => do
    let [b,c,m,blobs] ← members ["blanks","code","comments","blobs"] v | none
    let counts ← counts? b c m
    let blobs ← langMap (fun _ => readStats d) blobs
    return { counts, blobs }
  | _, _ => none

private def readReport : Nat → String → Value → Option Report
  | d+1, lang, v => do
    let [j,.str name] ← members ["stats","name"] v | none
    let stats ← readStats d j
    return { lang, name, stats }
  | _, _, _ => none

private def readReports : Nat → String → Value → Option (List Report)
  | d+1, lang, .arr xs => xs.mapM (readReport d lang)
  | _, _, _ => none

private def readSummary : Nat → String → Value → Option Summary
  | d+2, lang, v => do
    let [b,c,m,rs,cs,.boolean inaccurate] ←
      members ["blanks","code","comments","reports","children","inaccurate"] v | none
    let counts ← counts? b c m
    let reports ← readReports (d+1) lang rs
    let children ← langMap (readReports d) cs
    return { counts, reports, children, inaccurate }
  | _, _, _ => none

-- Non-Total language entries are first read as generic values; even a later
-- ignored field in one must have finite machine numbers. In contrast, an
-- unknown field in the directly read Total struct is skipped.
private def leading64 (acc used : Nat) : List Char → Nat × Nat
  | [] => (acc, used)
  | c :: cs =>
    let n := 10 * acc + (c.toNat - 48)
    if n > 18446744073709551615 then (acc, used) else leading64 n (used+1) cs

private def roundedInteger (n : Nat) : Nat :=
  let spacing := 2 ^ (n.log2 - 52)
  let q := n / spacing
  let rem2 := n % spacing * 2
  if rem2 > spacing || (rem2 == spacing && q % 2 == 1) then (q+1) * spacing else q * spacing

private def finiteNumber (s : String) : Bool := Id.run do
  if s.utf8ByteSize ≤ 308 && !s.contains 'e' && !s.contains 'E' then return true
  let cs := s.toList.dropWhile (· == '-')
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let exponent := cs.drop (mant.length + 1)
  let whole := (mant.takeWhile (· != '.')).length
  let (sig, used) := leading64 0 0 (mant.filter (· != '.'))
  if sig == 0 then return true
  let digits := exponent.dropWhile (fun c => c == '-' || c == '+')
  let limit := mant.length + 310
  let mag := digits.foldl (fun n c => min limit (10 * n + (c.toNat - 48))) 0
  let p := if exponent.head? == some '-' then whole - (used + mag) else (whole + mag) - used
  if p ≤ 288 then return true
  if p > 308 then return false
  -- At the upper boundary both factors are rounded binary64 integers. Compare
  -- the exact product to the half-ULP overflow threshold, without float I/O.
  return roundedInteger sig * roundedInteger (10 ^ p) < (2^1024 - 2^970 : Nat)

private def fitsDepth : Nat → Value → Bool
  | 0, .arr _ | 0, .obj _ => false
  | d+1, .arr xs => xs.all (fitsDepth d)
  | d+1, .obj xs => xs.all (fun x => fitsDepth d x.2)
  | _, .num s => finiteNumber s
  | _, _ => true

/-- Read a whole snapshot, including the mandatory Total struct. Counts,
reports, and child maps are separately type-checked (not equated). -/
def decode (s : String) : Option Archive := do
  let .obj fs ← parse s | none
  let t ← uniqueField fs "Total"
  let total ← readSummary 126 "Total" t
  let languages ← langEntries (fun k v => do
    guard (fitsDepth 126 v)
    readSummary 126 k v) (fs.filter (fun p => p.1 != "Total"))
  return { total, languages }

/-- For --input, snapshot deserialization is a validity check. With either a
file or stdin the reference keeps only the current scan; neither archived
reports nor the synthetic Total children are appended to it. -/
def load (s : String) : Option (List Report) :=
  (decode s).map fun _ => []

end Tokei.JsonInput
