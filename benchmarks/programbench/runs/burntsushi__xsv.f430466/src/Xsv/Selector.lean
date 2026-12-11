import Xsv.Types
import Xsv.RegexVM
import Xsv.Regex
namespace Xsv.Selector
open Xsv.Types

private inductive Column where
  | number (ordinal : Nat)
  | named (name : String) (occurrence : Nat)

private inductive Item where
  | single (col : Column)
  | span (lo hi : Option Column)

-- Quoting protects separators. The delimited token still undergoes numeric lookup.
private def readQuoted (acc : List Char) : List Char → Except String (String × List Char)
  | '"' :: '"' :: rest => readQuoted ('"' :: '"' :: acc) rest
  | '"' :: rest => .ok (String.ofList acc.reverse, rest)
  | c :: rest => readQuoted (c :: acc) rest
  | [] => .error "Unclosed quote, missing closing \"."

private def sep (c : Char) := c == ',' || c == '-' || c == '['

-- Command-line ordinals use an unsigned 64-bit index; Rust also accepts a leading '+'.
private def ordinal (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: digits => go 0 digits
  | digits => go 0 digits
where
  go (acc : Nat) : List Char → Except String Nat
    | [] => .ok acc
    | c :: cs =>
      if !c.isDigit then .error "invalid digit found in string" else
        let next := 10 * acc + (c.toNat - 48)
        if next > 18446744073709551615 then .error "number too large to fit in target type"
        else go next cs

private def indexed (s : String) (cs : List Char) :
    Except String (Column × List Char) := do
  match cs with
  | '[' :: rest =>
    let digits := rest.takeWhile (· != ']')
    let ']' :: tail := rest.drop digits.length
      | throw "Unclosed index bracket, missing closing ]."
    let index := String.ofList digits
    let n ← (ordinal index).mapError (fun cause =>
      s!"Could not convert '{index}' to an integer: {cause}")
    return (.named s n, tail)
  | _ =>
    if let .ok n := ordinal s then return (.number n, cs)
    return (.named s 0, cs)

private def readCol : List Char → Except String (Column × List Char)
  | '"' :: cs => do
    let (name, tail) ← readQuoted [] cs
    indexed name tail
  | cs =>
    let raw := cs.takeWhile (fun c => !(sep c))
    indexed (String.ofList raw) (cs.drop raw.length)

private def readEnd (start : Option Column) (cs : List Char) :
    Except String (Item × List Char) := do
  match cs with
  | [] | ',' :: _ => return (.span start none, cs)
  | _ =>
    let (last, tail) ← readCol cs
    return (.span start (some last), tail)

private def readItem : List Char → Except String (Item × List Char)
  | '-' :: cs => readEnd none cs
  | cs => do
    let (first, tail) ← readCol cs
    match tail with
    | '-' :: rest => readEnd (some first) rest
    | _ => return (.single first, tail)

private def readItems : Nat → List Char → List Item → Except String (List Item)
  | _, [], acc => .ok acc.reverse
  | 0, _, _ => .error "Invalid selection."
  | k+1, cs, acc => do
    let (item, tail) ← readItem cs
    match tail with
    | [] => return (item :: acc).reverse
    | ',' :: rest => readItems k rest (item :: acc)
    | c :: _ => throw s!"Expected end of field but got '{c}' instead."

private def resolve (header : Row) (noHeaders : Bool) : Column → Except String Nat
  | .number n =>
    if n == 0 || header.length < n then
      .error s!"Selector index {n} is out of bounds. Index must be >= 1 and <= {header.length}."
    else .ok (n - 1)
  | .named name occurrence => do
    if noHeaders then throw s!"Cannot use names ('{name}') in selection with --no-headers set."
    let wanted := b name
    let hits := (header.zipIdx.filter fun p => p.1 == wanted).map Prod.snd
    if hits.isEmpty then
      throw s!"Selector name '{name}' does not exist as a named header in the given CSV data."
    match hits[occurrence]? with
    | none => throw s!"Selector index '{occurrence}' for name '{name}' is out of bounds. Must be >= 0 and <= {hits.length - 1}."
    | some i => return i

private def resolveItem (header : Row) (noHeaders : Bool) : Item → Except String (List Nat)
  | .single c => do return [← resolve header noHeaders c]
  | .span lo hi => do
    let l ← lo.elim (.ok 0) (resolve header noHeaders)
    let h ← hi.elim (.ok (header.length - 1)) (resolve header noHeaders)
    if header.isEmpty then return []
    if l ≤ h then return (List.range (h - l + 1)).map (l + ·)
    return (List.range (l - h + 1)).map (l - ·)

private def readSpec (spec : String) : Except String (Bool × List Item) := do
  let (inv, chars) := match spec.toList with
    | '!' :: cs => (true, cs)
    | cs => (false, cs)
  return (inv, ← readItems (chars.length + 1) chars [])

private def columns (spec : Bool × List Item) (header : Row) (noHeaders : Bool) :
    Except String (List Nat) := do
  let (inv,items) := spec
  let allCols := List.range header.length
  if items.isEmpty then return if inv then [] else allCols
  let sel := (← items.mapM (resolveItem header noHeaders)).flatten
  if !inv then return sel
  let excluded := sel.foldl (fun a i => a.setIfInBounds i true) (Array.replicate header.length false)
  return allCols.filter (fun i => excluded[i]? != some true)

/-- Resolve against the first record, with zero-based results. Order and
    multiplicity are retained except when taking the complement. -/
def validate (spec : String) : Except String Unit := do
  let _ ← readSpec spec
  pure ()

def parse : Selector := fun spec header noHeaders => do
  columns (← readSpec spec) header noHeaders

private def columnsFor (spec : String) (a : Args) (d : Data) : Except String (List Nat) := do
  let fields ← readSpec spec
  -- A read error before the first record is not a zero-column header.
  if d.rows.isEmpty && !d.err.isEmpty then throw d.err
  columns fields d.header a.noHead

def select (a : Args) (d : Data) : Output :=
  match columnsFor (a.pos.headD "") a d with
  | .error msg => fail msg
  | .ok cols => finish (csv (if d.rows.isEmpty && !a.noHead then [[]] else d.rows.map (project cols))) d.err

def search (a : Args) (d : Data) : Output :=
  match Xsv.Regex.compile (a.pos.headD "") (a.has "ignore-case") with
  | .error msg => fail msg
  | .ok pattern =>
    match columnsFor (a.val "select") a d with
    | .error msg => fail msg
    | .ok cols =>
      let invert := a.has "invert-match"
      let keep := fun (row : Row) =>
        let fields := row.toArray
        let matched := cols.any fun i => fields[i]?.any pattern.matches
        matched != invert
      finish (csv ((if !a.noHead && d.rows.isEmpty then [[]] else d.pre a) ++ (d.body a).filter keep)) d.err

def run (a : Args) (d : Data) : Output :=
  match a.cmd with
  | "select" => select a d
  | "search" => search a d
  | _ => fail s!"Unknown command '{a.cmd}'."

end Xsv.Selector
