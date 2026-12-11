import Xsv.Text
import Xsv.Types
import Xsv.StatsFloat
import Std.Data.HashMap
import LojitaCtx.Posix.Types
namespace Xsv.StatsColumn

open Xsv.Types Xsv.StatsFloat

structure Options where
  median : Bool
  mode : Bool
  cardinality : Bool
  nulls : Bool

def options (a : Args) : Options :=
  let flag := fun k => a.has "everything" || a.has k
  ⟨flag "median", flag "mode", flag "cardinality", a.has "nulls"⟩

def headings (o : Options) : Row :=
  (["field", "type", "sum", "min", "max", "min_length", "max_length", "mean", "stddev"] ++
   (if o.median then ["median"] else []) ++ (if o.mode then ["mode"] else []) ++
   (if o.cardinality then ["cardinality"] else [])).map b

abbrev Counts := Std.HashMap Field Nat

def bump (cs : Counts) (k : Field) : Counts :=
  cs.insert k (cs.getD k 0 + 1)

def uniqueMode (cs : Counts) : Field := Id.run do
  let mut highest := 1
  let mut answer := b "N/A"
  for (v,n) in cs.toList.mergeSort (fun p q => p.1 <= q.1) do
    if n > highest then
      highest := n
      answer := v
    else if n == highest then
      answer := b "N/A"
      highest := 1
  return answer

structure Limits (α : Type) where
  low : α
  high : α
  deriving Inhabited

def bound [LT α] [DecidableLT α] (r : Limits α) (x : α) : Limits α :=
  ⟨if x < r.low then x else r.low, if r.high < x then x else r.high⟩

def addBound [LT α] [DecidableLT α] (r : Option (Limits α)) (x : α) : Option (Limits α) :=
  some (match r with | none => ⟨x, x⟩ | some p => bound p x)

-- Only widen the numeric type. In particular, once a string has made the
-- column nonnumeric, later numbers are not samples in the median buffer.
inductive Values where
  | empty
  | integers (sum : Int) (bounds : Limits Int)
  | floats (sum : Float) (bounds : Limits Float)
  | strings
  deriving Inhabited

private def pushFloat (sum : Float) (r : Option (Limits Float)) (raw : Field) :
    Values × Option Float :=
  match floating? raw with
  | none => (.strings, none)
  | some x =>
    (.floats (sum + x) (match r with | none => ⟨x, x⟩ | some lim => bound lim x), some x)

private def infer (raw : Field) : Values → Values × Option Float
  | .strings => (.strings, none)
  | .floats s r => pushFloat s (some r) raw
  | .integers s r =>
    match integer? raw with
    | some i => (.integers (s + i) (bound r i), some (ofInt i))
    | none => pushFloat (ofInt s) (some ⟨ofInt r.low, ofInt r.high⟩) raw
  | .empty =>
    match integer? raw with
    | some i => (.integers i ⟨i,i⟩, some (ofInt i))
    | none => pushFloat 0 none raw

structure Population where
  size : Nat := 0
  mean : Float := 0
  variance : Float := 0
  deriving Inhabited

-- Keep the update order of the online population-variance calculation.
def Population.push (p : Population) (x : Float) : Population :=
  let n := p.size + 1
  let delta := x - p.mean
  let m := p.mean + delta / (UInt64.ofNat n).toFloat
  ⟨n, m, ((UInt64.ofNat p.size).toFloat * p.variance + delta * (x - m)) / (UInt64.ofNat n).toFloat⟩

structure Column where
  values : Values := .empty
  unknown : Bool := false
  lengths : Option (Limits Nat) := none
  rawRange : Option (Limits Field) := none
  pop : Population := {}
  samplesRev : List Float := []
  counts : Counts := {}
  deriving Inhabited

def observe (o : Options) (c : Column) (raw : Field) : Column := Id.run do
  let c := { c with lengths := addBound c.lengths raw.length,
                    counts := if o.mode || o.cardinality then bump c.counts raw else c.counts }
  if raw.isEmpty then
    return if o.nulls then { c with pop := c.pop.push 0 } else c
  let (values, sample) := infer raw c.values
  let c := { c with values, unknown := c.unknown || (String.fromUTF8? raw.toByteArray).isNone, rawRange := addBound c.rawRange raw }
  match sample with
  | none => return c
  | some x =>
    return { c with pop := c.pop.push x,
                    samplesRev := if o.median then x :: c.samplesRev else c.samplesRev }

private def joinLimits [LT α] [DecidableLT α] (a b : Limits α) : Limits α :=
  ⟨if b.low < a.low then b.low else a.low, if a.high < b.high then b.high else a.high⟩

private def joinRanges [LT α] [DecidableLT α] : Option (Limits α) → Option (Limits α) → Option (Limits α)
  | some x, some y => some (joinLimits x y)
  | none, r | r, none => r

private def floatBounds (r : Limits Int) : Limits Float := ⟨ofInt r.low, ofInt r.high⟩

private def joinValues : Values → Values → Values
  | .strings, _ | _, .strings => .strings
  | .empty, v | v, .empty => v
  | .integers s a, .integers t b => .integers (s+t) (joinLimits a b)
  | .floats s a, .floats t b => .floats (s+t) (joinLimits a b)
  | .floats s a, .integers t b => .floats (s+ofInt t) (joinLimits a (floatBounds b))
  | .integers s a, .floats t b => .floats (ofInt s+t) (joinLimits (floatBounds a) b)

private def joinPop (a b : Population) : Population :=
  if a.size == 0 then b else if b.size == 0 then a else
    let n := a.size + b.size
    let n1 := (UInt64.ofNat a.size).toFloat
    let n2 := (UInt64.ofNat b.size).toFloat
    let total := (UInt64.ofNat n).toFloat
    let delta := b.mean - a.mean
    ⟨n, (a.mean*n1 + b.mean*n2) / total, (n1*a.variance + n2*b.variance)/total + n1*n2*(delta*delta)/(total*total)⟩

-- Combine independently scanned, adjacent indexed-file chunks. Median
-- samples are concatenated in input order (the buffers are held reversed).
def combine (a b : Column) : Column := Id.run do
  let mut counts := a.counts
  for (v,n) in b.counts do
    counts := counts.insert v (counts.getD v 0 + n)
  return { unknown := a.unknown || b.unknown, values := joinValues a.values b.values, rawRange := joinRanges a.rawRange b.rawRange,
           lengths := joinRanges a.lengths b.lengths, pop := joinPop a.pop b.pop,
           samplesRev := b.samplesRev ++ a.samplesRev, counts }

def median (rev : List Float) : Field := Id.run do
  if rev.isEmpty then return []
  let xs := rev.reverse.mergeSort (fun x y => !(y < x))
  let n := xs.length
  let i := n / 2
  let hi := xs[i]?.getD 0
  return b (display (if n % 2 == 1 then hi else ((xs[i-1]?.getD 0) + hi) / 2))

private def rangeCells {α : Type} (f : α → Field) : Option (Limits α) → Row
  | none => [[], []]
  | some r => [f r.low, f r.high]

def cells (o : Options) (c : Column) (label : Field) : Row :=
  let fb := fun x => b (display x)
  let numbers := match c.values with
    | .empty => [b "NULL", [], [], []]
    | .strings => [b (if c.unknown then "Unknown" else "Unicode"), []] ++ rangeCells Text.lossy c.rawRange
    | .integers s r => [b "Integer", b (toString (((s + 9223372036854775808) % 18446744073709551616) - 9223372036854775808)), b (toString r.low), b (toString r.high)]
    | .floats s r => [b "Float", fb s, fb r.low, fb r.high]
  let moments := match c.values with
    | .empty | .strings => [[], []]
    | _ => [fb c.pop.mean, fb c.pop.variance.sqrt]
  [label] ++ numbers ++ rangeCells (fun n => b (toString n)) c.lengths ++ moments ++
    (if o.median then [median c.samplesRev] else []) ++
    (if o.mode then [Text.lossy (uniqueMode c.counts)] else []) ++
    (if o.cardinality then [b (toString c.counts.size)] else [])

end Xsv.StatsColumn
