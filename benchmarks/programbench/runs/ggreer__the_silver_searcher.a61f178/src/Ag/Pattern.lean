import Ag.Types
import Ag.RegexBase
import Ag.RegexParse
import Ag.RegexMatch
namespace Ag.Pattern
open Ag.Types Ag.RegexBase Ag.RegexMatch

/-- Normalized needle and Knuth-Morris-Pratt prefix links. -/
structure Literal where
  needle : ByteArray
  links : Array Nat
  ci : Bool
  word : Bool
  deriving Inhabited

inductive Engine where
  | literal (lit : Literal)
  | regex (recipe : Recipe)
  | whole
  deriving Inhabited

structure Pattern where
  engine : Engine
  multiline : Bool
  maxCount : Nat
  deriving Inhabited

def border (needle : ByteArray) (links : Array Nat) (k b : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 0
    | fuel+1, n =>
      if byteAt needle n == b then n+1
      else if n == 0 then 0
      else go fuel (links[n-1]?.getD 0)
  go (k+1) k

def makeLiteral (q : ByteArray) (ci word : Bool) : Literal := Id.run do
  let mut needle := q
  if ci then
    needle := ByteArray.empty
    for b in q do needle := needle.push (UInt8.ofNat (lower b.toNat))
  let mut links := Array.emptyWithCapacity needle.size
  let mut k := 0
  for i in [:needle.size] do
    if i > 0 then k := border needle links k (byteAt needle i)
    links := links.push k
  return ⟨needle,links,ci,word⟩

def upperByte (b : UInt8) : Bool := 65 ≤ b.toNat && b.toNat ≤ 90

def metaByte (b : UInt8) : Bool :=
  match Char.ofNat b.toNat with
  | '\\' | '^' | '$' | '.' | '[' | '(' | ')' | '*' | '+' | '?' | '{' | '|' => true
  | _ => false

def byteSome (q : ByteArray) (f : UInt8 → Bool) : Bool := Id.run do
  for b in q do
    if f b then return true
  return false

/-- An exact string written using regex escapes can use the same matcher as
    a plain literal when it has uniform case options. -/
def exactBytes (tree : Rx) : Option (ByteArray × Bool) := do
  let (Atom.byte _ ci) :: _ ← atomList tree [] | none
  let atoms ← atomList tree []
  let mut bs := ByteArray.empty
  for a in atoms do
    let .byte n c := a | none
    if c != ci then none else bs := bs.push (UInt8.ofNat n)
  return (bs,ci)

def compile (o : Ag.Types.Options) : Except String Pattern := do
  let q := o.query.toUTF8
  let ci := o.caseMode == "ignore" || (o.caseMode == "smart" && !(byteSome q upperByte))
  let wrap := fun e => Pattern.mk e o.multiline o.maxCount
  if !o.literal && !o.word && o.query == "." then return wrap .whole
  if q.size > 0 && (o.literal || !(byteSome q metaByte)) then
    return {engine := .literal (makeLiteral q ci o.word), multiline := true, maxCount := o.maxCount}
  let source := if o.word then ("\\b(?:" ++ o.query ++ ")\\b").toUTF8 else q
  match Ag.RegexParse.parse source {ci := ci} with
  | .error f => return ← .error (diagnostic f)
  | .ok parsed =>
    if let some (strBytes,caseI) := exactBytes parsed.tree then
      return wrap (.literal (makeLiteral strBytes caseI o.word))
    return wrap (.regex (prepare parsed false))

def literalSearch (p : Literal) (v : Subject) (cap : Nat) (out : Hits) : Hits :=
  let size := p.needle.size
  let rec loop : Nat → Nat → Nat → Hits → Hits
    | 0, _, _, acc => acc
    | left+1, i, k, acc =>
      let b := byteAt v.data i
      let z := if p.ci then lower b else b
      let j := if byteAt p.needle k == z then k+1 else
        if k == 0 then 0 else border p.needle p.links (p.links[k-1]?.getD 0) z
      if j < size then loop left (i+1) j acc else
      let h := i+1
      let l := h-size
      if !p.word || (v.boundary l && v.boundary h) then
        let ns := acc.add l h
        if ns.full cap then ns else loop left h 0 ns
      else loop left h (p.links[size-1]?.getD 0) acc
  if size == 0 || size > v.hi-v.lo || out.full cap then out
  else loop (v.hi-v.lo) v.lo 0 out

def inSubject (p : Pattern) (v : Subject) (out : Hits) : Hits :=
  if v.hi ≤ v.lo || out.full p.maxCount then out else
  match p.engine with
  | .whole => out.add v.lo v.hi
  | .literal lit => literalSearch lit v p.maxCount out
  | .regex pat => search pat v p.maxCount out

def lineStop (d : ByteArray) (i : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, j => j
    | left+1, j => if byteAt d j == 10 then j else go left (j+1)
  go (d.size-i) i

/-- Nonoverlapping half-open *byte* spans; no display, inversion or line
    expansion is applied. In per-line mode keep offsets in the original buffer. -/
def findAll (p : Pattern) (data : ByteArray) : List Ag.Types.Span :=
  let rec lines : Nat → Nat → Hits → Hits
    | 0, _, acc => acc
    | fuel+1, i, acc =>
      if i ≥ data.size || acc.full p.maxCount then acc else
      let j := lineStop data i
      let ns := inSubject p ⟨data,i,j⟩ acc
      if j == data.size then ns else lines fuel (j+1) ns
  let hits := if p.multiline then inSubject p ⟨data,0,data.size⟩ {} else lines data.size 0 {}
  hits.rev.reverse

end Ag.Pattern

