import Std.Data.HashMap.Basic
import Stk.Types
namespace Stk.Transform
open Stk.Types

-- Parse a C-style numeric prefix. Both commands take floating-point amounts;
-- notably "1" means Bernoulli probability 1 for seq but sample size 1 for sample.
private def signPart : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | cs => (false, cs)

private def decVal (c : Char) : Nat := c.toNat - '0'.toNat

private def hex (c : Char) : Nat :=
  if c.isDigit then decVal c
  else if 'a' <= c.toLower && c.toLower <= 'f' then c.toLower.toNat - 'a'.toNat + 10
  else 16

private def exponent (cs : List Char) (marker : Char) : Int :=
  match cs with
  | c :: rest =>
    if c.toLower != marker then 0 else
    let (neg, ds) := signPart rest
    let v := (ds.takeWhile Char.isDigit).foldl (fun n x => n*10 + decVal x) 0
    if neg then -(v : Int) else v
  | _ => 0

private def magnitude (cs : List Char) (isHex : Bool) : Float := Id.run do
  let dig : Char → Bool := if isHex then fun c => hex c < 16 else Char.isDigit
  let whole := cs.takeWhile dig
  let (frac, rest) := match cs.dropWhile dig with
    | '.' :: ds => (ds.takeWhile dig, ds.dropWhile dig)
    | r => ([], r)
  let base := if isHex then 16 else 10
  let mant := (whole ++ frac).foldl (fun n c => n*base + (if isHex then hex c else decVal c)) 0
  if mant == 0 then return 0
  let places := frac.length * (if isHex then 4 else 1)
  let e := exponent rest (if isHex then 'p' else 'e') - (places : Int)
  -- Avoid constructing enormous powers for exponents far outside binary64.
  if e > 1024 then return Float.ofBits 0x7ff0000000000000
  if e < -((1100 + (whole.length + frac.length) * 4 : Nat) : Int) then return 0
  if !isHex then return OfScientific.ofScientific mant (e < 0) e.natAbs
  if e >= 0 then return OfScientific.ofScientific (mant <<< e.toNat) false 0
  let k := e.natAbs
  return OfScientific.ofScientific (mant * 5^k) true k

private def number (s : String) : Float :=
  let (neg, cs) := signPart (s.toList.dropWhile byteSpace)
  let hd := String.ofList ((cs.take 3).map Char.toLower)
  let f : Float :=
    if hd == "inf" then Float.ofBits 0x7ff0000000000000
    else if hd == "nan" then Float.ofBits 0x7ff8000000000000
    else match cs with
      | '0' :: x :: rest => if x.toLower == 'x' then magnitude rest true else magnitude cs false
      | _ => magnitude cs false
  if neg then -f else f

-- MT19937-64. Each draw twists just the current lane in the ring, so tiny
-- files don't pay for a whole regeneration pass per command.
private structure Stream where
  lanes : Array UInt64
  cursor : Nat := 0

private def initStream (o : Opts) : Stream := Id.run do
  let z := min ((2^63 : Int)-1) (max (-(2^63 : Int)) (atoi (o.val 's' "11")))
  let mut x := (z % (2^64 : Int)).toNat.toUInt64
  let mut lanes := (Array.emptyWithCapacity 312).push x
  for i in [1:312] do
    x := (x ^^^ (x >>> 62)) * 6364136223846793005 + i.toUInt64
    lanes := lanes.push x
  return ⟨lanes, 0⟩

private def draw (g : Stream) : Float × Stream :=
  let i := g.cursor
  let j := (i+1) % 312
  let w := g.lanes
  let get := fun (k : Nat) => w[k]?.getD 0
  let seam := (get i &&& 0xffffffff80000000) ||| (get j &&& 0x7fffffff)
  let x := get ((i+156) % 312) ^^^ (seam >>> 1) ^^^
    (if seam &&& 1 == 0 then 0 else 0xb5026f5aa96619e9)
  let y := x ^^^ ((x >>> 29) &&& 0x5555555555555555)
  let y := y ^^^ ((y <<< 17) &&& 0x71d67fffeda60000)
  let y := y ^^^ ((y <<< 37) &&& 0xfff7eee000000000)
  let bits := (y ^^^ (y >>> 43)) >>> 11
  (bits.toFloat / 9007199254740992, ⟨w.setIfInBounds i x, j⟩)

private def fractionSample (g : Stream) (f : Float) (rs : List Rec) : String := Id.run do
  let mut rng := g
  let mut out := ""
  for r in rs do
    let (v, next) := draw rng
    rng := next
    if v < f then out := out ++ render r
  return out

-- The random stream advances once per record, including those which fill
-- the initial reservoir. Number sampling in one pass prints in slot order.
private def reservoir {α : Type} [Inhabited α] (g : Stream) (cap : Nat) (rs : List Rec)
    (write : α → Nat → Rec → α) : Array α := Id.run do
  let mut slots := #[]
  let mut rng := g
  let mut i := 0
  for r in rs do
    let (v, next) := draw rng
    rng := next
    if i < cap then slots := slots.push (write default i r)
    else
      let j := (v * (i+1).toFloat).toUInt64.toNat
      if let some old := slots[j]? then slots := slots.setIfInBounds j (write old i r)
    i := i + 1
  return slots

-- A one-pass slot copies non-empty fields of the incoming record. This
-- matters for mixed FASTA/FASTQ input and for replacement of a comment.
private def copyRec (old : Rec) (_ : Nat) (r : Rec) : Rec :=
  let copy := fun (s prev : String) => if s.isEmpty then prev else s
  { name := copy r.name old.name, comment := copy r.comment old.comment,
    seq := copy r.seq old.seq, qual := copy r.qual old.qual }

private def selected (rs : List Rec) (ids : List Nat) (idx : Nat) (out : String) : String :=
  match rs, ids with
  | r :: rest, j :: js =>
    if j == idx then selected rest js (idx+1) (out ++ render r)
    else selected rest ids (idx+1) out
  | _, _ => out

private def sample (o : Opts) (fs : Inputs) : Result := Id.run do
  if o.pos.length < 2 then return usageFail "sample"
  let amount := number (o.path 1)
  let fixed := amount >= 1
  let two := o.has '2'
  let warn := if two && !fixed then "[W::stk_sample] when sampling a fraction, option -2 is ignored." else ""
  if two && fixed && o.path == "-" then
    return failure "[E::stk_sample] in the 2-pass mode, the input cannot be STDIN.\n"
  let some contents := fs.get o.path | return failure (warn ++ (openFail "sample").err)
  let rng := initStream o
  let rs := records contents
  if !fixed then return {out := fractionSample rng amount rs, err := warn}
  let k := (amount + 0.499).toUInt64.toNat
  if two then
    let indices := reservoir rng k rs (fun (_ : Nat) i _ => i)
    return {out := selected (records contents) (indices.toList.mergeSort) 0 ""}
  else
    let slots := reservoir rng k rs copyRec
    return {out := slots.foldl (fun acc r => if r.seq.isEmpty then acc else acc ++ render r) ""}

private abbrev Span := Nat × Nat
private abbrev MaskTable := Std.HashMap String (List Span)

private def coordinate (s : List Char) : Option Nat :=
  match s with
  | [] => none
  | c :: _ =>
    if !c.isDigit then none else
    some ((s.takeWhile Char.isDigit).foldl (fun n x => n*10 + decVal x) 0)

private def maskTable (s : String) : MaskTable := Id.run do
  let mut m : MaskTable := {}
  for line in linesOf s do
    match line.toList.splitOnP byteSpace with
    | [] => pure ()
    | key :: cols =>
      if !key.isEmpty then
        let k := String.ofList key
        let b := coordinate (cols[0]?.getD [])
        let e := coordinate (cols[1]?.getD [])
        -- BED is zero-based, half-open. A single positive position denotes
        -- one base (one-based), and a name alone denotes the whole record.
        let span : Span := match b, e with
          | some i, some j => (i,j)
          | some (n+1), none => (n,n+1)
          | _, _ => (0,2^64-1)
        m := m.insert k (span :: (m[k]?.getD []))
  return m

private def maskBase (how : Option Char) (c : Char) : Char := how.getD c.toLower

private def walkSpans (how : Option Char) (invert : Bool) :
    List Char → List Span → Nat → List Char → List Char
  | [], _, _, acc => acc.reverse
  | c :: cs, regions, i, acc =>
    let spans := regions.dropWhile fun r => r.2 <= i
    let inside := match spans with
      | s :: _ => decide (s.1 <= i)
      | _ => false
    let x := if inside != invert then maskBase how c else c
    walkSpans how invert cs spans (i+1) (x :: acc)

private def signedArg (o : Opts) (k : Char) (d : String) : Int :=
  let n := min ((2^63 : Int)-1) (max (-(2^63 : Int)) (atoi (o.val k d)))
  (n + 2^31) % (2^32) - 2^31

private structure SeqConfig where
  width : Nat
  minLen : Nat
  prob : Float
  qMask : Bool
  qMin : Int
  qMax : Int
  qDelta : Int
  how : Option Char
  fake : Option Char
  regions : Option MaskTable
  invert : Bool
  reverseOnly : Bool
  both : Bool
  oddOnly : Bool
  evenOnly : Bool
  strip : Bool
  upper : Bool
  lowerMask : Bool
  noAmbig : Bool
  noQual : Bool
  noComment : Bool

private def readSeqConfig (o : Opts) (fs : Inputs) : SeqConfig :=
  let q := signedArg o 'q' "0"
  let offset := signedArg o 'Q' "33"
  let w := ((signedArg o 'l' "0") % (2^32)).toNat
  let m := o.val 'M'
  let nStdin := o.flags.countP (fun e => e.1 == 'M' && e.2 == "-")
  let masks := if o.has 'M' then
      (fs.get m).map (fun s => maskTable (if m == "-" && nStdin > 1 then "" else s))
    else none
  { width := if w == 2^32-1 then 0 else w
    minLen := ((signedArg o 'L' "0") % (2^64)).toNat
    prob := number (o.val 'f' "1")
    qMask := q > 0
    qMin := q + offset
    qMax := signedArg o 'X' "255"
    qDelta := if o.has 'V' then 33-offset else 0
    how := (o.val 'n').toList.head?
    fake := (o.val 'F').toList.head?
    regions := masks
    invert := o.has 'c'
    reverseOnly := o.has 'r'
    both := o.has 'R'
    oddOnly := o.has '1'
    evenOnly := o.has '2'
    strip := o.has 'S'
    upper := o.has 'U'
    lowerMask := o.has 'x'
    noAmbig := o.has 'N'
    noQual := o.has 'A' || o.has 'a'
    noComment := o.has 'C' }

-- The unwrapped writer is C-string based; field lengths are used by the
-- wrapped writer. After in-place whitespace compaction an old suffix is
-- consequently visible only when not wrapping.
private structure Fields where
  bases : List Char
  quality : List Char
  seqTail : String := ""
  qualTail : String := ""

private def compact (r : Rec) (strip : Bool) : Fields := Id.run do
  let b := r.seq.toList
  let q := r.qual.toList
  if !strip || !b.any byteSpace then return {bases := b, quality := q}
  if q.isEmpty then
    let b' := b.filter (fun c => !byteSpace c)
    return {bases := b', quality := [], seqTail := String.ofList (b.drop b'.length)}
  else
    let selectedChars := (b.zip q).filter fun z => !byteSpace z.1
    let n := selectedChars.length
    return {
      bases := selectedChars.map Prod.fst
      quality := selectedChars.map Prod.snd
      seqTail := String.ofList (b.drop n)
      qualTail := String.ofList (q.drop n)
    }

private def masked (cfg : SeqConfig) (name : String) (f : Fields) : List Char := Id.run do
  let mut bs := f.bases
  if cfg.qMask && !f.quality.isEmpty then
    bs := (bs.zip f.quality).map fun (b, raw) =>
      let q := (raw.toNat : Int)
      if q < cfg.qMin || q > cfg.qMax then maskBase cfg.how b else b
  if cfg.upper then bs := bs.map Char.toUpper
  if cfg.lowerMask then bs := bs.map fun b => if b.isLower then maskBase cfg.how b else b
  if let some m := cfg.regions then
    let spans := (m[name]?.getD []).mergeSort (fun a b => a.1 <= b.1)
    if cfg.invert || !spans.isEmpty then bs := walkSpans cfg.how cfg.invert bs spans 0 []
  return bs

private def nulTerminated (s : String) : String :=
  if s.contains (Char.ofNat 0) then String.ofList (s.toList.takeWhile (· != Char.ofNat 0)) else s

private def emit (r : Rec) (w : Nat) (seqTail qualTail : String) : String :=
  if w != 0 then render r w else
    let isQ := !r.qual.isEmpty
    (if isQ then "@" else ">") ++ header r ++ "\n" ++ nulTerminated (r.seq ++ seqTail) ++ "\n" ++
    (if isQ then "+\n" ++ nulTerminated (r.qual ++ qualTail) ++ "\n" else "")

private def seqRecord (cfg : SeqConfig) (r : Rec) : String := Id.run do
  let f := compact r cfg.strip
  let bs := masked cfg r.name f
  let q := if cfg.noQual then [] else match cfg.fake with
    | some ch => List.replicate bs.length ch
    | none => f.quality
  let qt := if cfg.fake.isSome || cfg.noQual then "" else f.qualTail
  let forward : Rec := {
    name := r.name
    comment := if cfg.noComment then "" else r.comment
    seq := String.ofList bs
    qual := String.ofList q
  }
  let pre := if cfg.both then emit {forward with name := r.name ++ "+"} cfg.width f.seqTail qt else ""
  let rc := cfg.reverseOnly || cfg.both
  let seq := if rc then revcomp forward.seq else forward.seq
  if cfg.noAmbig && !seq.toList.all (fun c => "ACGTacgt".contains c) then return pre
  let qs := if rc then q.reverse else q
  let qs := if cfg.qDelta == 0 then qs else qs.map fun c =>
    Char.ofNat (((c.toNat + cfg.qDelta : Int) % 256).toNat)
  let final := {forward with
    name := if cfg.both then r.name ++ "-" else r.name
    seq := seq
    qual := String.ofList qs
  }
  return pre ++ emit final cfg.width f.seqTail qt

private def seq (o : Opts) (fs : Inputs) : Result := Id.run do
  if fs.tty && o.pos.isEmpty then
    return failure (((usage "seq").replace "2^32-1 [0]" ("2^32-1 [" ++ toString (signedArg o 'l' "0") ++ "]")).replace "base quality [33]" ("base quality [" ++ toString (signedArg o 'Q' "33") ++ "]"))
  let some input := fs.get o.path | return openFail "seq"
  let stdinMask := o.flags.any (fun e => e.1 == 'M' && e.2 == "-")
  let rs := records (if o.path == "-" && stdinMask then "" else input)
  let cfg := readSeqConfig o fs
  let mut rng := initStream o
  let mut i := 0
  let mut out := ""
  for r in rs do
    i := i + 1
    if r.seq.length < cfg.minLen then continue
    if cfg.prob < 1 then
      let (p, next) := draw rng
      rng := next
      if p >= cfg.prob then continue
    if (cfg.oddOnly && i % 2 == 0) || (cfg.evenOnly && i % 2 == 1) then continue
    out := out ++ seqRecord cfg r
  return {out := out}

def run (cmd : String) (o : Opts) (fs : Inputs) : Result :=
  match cmd with
  | "seq" => seq o fs
  | "sample" => sample o fs
  | _ => usageFail cmd

end Stk.Transform
