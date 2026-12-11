import Bed.Types
import Std.Data.HashMap.Basic
namespace Bed.Pair
open Bed.Types

/-- Internal coordinates are half-open, including for GFF and VCF. -/
private structure Span where
  lo : Int
  hi : Int
  deriving Inhabited

private def Span.length (s : Span) := (s.hi - s.lo).toNat
private def Span.meets (s t : Span) : Bool := s.lo < t.hi && t.lo < s.hi
private def Span.clip (s t : Span) : Span := ⟨max s.lo t.lo, min s.hi t.hi⟩
private def Span.hull (s t : Span) : Span := ⟨min s.lo t.lo, max s.hi t.hi⟩
private def spanIntersections (ss ts : List Span) : List Span :=
  ss.flatMap fun s => ts.filterMap fun t =>
    let u := s.clip t
    if u.lo < u.hi then some u else none

private structure Ratio where
  num : Nat
  den : Nat
  deriving Inhabited

private def roundRatio (n d : Nat) : Nat :=
  let q := n / d
  let r := (n % d) * 2
  if r > d || (r == d && q % 2 == 1) then q+1 else q

/-- Round a nonnegative rational to binary32 precision without a host float parser. -/
private def singleRatio (p : Ratio) : Ratio := Id.run do
  if p.num == 0 || p.den == 0 then return ⟨0, 1⟩
  let e : Int := (p.num.log2 : Int) - p.den.log2
  let below := if e < 0 then (p.num <<< (-e).toNat) < p.den
    else p.num < (p.den <<< e.toNat)
  let step := max (-126 : Int) (if below then e-1 else e) - 23
  if step < 0 then
    let den := 2 ^ (-step).toNat
    return ⟨roundRatio (p.num * den) p.den, den⟩
  else
    let mul := 2 ^ step.toNat
    return ⟨mul * roundRatio p.num (p.den * mul), 1⟩

private def parseRatio (s : String) : Option Ratio := do
  let pieces := s.toLower.splitOn "e"
  let (digits, pow) ← match pieces with
    | [m] => some (m, (0 : Int))
    | [m, e] => (fun exp => (m, exp)) <$> (e.dropPrefix "+").toString.toInt?
    | _ => none
  let parts := ((digits.dropPrefix "+").toString).splitOn "."
  let (n, d) ← match parts with
    | [m] => (fun v => (v, 1)) <$> m.toNat?
    | [m, f] => (fun v => (v, 10 ^ f.length)) <$> (m ++ f).toNat?
    | _ => none
  if pow > 400 then return ⟨if n == 0 then 0 else 2, 1⟩
  if pow < -400 then return ⟨0, 1⟩
  return singleRatio (if pow ≥ 0 then ⟨n * 10 ^ pow.toNat, d⟩ else ⟨n, d * 10 ^ (-pow).toNat⟩)

private def defaultRatio : Ratio := singleRatio ⟨1, 1000000000⟩

/-- C float interval fractions first convert each integer operand to binary32. -/
private def lengthRatio (n d : Nat) : Ratio :=
  if n ≤ 16777216 && d ≤ 16777216 then singleRatio ⟨n, d⟩ else
    let x := singleRatio ⟨n, 1⟩
    let y := singleRatio ⟨d, 1⟩
    singleRatio ⟨x.num * y.den, x.den * y.num⟩

private def atLeast (want : Ratio) (covered size : Nat) : Bool :=
  if size == 0 then false else
  let r := lengthRatio covered size
  r.num * want.den ≥ want.num * r.den

private def fixed7 (num den : Nat) : String :=
  let r := lengthRatio num den
  let x := roundRatio (r.num * 10000000) r.den
  let f := toString (x % 10000000)
  toString (x / 10000000) ++ "." ++ String.ofList (List.replicate (7 - f.length) '0') ++ f

private structure DepthRun where
  span : Span
  depth : Nat

/-- Sweep only the endpoints. Non-per-base modes use space independent of span length. -/
private def depthRuns (domain : Span) (parts : List Span) : List DepthRun := Id.run do
  let points : List (Int × Int) := (domain.hi, 0) :: parts.flatMap (fun p =>
    [(p.lo, 1), (p.hi, -1)])
  let mut prev := domain.lo
  let mut depth : Int := 0
  let mut runs := []
  for (pos, delta) in points.mergeSort (fun x y => x.1 ≤ y.1) do
    if prev < pos then runs := ⟨⟨prev, pos⟩, depth.toNat⟩ :: runs
    prev := pos
    depth := depth + delta
  return runs.reverse

private abbrev Histogram := Std.HashMap Nat Nat

private def histogram (runs : List DepthRun) (seed : Histogram := {}) : Histogram :=
  runs.foldl (fun m r => m.insert r.depth (m.getD r.depth 0 + r.span.length)) seed

private def printHisto (label : String) (h : Histogram) (total : Nat) : List String :=
  (h.toList.mergeSort (fun x y => x.1 ≤ y.1)).map fun (depth, bases) =>
    String.intercalate "\t" [label, toString depth, toString bases, toString total, fixed7 bases total]


/-- Coordinates on disk are kept alongside the search span. A zero-width BED
    insertion is queried against the bases immediately before and after it. -/
private def searchSpan (r : Rec) : Span :=
  if r.start == r.stop then ⟨r.start - 1, r.stop + 1⟩ else ⟨r.start, r.stop⟩

private def listInts (s : String) : List Int :=
  (s.splitOn ",").filterMap String.toInt?

private def blocks (r : Rec) (s : Span) : List Span :=
  if r.kind != "bed" || r.fields.length < 12 then [s] else
  match (atS r.fields 9).toNat? with
  | none => [s]
  | some n =>
    let sizes := listInts (atS r.fields 10)
    let starts := listInts (atS r.fields 11)
    if starts.length < n || sizes.length < n then [s] else
      ((starts.zip sizes).take n).filterMap fun (off, len) =>
        if len ≤ 0 then none else some ⟨r.start + off, r.start + off + len⟩

private structure Feature where
  row : Rec
  span : Span
  parts : List Span
  size : Nat
  deriving Inhabited

private def makeFeature (split : Bool) (r : Rec) : Feature :=
  let s := searchSpan r
  let ps := if split then blocks r s else [s]
  ⟨r, s, ps, ps.foldl (fun n p => n + p.length) 0⟩

private structure Source where
  path : String
  header : List String
  rows : List Rec
  kind : String
  fields : Nat
  error : Option String := none
  deriving Inhabited

private def parseVcf := vcfLine

private def parseGff (line : String) : Option Rec := do
  let f := line.splitOn "\t"
  let chrom ← f[0]?
  let lo ← (atS f 3).toInt?
  let hi ← (atS f 4).toInt?
  if f.length < 8 then none else return ⟨chrom, lo-1, hi, f, "gff"⟩

private def parseBed (line : String) : Option Rec := do
  let f := line.splitOn "\t"
  let chrom ← f[0]?
  let lo ← (atS f 1).toInt?
  let hi ← (atS f 2).toInt?
  return ⟨chrom, lo, hi, f, "bed"⟩

private def fieldHeader (s : String) : Bool :=
  let f := s.toLower.splitOn "\t"
  ["chrom", "chromosome", "chr"].contains (atS f 0) && ["start", "chromstart"].contains (atS f 1)

private def typeError (path : String) : String :=
  "Error: unable to open file or unable to determine types for file " ++ path ++ "\n\n" ++
  "- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n" ++
  "- Also ensure that your file has integer chromosome coordinates in the \n" ++
  "  expected columns (e.g., cols 2 and 3 for BED).\n"

private def source (path raw : String) : Source := Id.run do
  let allLines := cleanLines raw
  let head := allLines.takeWhile (fun s => headerLine s || fieldHeader s)
  let ls := (allLines.drop head.length).filter (!headerLine ·)
  let first := ls.head?.bind parseRec
  let name := path.toLower
  let vcfHeader := head.any (fun h => h.startsWith "#CHROM\t" || h.startsWith "##fileformat=VCF")
  let gffHeader := head.any (fun h => h.startsWith "##gff-version")
  let fields0 := (ls.headD "").splitOn "\t"
  let isVcf := vcfHeader || ((name.endsWith ".vcf" || name.endsWith ".vcf.gz") && fields0.length ≥ 8)
  let isGff := gffHeader || ((name.endsWith ".gff" || name.endsWith ".gtf" || name.endsWith ".gff3") &&
      fields0.length ≥ 8 && (atS fields0 3).toInt?.isSome && (atS fields0 4).toInt?.isSome)
  let kind := if isVcf then "vcf" else if isGff then "gff" else (first.map (·.kind)).getD "bed"
  let parse := if kind == "gff" then parseGff else if kind == "vcf" then parseVcf else parseBed
  let n := if ls.isEmpty then (if kind == "vcf" then 8 else if kind == "gff" then 9 else 3) else fields0.length
  let mut rows := #[]
  let mut error := none
  let mut i := head.length
  for l in ls do
    i := i+1
    let some r := parse l | error := some (typeError path); break
    if r.fields.length != n then
      error := some ("Error: line number " ++ toString i ++ " of file " ++ path ++ " has " ++
        toString r.fields.length ++ " fields, but " ++ toString n ++ " were expected.\n")
      break
    if r.start < 0 || r.stop < r.start then
      error := some ("Error: Invalid record in file " ++ path ++ ". Record is \n" ++ r.text ++ "\n")
      break
    rows := rows.push r
  return ⟨path, head, rows.toList, kind, n, error⟩

private structure Policy where
  split : Bool
  same : Bool
  opposite : Bool
  fracA : Ratio
  fracB : Ratio
  eitherFrac : Bool

private def readPolicy (c : Ctx) : Policy :=
  let a := ((parseRatio (c.val "-f")).getD defaultRatio)
  let b := if c.has "-r" then a else (parseRatio (c.val "-F")).getD defaultRatio
  let fracA := if c.cmd == "subtract" && c.has "-N" then ⟨0, 1⟩ else a
  ⟨c.has "-split", c.has "-s", c.has "-S", fracA, b, c.has "-e"⟩

private def strandOf (r : Rec) : String :=
  if r.kind == "vcf" then "." else r.strand

private def nameOf (r : Rec) : String :=
  if r.kind == "vcf" then atS r.fields 2 else r.name

private def strandOK (same opposite : Bool) (a b : Rec) : Bool :=
  if !same && !opposite then true else
  let x := strandOf a
  let y := strandOf b
  (x == "+" || x == "-") && (y == "+" || y == "-") &&
    (if same then x == y else x != y)

/-- Bin order is visible in unsorted-mode reports. Retain a separate file and
    row ordinal, so sorting by coordinates never loses ties or duplicates. -/
private def binKey (s : Span) : Nat × Nat := Id.run do
  let mut lo := s.lo.toNat >>> 14
  let mut hi := (s.hi - 1).toNat >>> 14
  for level in [:7] do
    if lo == hi then return (level, lo)
    lo := lo >>> 3
    hi := hi >>> 3
  return (7, 0)

private structure DBRow where
  feat : Feature
  file : Nat
  ord : Nat
  bin : Nat × Nat
  deriving Inhabited

private inductive IntervalTree where
  | empty
  | tip (span : Span) (entries : List DBRow)
  | fork (span : Span) (left right : IntervalTree)
  deriving Inhabited

private def treeSpan : IntervalTree → Span
  | .empty => ⟨0, 0⟩
  | .tip s _ | .fork s _ _ => s

private def bucket (xs : List DBRow) : IntervalTree :=
  match xs with
  | [] => .empty
  | h :: rest => .tip (rest.foldl (fun s b => s.hull b.feat.span) h.feat.span) xs

private def buildTree : Nat → List DBRow → IntervalTree
  | 0, xs => bucket xs
  | fuel+1, xs =>
    let n := xs.length
    if n ≤ 8 then bucket xs else
      let l := buildTree fuel (xs.take (n / 2))
      let r := buildTree fuel (xs.drop (n / 2))
      .fork ((treeSpan l).hull (treeSpan r)) l r

private def queryTree (q : Span) : IntervalTree → List DBRow → List DBRow
  | .empty, acc => acc
  | .tip s bs, acc =>
    if s.meets q then bs.foldl (fun xs b => if b.feat.span.meets q then b :: xs else xs) acc else acc
  | .fork s l r, acc => if s.meets q then queryTree q l (queryTree q r acc) else acc

private structure ChromData where
  tree : IntervalTree
  starts : Array DBRow
  ends : Array DBRow
  deriving Inhabited

private abbrev Index := Std.HashMap String ChromData

private def indexDB (files : List Source) (split : Bool) (nearest : Bool) (offset : Nat := 0) : Index := Id.run do
  let mut groups : Std.HashMap String (List DBRow) := {}
  for (file, fid) in files.zipIdx do
    for (r, ord) in file.rows.zipIdx do
      let f := makeFeature split r
      let b : DBRow := ⟨f, fid+offset, ord, binKey f.span⟩
      groups := groups.insert r.chrom (b :: groups.getD r.chrom [])
  let mut idx : Index := {}
  for (chr, rs) in groups.toList do
    let ordered := rs.reverse
    let byStart := ordered.mergeSort (fun x y => x.feat.span.lo ≤ y.feat.span.lo)
    let ends := if nearest then (ordered.mergeSort (fun x y => x.feat.span.hi ≤ y.feat.span.hi)).toArray else #[]
    let tree := buildTree (byStart.length.log2+1) byStart
    idx := idx.insert chr ⟨tree, if nearest then byStart.toArray else #[], ends⟩
  return idx

private structure Hit where
  b : DBRow
  clips : List Span
  amount : Nat

private def qualify (p : Policy) (a : Feature) (br : DBRow) : Option Hit := do
  let b := br.feat
  if !a.span.meets b.span || !strandOK p.same p.opposite a.row b.row then none else
    let clips := if p.split then spanIntersections a.parts b.parts else [a.span.clip b.span]
    let n := clips.foldl (fun v s => v + s.length) 0
    if n == 0 then none else
      let aa := atLeast p.fracA n a.size
      let bb := atLeast p.fracB n b.size
      if (if p.eitherFrac then aa || bb else aa && bb) then some ⟨br, clips, n⟩ else none

private def fileOrder (x y : DBRow) : Bool :=
  x.file < y.file || (x.file == y.file && x.ord ≤ y.ord)

private def startOrder (x y : DBRow) : Bool :=
  let s := x.feat.span
  let t := y.feat.span
  s.lo < t.lo || (s.lo == t.lo && (s.hi < t.hi || (s.hi == t.hi && fileOrder x y)))

private def binOrder (x y : DBRow) : Bool :=
  x.bin.1 < y.bin.1 || (x.bin.1 == y.bin.1 && (x.bin.2 < y.bin.2 ||
    (x.bin.2 == y.bin.2 && fileOrder x y)))

private def orderB (c : Ctx) (x y : DBRow) : Bool :=
  if c.has "-sortout" then startOrder x y
  else if c.has "-sorted" then fileOrder x y else binOrder x y

private structure PairCtx where
  c : Ctx
  aSource : Source
  files : List Source
  idx : Index
  p : Policy
  ids : List String
  nullB : String

private def nullText (file : Source) : String :=
  let defaultFields : List String :=
    if file.kind == "gff" then [".", ".", ".", "-1", "-1", ".", ".", ".", "."]
    else if file.kind == "vcf" then [".", "-1", ".", ".", ".", ".", ".", "."]
    else [".", "-1", "-1", ".", "-1", "."]
  tab <| (List.range file.fields).map fun i => atS defaultFields i "."

private def allVals (c : Ctx) (flag : String) : List String := Id.run do
  if c.args.count flag ≤ 1 then return c.vals flag
  let mut taking := false
  let mut acc := #[]
  for s in c.args do
    if s == flag then taking := true
    else if s.startsWith "-" && s != "-" then taking := false
    else if taking then acc := acc.push s
  return acc.toList

private def makePairCtx (c : Ctx) : PairCtx :=
  let ap := c.val "-a" (c.val "-abam" "stdin")
  let src := source ap (c.file ap)
  let paths := allVals c "-b"
  let files := paths.map fun f => source f (c.file f)
  let nullFile := files.foldl (fun a b => if b.fields > a.fields then b else a)
    (files.headD {path := "", header := [], rows := [], kind := "bed", fields := 3})
  let ids := if c.has "-names" then allVals c "-names"
    else if c.has "-filenames" then paths else paths.zipIdx.map (fun (_, i) => toString (i+1))
  let p := readPolicy c
  let nearest := c.cmd == "closest"
  let sep := nearest && files.length > 1 && c.val "-mdb" "each" == "each"
  let idx := if sep then {} else indexDB files p.split nearest
  ⟨c, src, files, idx, p, ids, nullText nullFile⟩

private def PairCtx.hits (x : PairCtx) (a : Feature) : List Hit :=
  let d := x.idx.getD a.row.chrom default
  let candidates := queryTree a.span d.tree []
  let hits := if !x.p.split then candidates.filterMap (qualify x.p a) else Id.run do
    let eligible := candidates.filter (fun b => strandOK x.p.same x.p.opposite a.row b.feat.row)
    let hits := eligible.filterMap (qualify {x.p with fracA := ⟨0,1⟩, fracB := ⟨0,1⟩} a)
    if hits.isEmpty || x.c.cmd == "coverage" then return hits
    let n := blockMeasure (hits.flatMap fun h => h.clips.map (fun s => (s.lo,s.hi)))
    let total := eligible.foldl (fun k b => k + b.feat.size) 0
    return if atLeast x.p.fracA n a.size && atLeast x.p.fracB n total then hits else []
  hits.mergeSort (fun h k => orderB x.c h.b k.b)

private def PairCtx.idPrefix (x : PairCtx) (i : Nat) : String :=
  if x.files.length ≤ 1 then "" else atS x.ids i (toString (i+1)) ++ "\t"

private def PairCtx.bText (x : PairCtx) (b : DBRow) : String :=
  let isAlign := x.files[b.file]?.any (fun f => x.c.alignmentFile f.path)
  x.idPrefix b.file ++ (if isAlign then tab (b.feat.row.fields.take 6) else b.feat.row.text)

private def PairCtx.nullText (x : PairCtx) : String :=
  (if x.files.length > 1 then ".\t" else "") ++ x.nullB

private def PairCtx.header (x : PairCtx) : List String :=
  if x.c.has "-header" then x.aSource.header else []

private def clippedText (r : Rec) (s : Span) : String :=
  if r.kind == "vcf" || r.start == r.stop then r.text else (r.coords s.lo s.hi).text

private def intersectOne (x : PairCtx) (a : Feature) : List String := Id.run do
  let c := x.c
  let hits := x.hits a
  let key := a.row.text
  if c.has "-u" then return if hits.isEmpty then [] else [key]
  if c.has "-v" then return if hits.isEmpty then [key] else []
  if c.has "-c" then return [key ++ "\t" ++ toString hits.length]
  if c.has "-C" then
    return x.files.zipIdx.map fun (_, idx) =>
      key ++ "\t" ++ x.idPrefix idx ++ toString (hits.countP (·.b.file == idx))
  if hits.isEmpty && (c.has "-loj" || c.has "-wao") then
    return [key ++ "\t" ++ x.nullText ++ (if c.has "-wao" then "\t0" else "")]
  let writeLen := c.has "-wo" || c.has "-wao"
  return hits.map fun h =>
    let original := writeLen || c.has "-wa" || c.has "-loj"
    let r := h.b.feat.row
    let shown : Span := ⟨max a.row.start r.start, min a.row.stop r.stop⟩
    let keyText := if original then key else clippedText a.row shown
    keyText ++ (if writeLen || c.has "-wb" || c.has "-loj" then "\t" ++ x.bText h.b else "") ++
      (if writeLen then "\t" ++ toString (if x.p.split then h.amount else shown.length) else "")

private def intersect (x : PairCtx) : Res :=
  ok <| lines <| x.header ++ (x.aSource.rows.flatMap fun r => intersectOne x (makeFeature x.p.split r))


/-- Subtraction removes the union of the qualifying *outer* spans, even if
    BED12 blocks were used to decide which pairs qualify. -/
private def subtractOne (x : PairCtx) (a : Feature) : List String := Id.run do
  let hits := x.hits a
  let render := fun (span : Span) (intact : Bool) =>
    let wo := x.c.has "-wo" || x.c.has "-wao"
    let wb := x.c.has "-wb" || x.c.has "-loj"
    let fragment := clippedText a.row span
    let lhs := if wo || x.c.has "-wa" then a.row.text else fragment
    let rhs := if intact then a.row.text else
      tab ([a.row.chrom,toString span.lo,toString span.hi] ++ List.replicate (a.row.fields.length-3) "")
    lhs ++ (if wo || wb then "\t" ++ rhs else "") ++ (if wo then "\t" ++ toString span.length else "")
  if hits.isEmpty then return [render a.span true]
  if x.c.has "-A" then return []
  let parts := hits.map fun h => a.span.clip h.b.feat.span
  let gaps := (depthRuns a.span parts).filter (·.depth == 0)
  if x.c.has "-N" then
    let want := (parseRatio (x.c.val "-f")).getD defaultRatio
    let left := gaps.foldl (fun k r => k + r.span.length) 0
    let r := lengthRatio (a.span.length - left) a.span.length
    return if r.num * want.den > want.num * r.den then [] else [render a.span true]
  return gaps.map fun s => render s.span false

private def subtract (x : PairCtx) : Res :=
  ok <| lines <| x.header ++ (x.aSource.rows.flatMap fun r => subtractOne x (makeFeature x.p.split r))

private def coverage (x : PairCtx) : Res := Id.run do
  let mut out := x.header.toArray
  let mut globalHist : Histogram := {}
  let mut globalSize := 0
  for rec in x.aSource.rows do
    let a := makeFeature x.p.split rec
    let hits := x.hits a
    let pieces := hits.flatMap (·.clips)
    let count := pieces.length
    let n := a.span.length
    let key := rec.text
    if x.c.has "-counts" then
      out := out.push (tab [key, toString count])
    else
      let runs := depthRuns a.span pieces
      if x.c.has "-hist" then
        out := (printHisto key (histogram runs) n).foldl Array.push out
        globalHist := histogram runs globalHist
        globalSize := globalSize + n
      else if x.c.has "-d" then
        for run in runs do
          let start := (run.span.lo - a.span.lo).toNat + 1
          let d := toString run.depth
          for i in [:run.span.length] do
            out := out.push (tab [key, toString (start+i), d])
      else if x.c.has "-mean" then
        let total := runs.foldl (fun k run => k + run.span.length * run.depth) 0
        out := out.push (tab [key, fixed7 total n])
      else
        let covered := runs.foldl (fun k run => if run.depth == 0 then k else k + run.span.length) 0
        out := out.push (tab [key, toString count, toString covered, toString n, fixed7 covered n])
  if x.c.has "-hist" then
    out := (printHisto "all" globalHist globalSize).foldl Array.push out
  return ok (lines out.toList)

private def window (x : PairCtx) : Res := Id.run do
  let c := x.c
  let w := int (c.val "-w" "1000")
  let l := int (c.val "-l") w
  let r := int (c.val "-r") w
  let mut out := x.header.toArray
  for a in x.aSource.rows do
    let rev := c.has "-sw" && strandOf a == "-"
    let s := searchSpan a
    let expanded : Span := ⟨max 0 (s.lo - (if rev then r else l)), s.hi + (if rev then l else r)⟩
    let d := x.idx.getD a.chrom default
    let bs := ((queryTree expanded d.tree []).filter (fun b =>
      strandOK (c.has "-sm") (c.has "-Sm") a b.feat.row)).mergeSort (orderB c)
    if c.has "-u" then
      if !bs.isEmpty then out := out.push a.text
    else if c.has "-v" then
      if bs.isEmpty then out := out.push a.text
    else if c.has "-c" then
      out := out.push (tab [a.text, toString bs.length])
    else
      out := bs.foldl (fun arr b => arr.push (tab [a.text, x.bText b])) out
  return ok (lines out.toList)


private structure NearOpts where
  k : Nat
  tie : String
  orient : String
  ignoreOver : Bool
  ignoreUp : Bool
  ignoreDown : Bool
  forceUp : Bool
  forceDown : Bool
  diffName : Bool

private def nearOpts (c : Ctx) : NearOpts :=
  ⟨num (c.val "-k") 1, c.val "-t" "all", c.val "-D" "ref",
   c.has "-io", c.has "-iu", c.has "-id", c.has "-fu", c.has "-fd", c.has "-N"⟩

private structure Neighbor where
  b : DBRow
  dist : Int
  deriving Inhabited

private def signedDist (orient : String) (a b : Rec) (left : Bool) (m : Int) : Int :=
  let up :=
    if orient == "a" then (if strandOf a == "-" then !left else left)
    else if orient == "b" then (if strandOf b == "-" then left else !left)
    else left
  if up then -m else m

/-- Find the first array index not satisfying a monotone predicate. -/
private def boundaryIndex (bs : Array DBRow) (before : DBRow → Bool) : Nat :=
  let rec loop : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel+1, lo, hi =>
      if hi ≤ lo then lo else
        let mid := (lo + hi) / 2
        if before (bs[mid]?.getD default) then loop fuel (mid+1) hi else loop fuel lo mid
  loop (bs.size.log2+2) 0 bs.size

private def forced (o : NearOpts) (dist : Int) : Bool :=
  (o.forceUp && dist < 0) || (o.forceDown && dist > 0)

private def sideAllowed (o : NearOpts) (priority : Bool) (dist : Int) : Bool :=
  !(o.ignoreUp && dist < 0) && !(o.ignoreDown && dist > 0) && forced o dist == priority

/-- Look outwards from each boundary, in increasing gap order. At most k
    distinct eligible distances per side are needed; keep the entire last tie. -/
private def sideNeighbors (p : Policy) (o : NearOpts) (a : Feature) (d : ChromData)
    (left priority : Bool) : List Neighbor := Id.run do
  if o.orient != "b" && !sideAllowed o priority (signedDist o.orient a.row a.row left 1) then return []
  let bs := if left then d.ends else d.starts
  let cut := boundaryIndex bs (if left then fun b => b.feat.span.hi ≤ a.span.lo
    else fun b => b.feat.span.lo < a.span.hi)
  let count := if left then cut else bs.size - cut
  let mut last : Int := -1
  let mut tiers := 0
  let mut ans := []
  for j in [:count] do
    let b := bs[if left then cut-(j+1) else cut+j]?.getD default
    let m := if left then a.span.lo - b.feat.span.hi + 1 else b.feat.span.lo - a.span.hi + 1
    if tiers ≥ o.k && m != last then break
    let ds := signedDist o.orient a.row b.feat.row left m
    if sideAllowed o priority ds && strandOK p.same p.opposite a.row b.feat.row &&
        (!o.diffName || nameOf a.row != nameOf b.feat.row) then
      if m != last then
        last := m
        tiers := tiers + 1
      ans := ⟨b, ds⟩ :: ans
  return ans

private def nearOrder (o : NearOpts) (x y : Neighbor) : Bool :=
  let fx := forced o x.dist
  let fy := forced o y.dist
  if fx != fy then fx else
  if x.dist.natAbs != y.dist.natAbs then x.dist.natAbs < y.dist.natAbs else
    if o.tie == "last" then fileOrder y.b x.b else fileOrder x.b y.b

private def chooseK (o : NearOpts) (ns : List Neighbor) : List Neighbor := Id.run do
  let mut chosen := #[]
  let mut prev : Option (Bool × Nat) := none
  for n in ns.mergeSort (nearOrder o) do
    let tier := (forced o n.dist, n.dist.natAbs)
    if prev != some tier then
      if chosen.size ≥ o.k then break
      prev := some tier
    else if o.tie != "all" then continue
    chosen := chosen.push n
  return chosen.toList

private def nearest (p : Policy) (o : NearOpts) (a : Feature) (d : ChromData) : List Neighbor := Id.run do
  let mut ans := []
  if o.forceUp || o.forceDown then
    ans := chooseK o (sideNeighbors p o a d true true ++ sideNeighbors p o a d false true)
    if ans.length ≥ o.k then return ans
  if !o.ignoreOver then
    let overlaps := (queryTree a.span d.tree []).filterMap fun b =>
      if (!o.diffName || nameOf a.row != nameOf b.feat.row) &&
         (if p.split then strandOK p.same p.opposite a.row b.feat.row else (qualify p a b).isSome)
      then some (Neighbor.mk b 0) else none
    ans := chooseK o (ans ++ overlaps)
    if ans.length ≥ o.k then return ans
  return chooseK o (ans ++ sideNeighbors p o a d true false ++ sideNeighbors p o a d false false)

private def closest (x : PairCtx) : Res := Id.run do
  let c := x.c
  let o := nearOpts c
  let indexes := if x.files.length > 1 && c.val "-mdb" "each" == "each" then
      x.files.zipIdx.map fun (f, i) => indexDB [f] x.p.split true i
    else [x.idx]
  let distanceCol := c.has "-d" || c.has "-D"
  let mut out := x.header.toArray
  let mut errs := #[]
  for r in x.aSource.rows do
    let a := makeFeature x.p.split r
    let mut found := 0
    for db in indexes do
      let chosen := nearest x.p o a (db.getD r.chrom default)
      found := found + chosen.length
      let chosen := if c.val "-mdb" == "all" && o.tie == "all" then
          chosen.mergeSort fun x y => if x.dist.natAbs != y.dist.natAbs then x.dist.natAbs < y.dist.natAbs else startOrder x.b y.b
        else chosen
      for n in chosen do
        let suffix := if !distanceCol then "" else
          "\t" ++ (if c.has "-D" then toString n.dist else toString n.dist.natAbs)
        out := out.push (r.text ++ "\t" ++ x.bText n.b ++ suffix)
    if found == 0 then
      out := out.push (r.text ++ "\t" ++ x.nullText ++ (if distanceCol then "\t-1" else ""))
    if o.k > 1 && found > 0 && found < o.k then
      errs := errs.push ("Warning: Fewer hits (" ++ toString found ++ ") found on " ++ r.chrom ++
        " than requested (" ++ toString o.k ++ "). It is likely that there are fewer total records on that chromosome than requested.")
  return {out := lines out.toList, err := lines errs.toList}


private def usageError (s : String) : Res := {code := 2, err := "***** ERROR: " ++ s ++ " *****\n"}

private def validFraction (c : Ctx) (flag : String) : Bool :=
  !c.has flag || (parseRatio (c.val flag)).any (fun r => r.num > 0 && r.num ≤ r.den)

private def unknownFlag (c : Ctx) : Option String := Id.run do
  let common := ["-a","-abam","-b","-s","-S","-f","-F","-r","-e","-split","-g","-nonamecheck",
    "-sorted","-names","-filenames","-sortout","-bed","-header","-nobuf","-iobuf","-ubam","-h","--help"]
  let report := ["-wa","-wb","-loj","-wo","-wao","-u","-v","-c","-C"]
  let known := match c.cmd with
    | "subtract" => ["-A","-N"] ++ common ++ report
    | "closest" => ["-d","-D","-io","-iu","-id","-fu","-fd","-t","-k","-mdb","-N"] ++ common ++ report
    | "coverage" => ["-counts","-d","-mean","-hist"] ++ common ++ report
    | "window" => ["-a","-abam","-b","-w","-l","-r","-sw","-sm","-Sm","-u","-v","-c","-bed","-header","-ubam","-h","--help"]
    | _ => common ++ report
  let scalar := ["-a","-abam","-b","-f","-F","-g","-names","-iobuf","-k","-t","-mdb","-D","-l","-w"]
  let mut consuming := false
  for s in c.args do
    if consuming then consuming := false
    else if s.startsWith "-" && s != "-" then
      if !known.contains s then return some s
      consuming := scalar.contains s || (s == "-r" && c.cmd == "window")
  return none

private def flagError (c : Ctx) : Option Res := Id.run do
  let err := fun s => some (usageError s)
  if let some k := unknownFlag c then return err ("Unrecognized parameter: " ++ k)
  if c.cmd == "window" then
    if c.has "-w" && (c.has "-l" || c.has "-r") then return err "Cannot combine -w with -l or -r."
    if c.has "-l" != c.has "-r" then return err "Both -l and -r must be specified."
    if c.has "-sm" && c.has "-Sm" then return err "Can't have both -sm and -Sm."
  else
    if c.has "-u" && c.has "-v" then return err "request either -u for anyHit OR -v for noHit, not both."
    if c.has "-c" && c.has "-u" then return err "request either -c for writeCount OR -u for anyHit, not both."
    if c.has "-c" && (c.has "-wo" || c.has "-wao") then return err "request either -c for writeCount OR -wo for writeOverlap, not both."
    if c.has "-c" && c.has "-wb" then return err "request either -c for writeCount OR -wb for writeB, not both."
    if (c.has "-wo" || c.has "-wao") && c.has "-wa" then return err "request either -wa for writeA OR -wo for writeOverlap, not both."
    if (c.has "-wo" || c.has "-wao") && c.has "-wb" then return err "request either -wb for writeB OR -wo for writeOverlap, not both."
    if c.has "-s" && c.has "-S" then return err "request either -s for sameStrand OR -S for diffStrand, not both."
    if !validFraction c "-f" then return err "-f must be in the range (0.0, 1.0]."
    if !validFraction c "-F" then return err "-F must be in the range (0.0, 1.0]."
    if c.has "-r" && c.has "-F" then return err "-r must be used solely with -f."
    if c.has "-e" && c.has "-F" && !c.has "-f" then return err "-e must be used with -f."
    if c.has "-names" && (allVals c "-names").length != (allVals c "-b").length then
      return err "Number of database files does not match number of names."
    if c.cmd == "coverage" && (["-counts","-d","-mean","-hist"].countP c.has) > 1 then
      return err "-counts, -d, -mean, and -hist are all mutually exclusive options."
    if c.cmd == "closest" then
      if !(["ref","a","b"].contains (c.val "-D" "ref")) then return err "-D option must be followed by \"ref\", \"a\", or \"b\"."
      if !(["first","last","all"].contains (c.val "-t" "all")) then return err "-t option must be followed by \"all\", \"first\", or \"last\"."
      if !(["each","all"].contains (c.val "-mdb" "each")) then return err "-mdb option must be followed by \"all\" or \"each\"."
      if num (c.val "-k" "1") == 0 then return err "-k option must be followed by a positive integer."

      if c.has "-iu" && c.has "-fu" then return err "-iu and -fu cannot be used together."
      if c.has "-id" && c.has "-fd" then return err "-id and -fd cannot be used together."
      if !c.has "-D" then
        for opt in ["-iu","-id","-fu","-fd"] do
          if c.has opt then return err (opt ++ " requires -D.")
  return none

private abbrev ChrRanks := Std.HashMap String Nat

private def checkSorted (f : Source) (genomeFile : String) (ranks : ChrRanks) : Option String := Id.run do
  let mut prev : Option Rec := none
  let mut seen : ChrRanks := {}
  for r in f.rows do
    if genomeFile != "" && !ranks.contains r.chrom then
      return some ("Error: requested chromosome " ++ r.chrom ++ " does not exist in the genome file " ++ genomeFile ++ ". Exiting.\n")
    if let some old := prev then
      if (old.chrom == r.chrom && old.start > r.start) || (old.chrom != r.chrom && seen.contains r.chrom) then
        return some ("Error: Sorted input specified, but the file " ++ f.path ++ " has the following out of order record\n" ++ r.text ++ "\n")
      if old.chrom != r.chrom && genomeFile != "" && ranks.getD old.chrom 0 > ranks.getD r.chrom 0 then
        return some ("Error: Sorted input specified, but the file " ++ f.path ++
          " has the following record with a different sort order than the genomeFile " ++ genomeFile ++ "\n" ++ r.text ++ "\n")
    seen := seen.insert r.chrom 0
    prev := some r
  return none

private def chrOrder (f : Source) : ChrRanks := Id.run do
  let mut order : ChrRanks := {}
  for r in f.rows do
    if !order.contains r.chrom then order := order.insert r.chrom order.size
  return order

private def checkSharedOrder (ranks : ChrRanks) (f : Source) : Option String := Id.run do
  let mut seen := 0
  for r in f.rows do
    if let some i := ranks[r.chrom]? then
      if i < seen then
        return some ("ERROR: chromosome sort ordering for file " ++ f.path ++ " is inconsistent with other files. Record was:\n" ++ r.text ++ "\n")
      seen := i
  return none

private def fileError (x : PairCtx) : Option Res := Id.run do
  let order := x.c.cmd == "closest" || x.c.has "-sorted"
  let genomeFile := x.c.val "-g"
  let ranks := if !order || genomeFile == "" then ({} : ChrRanks) else
    x.c.genome.zipIdx.foldl (fun (m : ChrRanks) it => m.insert it.1.1 it.2) {}
  for s in x.aSource :: x.files do
    if let some msg := s.error then return some (fail msg)
    if order then
      if let some msg := checkSorted s genomeFile ranks then return some (fail msg)
  if order && genomeFile == "" then
    let aOrder := chrOrder x.aSource
    for s in x.files do
      if let some msg := checkSharedOrder aOrder s then return some (fail msg)
  return none


def run (c : Ctx) : Res := Id.run do
  if let some e := flagError c then return e
  let x := makePairCtx c
  if let some e := fileError x then return e
  return match c.cmd with
  | "intersect" => intersect x
  | "subtract" => subtract x
  | "closest" => closest x
  | "window" => window x
  | "coverage" => coverage x
  | _ => fail ("Unknown pair operation: " ++ c.cmd ++ "\n")

end Bed.Pair



