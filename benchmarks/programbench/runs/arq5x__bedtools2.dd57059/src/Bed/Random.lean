import Bed.Types
import Std.Data.HashMap.Basic
namespace Bed.Random
open Bed.Types

/-- Circular register for MT19937-64. Each draw replaces the oldest word. -/
structure Engine where
  words : Array UInt64
  pos : Nat
  deriving Inhabited

def init (seed : UInt64) : Engine := Id.run do
  let mut xs := #[seed]
  let mut prev := seed
  for i in [1:312] do
    prev := (6364136223846793005 : UInt64) * (prev ^^^ (prev >>> 62)) + i.toUInt64
    xs := xs.push prev
  return ⟨xs, 0⟩

def nextWord (g : Engine) : UInt64 × Engine :=
  let i := g.pos
  let j := if i == 311 then 0 else i+1
  let k := if i < 156 then i+156 else i-156
  let y := (g.words[i]! &&& 0xffffffff80000000) ||| (g.words[j]! &&& 0x7fffffff)
  let a : UInt64 := if y &&& 1 == 0 then 0 else 0xb5026f5aa96619e9
  let x := g.words[k]! ^^^ (y >>> 1) ^^^ a
  let u := x ^^^ ((x >>> 29) &&& 0x5555555555555555)
  let v := u ^^^ ((u <<< 17) &&& 0x71d67fffeda60000)
  let w := v ^^^ ((v <<< 37) &&& 0xfff7eee000000000)
  (w ^^^ (w >>> 43), ⟨g.words.set! i x, j⟩)


private def seeded (c : Ctx) : Engine :=
  init (if c.has "-seed" then (int (c.val "-seed") % 18446744073709551616).toNat.toUInt64 else c.seed.toUInt64)

private def below (bound : Nat) (g : Engine) : Nat × Engine :=
  let (w, g) := nextWord g
  (w.toNat % bound, g)

private def withHelp (s : String) : Res := {err := s, code := 2}

private def arguments (c : Ctx) :=
  if c.args.head? == some c.cmd then c.args.drop 1 else c.args

private def optionErrors (flags values : List String) (modern : Bool) (args : List String) : String :=
  let rec scan (valuePending : Bool) : List String → String
    | [] => ""
    | k :: ks =>
      if valuePending || flags.contains k then scan false ks
      else if values.contains k && !ks.isEmpty then scan true ks
      else (if modern then "\n***** ERROR: " else "\n*****ERROR: ") ++
        "Unrecognized parameter: " ++ k ++ " *****\n" ++ scan false ks
  scan false args

/-- A run in the concatenation of the source intervals. The local base
    coordinate and the physical chromosome limit are kept separately. -/
private structure Segment where
  chrom : String
  base : Nat
  len : Nat
  limit : Nat
  offset : Nat
  strand : String
  deriving Inhabited

private structure Space where
  parts : Array Segment := #[]
  total : Nat := 0
  deriving Inhabited

private def Space.add (s : Space) (chr : String) (base len lim : Nat) (strand := "") : Space :=
  if len == 0 then s else
    ⟨s.parts.push ⟨chr, base, len, lim, s.total, strand⟩, s.total + len⟩

private def genomeSpace (cs : List (String × Int)) : Space :=
  cs.foldl (fun s (chr, n) => s.add chr 0 n.toNat n.toNat) {}

private def Space.project (s : Space) (q : Nat) : Segment := Id.run do
  let mut lo := 0
  let mut hi := s.parts.size
  for _ in [:hi.log2+1] do
    if lo + 1 >= hi then break
    let mid := (lo + hi) / 2
    if s.parts[mid]!.offset <= q then lo := mid else hi := mid
  return s.parts[lo]!

private structure Loc where
  chrom : String
  pos : Nat
  limit : Nat
  strand : String
  deriving Inhabited

private def globalDraw (s : Space) (g : Engine) : Loc × Engine :=
  let (q,g) := below s.total g
  let seg := s.project q
  (⟨seg.chrom, seg.base + (q - seg.offset), seg.limit, seg.strand⟩, g)

private def attempt {α : Type} (f : Engine → Option α × Engine) : Nat → Engine → Option α × Engine
  | 0, g => (none, g)
  | n+1, g =>
    match f g with
    | (some x, g') => (some x, g')
    | (none, g') => attempt f n g'

private def badGenome (c : Ctx) :=
  fail ("Error: The genome file " ++ c.val "-g" ++
    " has no valid entries (are you sure it's a 2-column bedtools genome file). Exiting.\n")

private def missingGenome := "\n*****ERROR: Need -g (genome) file. *****\n"

private def invalidRecord (name line : String) :=
  "Error: Invalid record in file " ++ name ++ ". Record is \n" ++ line ++ "\n"

private def badType (name : String) :=
  "Error: unable to open file or unable to determine types for file " ++ name ++
  "\n\n- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n" ++
  "- Also ensure that your file has integer chromosome coordinates in the \n" ++
  "  expected columns (e.g., cols 2 and 3 for BED).\n"

private def legacyInvalid (name : String) (i : Nat) (r? : Option Rec) : String :=
  let n := toString i
  match r? with
  | none => "It looks as though you have less than 3 columns at line " ++ n ++ " in file " ++
      name ++ ".  Are you sure your files are tab-delimited?\n"
  | some r =>
    "Error: malformed " ++ r.kind.toUpper ++ " entry at line " ++ n ++ ". " ++
      (if r.stop < r.start then "Start was greater than end."
       else "Start Coordinate detected that is < 0.") ++ " Exiting.\n"

/-- VCF header information matters if ID, which is free text, happens to be numeric. -/
private def interval? (line : String) (vcf : Bool) : Option Rec := do
  if !vcf then parseRec line
  else
    let fs := line.splitOn "\t"
    if fs.length < 8 then none else
      let p ← (atS fs 1).toInt?
      let hi := ((atS fs 7).splitOn ";").findSome? fun v =>
        if v.startsWith "END=" then (v.drop 4).toString.toInt? else none
      return ⟨atS fs 0,p-1,hi.getD (p-1 + max 1 (atS fs 3).length),fs,"vcf"⟩

private def isVcfInput (s : String) : Bool :=
  s.startsWith "##fileformat=VCF" || s.startsWith "#CHROM\tPOS\t"

private def randomCmd (c : Ctx) : Res := Id.run do
  let errs := optionErrors [] ["-n","-l","-g","-seed"] false (arguments c) ++
    (if !c.has "-g" then missingGenome else "")
  if errs != "" then return withHelp errs
  let s := genomeSpace c.genome
  if s.total == 0 then return badGenome c
  let n := (int (c.val "-n" "1000000")).toNat
  let w := int (c.val "-l" "100")
  if n == 0 then return ok
  if !s.parts.any (fun t => t.offset < 18446744073709551616 && w <= t.limit) then
    return fail "Error: interval length exceeds the length of every chromosome.\n"
  let draw := fun g =>
    let (l, g') := globalDraw s g
    (if l.pos + w <= l.limit then some l else none, g')
  let mut g := seeded c
  let mut out := ""
  for i in [:n] do
    let r := attempt draw 16 g
    -- The MT cycle is a finite bound for a single-word rejection loop.
    let (l?, g') := if r.1.isSome then r else attempt draw (2^19937) r.2
    let some l := l? | return fail "Error: could not find a valid interval.\n"
    let (bit, g') := below 2 g'
    g := g'
    out := out ++ l.chrom ++ "\t" ++ toString l.pos ++ "\t" ++ toString ((l.pos : Int)+w) ++
      "\t" ++ toString (i+1) ++ "\t" ++ toString w ++ (if bit == 1 then "\t+\n" else "\t-\n")
  return ok out

/-- A streaming reservoir. A caller that decodes binary records can feed the
    same machine payloads of a different type (or just their file offsets). -/
structure Reservoir (α : Type) where
  capacity : Nat
  seen : Nat
  slots : Array α
  engine : Engine

def reservoir (c : Ctx) (capacity : Nat) : Reservoir α :=
  ⟨capacity,0,#[],seeded c⟩

def Reservoir.offer (s : Reservoir α) (v : α) : Reservoir α :=
  let n := s.seen+1
  if s.slots.size < s.capacity then {s with seen := n, slots := s.slots.push v}
  else
    let (j,g) := below n s.engine
    {s with seen := n, slots := if j < s.slots.size then s.slots.set! j v else s.slots, engine := g}

/-- The reservoir never silently under-fills or grows past its requested size. -/
def Reservoir.Sized (s : Reservoir α) : Prop :=
  s.slots.size = min s.seen s.capacity

theorem reservoir_sized (c : Ctx) (k : Nat) : (reservoir (α := α) c k).Sized := by
  simp [Reservoir.Sized, reservoir]

theorem Reservoir.sized_offer {s : Reservoir α} (h : s.Sized) (v : α) : (s.offer v).Sized := by
  unfold Sized at *
  unfold offer
  split
  · simp
    omega
  · generalize below (s.seen + 1) s.engine = draw
    obtain ⟨j,g⟩ := draw
    dsimp only
    split <;> (try simp) <;> omega

/-- Algorithm R: the first k records fill the slots. Each later eligible
    record has one chance to replace a slot. The slots are emitted in order. -/
private def sampleCmd (c : Ctx) : Res := Id.run do
  let errs := optionErrors ["-header","-ubam","-bed","-nobuf","-sorted","-nonamecheck"]
    ["-i","-seed","-n","-s","-g","-iobuf"] true (arguments c)
  if errs != "" then return withHelp errs
  let n := (int (c.val "-n" "1000000")).toNat
  let orient := c.val "-s"
  if c.has "-s" && orient != "forward" && orient != "reverse" then
    return withHelp "\n***** ERROR: -s option must be followed by \"forward\" or \"reverse\". *****\n"
  let textIn := c.input "-i"
  let want := if orient == "forward" then "+" else if orient == "reverse" then "-" else ""
  let name := c.val "-i" "stdin"
  let vcf := isVcfInput textIn
  let mut acc : Reservoir String := reservoir c n
  let mut visited := 0
  let mut cols : Option Nat := none
  let mut last : Option Rec := none
  let mut doneChrom : Std.HashMap String Bool := {}
  for (raw,lineNo) in (textIn.splitOn "\n").zipIdx do
    let line := (raw.dropEndWhile (· == '\r')).toString
    if line == "" || headerLine line then continue
    let some r := interval? line vcf | return fail (if cols.isNone then badType name else invalidRecord name line)
    if r.start < 0 || r.stop < r.start then return fail (invalidRecord name line)
    if cols.any (fun v => r.kind != "gff" && v != r.fields.length) then
      return fail ("Error: line number " ++ toString (lineNo+1) ++
        " of file " ++ name ++ " has " ++ toString r.fields.length ++ " fields, but " ++
        toString (cols.getD 0) ++ " were expected.\n")
    cols := some r.fields.length
    if c.has "-sorted" then
      if let some prev := last then
        if doneChrom.contains r.chrom || (r.chrom == prev.chrom && r.start < prev.start) then
          return fail ("Error: Sorted input specified, but the file " ++ name ++
            " has the following out of order record\n" ++ line ++ "\n")
        if prev.chrom != r.chrom then doneChrom := doneChrom.insert prev.chrom true
      last := some r
    visited := visited + 1
    if want != "" && (r.kind == "vcf" || r.strand != want) then continue
    acc := ({acc with seen := visited-1} : Reservoir String).offer line
  let seen := acc.slots.size
  if n == 0 || seen < n then
    return fail "\n***** ERROR: Input file has fewer records than the requested number of output records. *****\n\n"
  let hdr := if c.has "-header" then lines (headers textIn) else ""
  return ok (hdr ++ lines acc.slots.toList)

private structure Bucket where
  bases : Nat := 0
  count : Nat := 0
  data : String := ""
  deriving Inhabited

private def Bucket.add (b : Bucket) (r : Rec) : Bucket :=
  ⟨b.bases+r.width.toNat, b.count+1, b.data ++ r.text ++ "\n"⟩

private def leastLoaded (bs : Array Bucket) : Nat := Id.run do
  let mut best := 0
  for i in [1:bs.size] do
    if bs[i]!.bases < bs[best]!.bases then best := i
  return best

private def aliasVal (c : Ctx) (short long : String) (d : String := "") : String :=
  c.val short (c.val long d)

private def splitOptions (args : List String) : List String := args.flatMap fun k =>
  if k.startsWith "--" then
    match k.splitOn "=" with
    | name :: a :: more => [name,String.intercalate "=" (a::more)]
    | _ => [k]
  else if k.length > 2 && ["-i","-n","-p","-a"].contains ((k.take 2).toString) then
    [(k.take 2).toString,(k.drop 2).toString]
  else [k]

private def splitCmd (c : Ctx) : Res := Id.run do
  let c := {c with args := splitOptions (arguments c)}
  let errs := optionErrors [] ["-i","--input","-a","--algorithm","-p","--prefix","-n","--number"] false c.args
  if errs != "" then return withHelp errs
  let n := (int (aliasVal c "-n" "--number")).toNat
  if n == 0 then return fail "Number of output files must be greater than zero.\n"
  let algo := aliasVal c "-a" "--algorithm" "size"
  if algo != "size" && algo != "simple" then
    return fail ("Unknown split algorithm " ++ algo ++ "\n")
  let pfx := aliasVal c "-p" "--prefix" "_split"
  let name := aliasVal c "-i" "--input" "stdin"
  let textIn := c.file name
  let vcf := isVcfInput textIn
  let mut rev := []
  let mut cols : Option Nat := none
  for (raw,i) in (textIn.splitOn "\n").zipIdx do
    let line := (raw.dropEndWhile (· == '\r')).toString
    if line == "" || headerLine line then continue
    let r? := interval? line vcf
    let some r := r? | return fail (legacyInvalid name (i+1) none)
    if r.start < 0 || r.stop < r.start then return fail (legacyInvalid name (i+1) r?)
    if cols.any (fun n => r.kind == "bed" && n != r.fields.length) then
      return fail ("Differing number of BED fields encountered at line: " ++ toString (i+1) ++ ".  Exiting...\n")
    cols := some r.fields.length
    rev := r :: rev
  let rs := rev.reverse
  let rs := if algo == "size" then rs.mergeSort (fun a b => a.width >= b.width) else rs
  let mut bs : Array Bucket := #[]
  let mut seen := 0
  for r in rs do
    if bs.size < n then bs := bs.push (({} : Bucket).add r)
    else
      let i := if algo == "simple" then seen % n else leastLoaded bs
      bs := bs.modify i (·.add r)
    seen := seen+1
  let mut out := ""
  let mut writes := []
  for i in [:bs.size] do
    let b := bs[i]!
    let suffix := toString (i+1)
    let name := pfx ++ "." ++ zeros (5-suffix.length) ++ suffix ++ ".bed"
    out := out ++ name ++ "\t" ++ toString b.bases ++ "\t" ++ toString b.count ++ "\n"
    writes := (name, b.data) :: writes
  return {out, writes := writes.reverse}

private abbrev SizeMap := Std.HashMap String Nat

private structure ShuffleConfig where
  all : Space
  incl : Option Space
  sizes : SizeMap
  sameChrom : Bool
  chromFirst : Bool
  allowBeyond : Bool
  noOver : Bool
  frac : Float
  tries : Nat

private def includeSpace (sizes : SizeMap) (rs : List Rec) : Space :=
  let ordered := rs.mergeSort fun a b =>
    a.width < b.width || (a.width == b.width && (a.chrom < b.chrom || (a.chrom == b.chrom && a.start <= b.start)))
  ordered.foldl (fun s r => s.add r.chrom r.start.toNat r.width.toNat
    (sizes[r.chrom]?.getD 0) r.strand) {}

private def chooseLoc (cfg : ShuffleConfig) (chr : String) (g : Engine) : Loc × Engine := Id.run do
  if let some inc := cfg.incl then
    -- Roulette-wheel choice of an included interval, then a base in it.
    let (u,g) := nextWord g
    let seg := inc.project ((u.toNat * inc.total) / 18446744073709551616)
    let (p,g) := below seg.len g
    return (⟨seg.chrom, seg.base+p, seg.limit, seg.strand⟩, g)
  if cfg.sameChrom then
    let n := cfg.sizes[chr]?.getD 0
    let (p,g) := below n g
    return (⟨chr,p,n,""⟩,g)
  if cfg.chromFirst then
    let (i,g) := below cfg.all.parts.size g
    let seg := cfg.all.parts[i]!
    let (p,g) := below seg.len g
    return (⟨seg.chrom,p,seg.limit,""⟩,g)
  return globalDraw cfg.all g

/-- Each blocked interval is stored at the finest dyadic scale where it
    fits in one bin. Fraction tests still use individual intervals, not a
    union: two short hits need not constitute one large hit. -/
private structure Mask where
  bins : Std.HashMap (String × Nat × Nat) (List (Nat × Nat)) := {}
  byChr : Std.HashMap String (List (Nat × Nat)) := {}
  depth : Nat := 0
  deriving Inhabited

private def addObstacle (m : Mask) (chr : String) (lo hi : Nat) : Mask :=
  if hi <= lo then m else
  let u := lo >>> 12
  let v := (hi-1) >>> 12
  let level := if u == v then 0 else (u ^^^ v).log2+1
  let k := (chr, level, u >>> level)
  ⟨m.bins.insert k ((lo,hi) :: m.bins[k]?.getD []),
   m.byChr.insert chr ((lo,hi) :: m.byChr[chr]?.getD []), max m.depth level⟩

private def collides (m : Mask) (p : Loc) (hi : Nat) (frac : Float) : Bool := Id.run do
  if hi <= p.pos || !m.byChr.contains p.chrom then return false
  let hit := fun (a,b) =>
    let n := min hi b - max p.pos a
    n > 0 && Float.ofNat n / Float.ofNat (hi - p.pos) >= frac
  let loCell := p.pos >>> 12
  let hiCell := (hi-1) >>> 12
  if hiCell - loCell > 128 then return (m.byChr[p.chrom]?.getD []).any hit
  for level in [:m.depth+1] do
    for k in [(loCell >>> level):(hiCell >>> level)+1] do
      if (m.bins[(p.chrom,level,k)]?.getD []).any hit then return true
  return false

private def placeOne (cfg : ShuffleConfig) (m : Mask) (chr : String) (w : Nat)
    (g : Engine) : Option (Loc × Nat) × Engine :=
  if cfg.incl.any (fun s => s.total == 0) ||
     (cfg.incl.isNone && cfg.sameChrom && !cfg.sizes.contains chr) then (none,g)
  else
    attempt (fun gen =>
      let (p, gen) := chooseLoc cfg chr gen
      let stop := p.pos+w
      let hi := min p.limit stop
      let valid := p.pos < p.limit && (cfg.allowBeyond || stop <= p.limit) &&
        !collides m p hi cfg.frac
      (if valid then some (p,hi) else none, gen)) cfg.tries g

private def shifted (r : Rec) (p : Loc) (hi : Nat) : Rec :=
  let q := r.coords p.pos hi
  let fs := q.fields.set 0 p.chrom
  let j := if r.kind == "gff" then 6 else 5
  let fs := if r.kind != "vcf" && (p.strand == "+" || p.strand == "-") then
      fs.set j p.strand else fs
  {q with chrom := p.chrom, fields := fs}

private structure Placement where
  text : String
  blocked : Mask

private def remember (cfg : ShuffleConfig) (m : Mask) (p : Loc) (hi : Nat) : Mask :=
  if cfg.noOver then addObstacle m p.chrom p.pos hi else m

private def singlePlacement (cfg : ShuffleConfig) (m : Mask) (r : Rec)
    (g : Engine) : Option Placement × Engine :=
  let (v,g) := placeOne cfg m r.chrom r.width.toNat g
  (v.map (fun (p,hi) => ⟨(shifted r p hi).text, remember cfg m p hi⟩), g)

private def pairText (fs : List String) (c1 : String) (s1 e1 : Nat)
    (c2 : String) (s2 e2 : Nat) :=
  tab ([c1,toString s1,toString e1,c2,toString s2,toString e2] ++ fs.drop 6)

private def pairedPlacement (cfg : ShuffleConfig) (m : Mask) (r : Rec)
    (g : Engine) : Option Placement × Engine := Id.run do
  let chr := atS r.fields 3
  let a := r.start.toNat
  let b := r.stop.toNat
  let x := num (atS r.fields 4)
  let y := num (atS r.fields 5)
  if chr == r.chrom then
    let lo := min a x
    let span := max b y - lo
    let (v,g) := placeOne cfg m chr span g
    let some (p,_) := v | return (none,g)
    let atP := fun t => min p.limit (p.pos + (t-lo))
    let m := if cfg.noOver then addObstacle (addObstacle m p.chrom (atP a) (atP b))
      p.chrom (atP x) (atP y) else m
    return (some ⟨pairText r.fields p.chrom (atP a) (atP b) p.chrom (atP x) (atP y),m⟩,g)
  let (v,g) := placeOne cfg m r.chrom (b-a) g
  let some (p,hi) := v | return (none,g)
  let m := remember cfg m p hi
  let (v,g) := placeOne cfg m chr (y-x) g
  let some (q,end2) := v | return (none,g)
  return (some ⟨pairText r.fields p.chrom p.pos hi q.chrom q.pos end2, remember cfg m q end2⟩,g)

private def ignoredEntry (lineNo tries : Nat) : String :=
  "Error, line " ++ toString lineNo ++ ": tried " ++ toString tries ++
  " potential loci for entry, but could not avoid excluded regions. Ignoring entry and moving on.\n"

private def maskRecords (c : Ctx) (flag : String) : Except String (List Rec) := do
  if !c.has flag then return []
  let textIn := c.input flag
  let vcf := isVcfInput textIn
  let mut rows := []
  for (raw,i) in (textIn.splitOn "\n").zipIdx do
    let line := (raw.dropEndWhile (· == '\r')).toString
    if line == "" || headerLine line then continue
    let r? := interval? line vcf
    let some r := r? | throw (legacyInvalid (c.val flag) (i+1) none)
    if r.start < 0 || r.stop < r.start then throw (legacyInvalid (c.val flag) (i+1) r?)
    rows := r :: rows
  return rows.reverse

private def shuffleCmd (c : Ctx) : Res := Id.run do
  let errs := optionErrors ["-chrom","-chromFirst","-bedpe","-noOverlapping","-allowBeyondChromEnd"]
    ["-i","-g","-incl","-excl","-f","-maxTries","-seed"] false (arguments c) ++
    (if !c.has "-g" then missingGenome else "")
    ++ (if c.has "-f" && c.has "-incl" then "\n*****ERROR: -f cannot be used with -incl. *****\n" else "")
  if errs != "" then return withHelp errs
  let chroms := c.genome
  let all := genomeSpace chroms
  if all.total == 0 then return badGenome c
  let sizes : SizeMap := chroms.foldl (fun m (chr,n) => m.insert chr n.toNat) {}
  let incR := maskRecords c "-incl"
  let excR := maskRecords c "-excl"
  if let .error e := incR then return fail e
  if let .error e := excR then return fail e
  let incs := incR.toOption.getD []
  let excs := excR.toOption.getD []
  let incl := if c.has "-incl" then some (includeSpace sizes incs) else none
  let cfg : ShuffleConfig := ⟨all,incl,sizes,c.has "-chrom",c.has "-chromFirst",
    c.has "-allowBeyondChromEnd",c.has "-noOverlapping",decimal (c.val "-f" "0.000000001"),
    (int (c.val "-maxTries" "1000")).toNat⟩
  let textIn := c.input "-i"
  let name := c.val "-i" "stdin"
  let vcf := isVcfInput textIn
  let usePair := c.has "-bedpe"
  let mut cols : Option Nat := none
  let mut m : Mask := if c.has "-excl" then
    excs.foldl (fun acc r => addObstacle acc r.chrom r.start.toNat r.stop.toNat) {}
    else {}
  let mut out := ""
  let mut err := ""
  let mut g := seeded c
  for (raw,idx) in (textIn.splitOn "\n").zipIdx do
    let line := (raw.dropEndWhile (· == '\r')).toString
    if line == "" || headerLine line then continue
    let r? := interval? line vcf
    let some r := r? | return {out, err := err ++ legacyInvalid name (idx+1) none, code := 1}
    if r.stop < r.start || (!usePair && r.start < 0) then
      return {out, err := err ++ legacyInvalid name (idx+1) r?, code := 1}
    if cols.any (fun n => r.kind == "bed" && n != r.fields.length) then
      return {out, err := err ++ "Differing number of BED fields encountered at line: " ++ toString (idx+1) ++
        ".  Exiting...\n", code := 1}
    cols := some r.fields.length
    if usePair && r.fields.length < 6 then
      return fail ("Error: BEDPE record must have at least 6 fields at line " ++ toString (idx+1) ++ ".\n")
    let (v,g') := if usePair then pairedPlacement cfg m r g else singlePlacement cfg m r g
    g := g'
    if let some e := v then
      out := out ++ e.text ++ "\n"
      m := e.blocked
    else err := err ++ ignoredEntry (idx+1) cfg.tries
  return {out,err}

/-- Pure command boundary: file contents and entropy are supplied by Main.
    Split emits its manifest on stdout and its chunks via Res.writes. -/
def run (c : Ctx) : Res :=
  match c.cmd with
  | "random" => randomCmd c
  | "shuffle" => shuffleCmd c
  | "sample" => sampleCmd c
  | "split" => splitCmd c
  | _ => fail ("Unknown command: " ++ c.cmd ++ "\n")

end Bed.Random


