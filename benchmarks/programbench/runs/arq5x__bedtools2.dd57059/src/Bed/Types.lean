import Std
namespace Bed.Types

structure Ctx where
  cmd : String
  args : List String
  files : List (String × String)
  rawFiles : List (String × ByteArray) := []
  seed : Nat := 0
  deriving Inhabited

structure Res where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  writes : List (String × String) := []
  rawOut : Option ByteArray := none
  deriving Inhabited

def ok (s : String := "") : Res := {out := s}
def fail (s : String) : Res := {err := s, code := 1}
def Ctx.has (c : Ctx) (k : String) : Bool := c.args.contains k
def Ctx.val (c : Ctx) (k : String) (d : String := "") : String :=
  ((c.args.dropWhile (· != k)).drop 1).headD d
def flagValues (k : String) : List String → List String
  | [] => []
  | a::xs => (if a == k then xs.takeWhile (fun s => !s.startsWith "-" || s == "-") else []) ++ flagValues k xs
def Ctx.vals (c : Ctx) (k : String) : List String := flagValues k c.args
def Ctx.file? (c : Ctx) (name : String) : Option String :=
  (c.files.lookup name).orElse fun _ => if name == "-" then c.files.lookup "stdin" else none
def Ctx.file (c : Ctx) (name : String) : String := (c.file? name).getD ""
def Ctx.alignmentFile (c : Ctx) (path : String) : Bool :=
  (c.rawFiles.lookup path).any fun ba =>
    ba.data[0]? == some 66 && ba.data[1]? == some 65 && ba.data[2]? == some 77 && ba.data[3]? == some 1
def Ctx.input (c : Ctx) (k : String) (d : String := "stdin") : String := c.file (c.val k d)
def cleanLines (s : String) : List String :=
  ((s.splitOn "\n").map fun l => (l.dropEndWhile (· == '\r')).toString).filter (· != "")
def headerLine (l : String) : Bool :=
  (l.toLower.startsWith "chrom\t" && ((l.splitOn "\t")[1]?.bind String.toInt?).isNone) || l.startsWith "#" || l.startsWith "track" || l.startsWith "browser" || l.startsWith "@"
def dataLines (s : String) : List String := (cleanLines s).filter (!headerLine ·)
def headers (s : String) : List String := (cleanLines s).takeWhile headerLine
def lines (xs : List String) : String := if xs.isEmpty then "" else String.intercalate "\n" xs ++ "\n"
def tab (xs : List String) : String := String.intercalate "\t" xs
def atS (xs : List String) (i : Nat) (d : String := "") := xs[i]?.getD d
def int (s : String) (d : Int := 0) : Int := s.toInt?.getD d
def num (s : String) (d : Nat := 0) : Nat := s.toNat?.getD d
def replaceAt (xs : List String) (i : Nat) (s : String) := xs.set i s

structure Rec where
  chrom : String
  start : Int
  stop : Int
  fields : List String
  kind : String := "bed"
  deriving Inhabited, Repr

def Rec.text (r : Rec) : String := tab r.fields
def Rec.strand (r : Rec) : String := atS r.fields (if r.kind == "gff" then 6 else 5) "."
def Rec.name (r : Rec) : String := atS r.fields (if r.kind == "gff" then 2 else 3) "."
def Rec.width (r : Rec) : Int := r.stop - r.start
def Rec.coords (r : Rec) (lo hi : Int) : Rec :=
  let fs := if lo == r.start && hi == r.stop then r.fields
    else if r.kind == "gff" then (r.fields.set 3 (toString (lo+1))).set 4 (toString hi)
    else if r.kind == "vcf" then r.fields.set 1 (toString (lo+1))
    else (r.fields.set 1 (toString lo)).set 2 (toString hi)
  {r with start := lo, stop := hi, fields := fs}

def vcfInput (s : String) := (headers s).any (fun l => l.startsWith "##fileformat=VCF" || l.startsWith "#CHROM\tPOS\t")
def vcfLine (l : String) : Option Rec := do
  let f := l.splitOn "\t"
  if f.length < 8 then failure
  let pos ← (atS f 1).toInt?
  let a := pos-1
  let alt := atS f 4
  let props := (atS f 7).splitOn ";"
  let prop := fun (k : String) => props.findSome? (fun p => if p.startsWith k then (((p.drop k.length).toString.splitOn ",").headD "").toInt? else none)
  let b := if alt.startsWith "<INS" then a else if alt.startsWith "<" then
      (prop "END=").getD ((prop "SVLEN=").map (fun n => a+n.natAbs) |>.getD (-1))
    else a + max 1 (atS f 3).length
  return ⟨atS f 0,a,b,f,"vcf"⟩

def parseRec (l : String) : Option Rec := do
  let f := l.splitOn "\t"
  let chr ← f[0]?
  if let some a := (atS f 1).toInt? then
    if let some b := (atS f 2).toInt? then
      return ⟨chr, a, b, f, "bed"⟩
    if f.length >= 8 then
      let n := ((atS f 7).splitOn ";").findSome? fun v =>
        if v.startsWith "END=" then (v.drop 4).toString.toInt? else none
      return ⟨chr, a-1, n.getD (a-1 + max 1 (atS f 3).length), f, "vcf"⟩
    none
  else
    let a ← (atS f 3).toInt?
    let b ← (atS f 4).toInt?
    if f.length < 8 then none else return ⟨chr, a-1, b, f, "gff"⟩

def records (s : String) : List Rec := (dataLines s).filterMap (if vcfInput s then vcfLine else parseRec)
def Ctx.recs (c : Ctx) (k : String) (d : String := "stdin") : List Rec := records (c.input k d)
def genome (s : String) : List (String × Int) := (dataLines s).filterMap fun l => do
  let fs := (l.splitToList Char.isWhitespace).filter (· != "")
  let a ← fs[0]?
  let n ← (atS fs 1).toInt?
  return (a,n)
def Ctx.genome (c : Ctx) := Bed.Types.genome (c.input "-g" "")

/-- Split-mode overlap fraction accounting. Pair the ordered start and end
    coordinates of the clipped blocks, adding widths at component breaks. -/
def blockMeasure (pieces : List (Int × Int)) : Nat := Id.run do
  let begins := (pieces.map Prod.fst).mergeSort (· ≤ ·)
  let ends := (pieces.map Prod.snd).mergeSort (· ≤ ·)
  let mut rest := begins.drop 1
  let mut sum := 0
  for (l,r) in begins.zip ends do
    if !(rest.head?.any (fun p => p < r)) then sum := sum + (r-l).toNat
    rest := rest.drop 1
  return sum

def overlap (a b : Rec) : Int := if a.chrom != b.chrom then 0 else max 0 (min a.stop b.stop - max a.start b.start)
def decimal (s : String) : Float :=
  let neg := s.startsWith "-"
  let w := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let pc := (w.toLower.splitOn "e")
  let vs := ((pc.headD "").splitOn ".")
  let frac := atS vs 1
  let v := Float.ofNat (num (atS vs 0)) + Float.ofNat (num frac) / Float.ofNat (10^frac.length)
  let exp := int ((atS pc 1).replace "+" "")
  let scale := Float.ofNat (10 ^ (min 308 exp.natAbs))
  let v := if exp < 0 then v / scale else v * scale
  if neg then -v else v

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')
def fixed (v : Float) (places : Nat) : String :=
  let n := ((v.abs * Float.ofNat (10^places)).round).toUInt64.toNat
  let ss := toString (n % 10^places)
  (if v < 0 then "-" else "") ++ toString (n / 10^places) ++
    (if places == 0 then "" else "." ++ zeros (places - ss.length) ++ ss)
def trimFrac (s : String) : String :=
  if s.contains '.' then ((s.dropEndWhile (· == '0')).dropEndWhile (· == '.')).toString else s
def fmt (v : Float) (prec : Nat := 6) : String :=
  if v == 0 then "0" else
  let prec := max 1 (min prec 18)
  let e := v.abs.log10.floor.toInt64.toInt
  if e >= prec || e < -4 then
    let ten := Float.ofNat 10
    let m := trimFrac (fixed (v / ten.pow (Float.ofInt e)) (prec - 1))
    let k := toString e.natAbs
    m ++ "e" ++ (if e < 0 then "-" else "+") ++ zeros (2-k.length) ++ k
  else trimFrac (fixed v (Int.toNat ((prec : Int) - e - 1)))

end Bed.Types


