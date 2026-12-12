import Aln.Core
import LojitaCtx.Posix.Types
namespace Aln.Checksum
open Aln.Core
open LojitaCtx.Posix (Bytes)

def table : Array UInt32 := ((List.range 256).map fun n => Id.run do
  let mut x : UInt32 := n.toUInt32
  for _ in [0:8] do
    x := (x >>> (1 : UInt32)) ^^^ (if x &&& 1 == 0 then 0 else 0xedb88320)
  return x).toArray

def crc32 (bs : Bytes) (seed : UInt32 := 0) : UInt32 :=
  ~~~(bs.foldl (fun x b => (x >>> 8) ^^^
    table[((x ^^^ b.toUInt32) &&& 255).toNat]!) (~~~seed))

def prime : Nat := 0x7fffffff

def factor (x : UInt32) : Nat :=
  let v := x.toNat &&& prime
  if v == 0 || v == prime then 1 else v

def hex (n : Nat) := String.ofList (((List.range 8).reverse).map fun i =>
  let d := (n >>> (4*i)) &&& 15
  Char.ofNat (if d < 10 then d+48 else d+87))

def little (n : Int) (width : Nat) : Bytes :=
  let v := (n % (256^width : Int)).toNat
  (List.range width).map fun i => (v >>> (8*i)).toUInt8

def intTag (n : Int) : Bytes :=
  let (kind, size) := if n < 0 then
    (if n ≥ -128 then ("c",1) else if n ≥ -32768 then ("s",2) else ("i",4))
    else if n < 256 then ("C",1) else if n < 65536 then ("S",2) else ("I",4)
  bytes kind ++ little n size

-- Convert the selected fields to their packed bytes before hashing.
def tagBytes (s : String) : Bytes :=
  let k := take (drop s 3) 1
  let val := drop s 5
  bytes (take s 2) ++
    if k == "i" then intTag (int val)
    else if k == "B" then
      let items := val.splitOn ","
      let ty := items.headD ""
      let width := if ty.toLower == "c" then 1 else if ty.toLower == "s" then 2 else 4
      bytes ("B" ++ ty) ++ little items.tail.length 4 ++
        items.tail.flatMap (fun a => little (int a) width)
    else bytes (k ++ val) ++ if k == "Z" || k == "H" then [0] else []

structure Config where
  mask : Nat := 0xc1
  excl : Nat := 0x900
  req : Nat := 0
  tags : String := "BC,FI,QT,RT,TC"
  rev : Bool := true
  pos : Bool := false
  cigar : Bool := false
  mate : Bool := false
  qc : Bool := false
  verbose : Bool := false
  tab : Bool := false
  compat : Bool := false
  ordered : Bool := false
  limit : Nat := 0

def options (args : Strs) := parse args "FfbtzNo@" ["input-fmt-option"]
  [("exclude-flags","F"),("require-flags","f"),("flag-mask","b"),
   ("no-rev-comp","c"),("tags","t"),("in-order","O"),("check-pos","P"),
   ("check-cigar","C"),("check_mate","M"),("check-mate","M"),
   ("sanitize","z"),("count","N"),("output","o"),("show-qc","q"),
   ("verbose","v"),("all","a"),("tabs","T"),("merge","m"),
   ("bamseqchksum","B"),("threads","@")]

def configure (o : Opts) : Config :=
  let all := o.has "a"
  { mask := (flag? (o.get "b")).getD (if all then 0xfff else 0xc1)
    excl := (flag? (o.get "F")).getD (if all then 0 else 0x900)
    req := (flag? (o.get "f")).getD 0
    rev := !all && !o.has "c"
    tags := o.get "t" (if all then "*,cF,MD,NM" else "BC,FI,QT,RT,TC")
    pos := all || o.has "P"
    cigar := all || o.has "C"
    mate := all || o.has "M"
    limit := o.num "N"
    qc := o.has "q" || o.has "B"
    compat := o.has "B"
    ordered := o.has "O" || all
    verbose := o.has "v"
    tab := o.has "T" }

def aux (cfg : Config) (r : Rec) : Bytes :=
  let except := cfg.tags.startsWith "^"
  let keys := (if except then drop cfg.tags 1 else cfg.tags).splitOn ","
  let ts := r.tags.filter fun t =>
    if keys.contains "*" then !keys.contains (take t 2) else (keys.contains (take t 2)) != except
  (ts.mergeSort (· ≤ ·)).flatMap tagBytes

def refId (refs : Strs) (name : String) : Int :=
  if refs.contains name then Int.ofNat (refs.idxOf name) else -1

def checks (cfg : Config) (refs : Strs) (r : Rec) : List Nat := Id.run do
  let flip := cfg.rev && r.has 16
  let seq := if r.len == 0 then "" else if flip then revComp r.seq else r.seq.toUpper
  let qual := if r.qual == "*" then List.replicate r.len (32 : UInt8)
              else if flip then (bytes r.qual).reverse else bytes r.qual
  let flags := little (r.flag &&& cfg.mask) (if r.flag &&& cfg.mask < 256 then 1 else 2)
  let body := flags ++ bytes seq
  let base := crc32 body
  let named := crc32 body (crc32 (bytes r.name ++ [0]))
  let mut cs := [base, named, crc32 qual base, crc32 (aux cfg r) base]
  if cfg.pos then
    cs := cs ++ [crc32 (little (refId refs r.ref) 4 ++ little (Int.ofNat r.pos - 1) 8) base]
  if cfg.cigar then
    let ops := (if r.cigar == "*" then [] else cigarOps r.cigar).flatMap fun (n,c) =>
      little (16*n + "MIDNSHP=XB".toList.idxOf c : Nat) 4
    cs := cs ++ [crc32 (little r.mq 4 ++ ops) base]
  if cfg.mate then
    let m := if r.mate == "=" then r.ref else r.mate
    cs := cs ++ [crc32 (little (refId refs m) 4 ++ little (Int.ofNat r.mpos - 1) 8) base]
  return cs.map factor

def titles (cfg : Config) : Strs :=
  ["flag+seq","+name","+qual","+aux"] ++
  (if cfg.pos then ["+chr/pos"] else []) ++
  (if cfg.cigar then ["+cigar"] else []) ++
  (if cfg.mate then ["+mate"] else [])

structure Row where
  count : Nat := 0
  sums : List Nat := []
  deriving Inhabited

def add (row : Row) (cs : List Nat) : Row :=
  ⟨row.count+1, if row.count == 0 then cs else
    row.sums.zipWith (fun x y => x*y % prime) cs⟩

def rightPad (n : Nat) (s : String) :=
  s ++ String.ofList (List.replicate (n - s.length) ' ')

def formatRow (cfg : Config) (group qc count last : String) (values : Strs) : String :=
  if cfg.tab then tabs ([group,qc,count] ++ values ++ [last])
  else rightPad 10 group ++ " " ++ rightPad 4 qc ++ " " ++ pad 12 count ' ' ++ "  " ++
    String.join (values.map fun v => rightPad 10 v) ++ last

def header (cfg : Config) (p : String) : String :=
  let flags := (flagNames.zipIdx.filter fun (_,i) => bit cfg.mask (1 <<< i)).map Prod.fst
  if cfg.compat then "###\tset\tcount\t\tb_seq\tname_b_seq\tb_seq_qual\tb_seq_tags(" ++ cfg.tags ++ ")\n"
  else
    let lead := if cfg.tab then "\t" else " "
    unlines ["# Checksum 1.0 for file:" ++ lead ++ p, "# Aux tags:" ++ (if cfg.tab then "\t" else "          ") ++ cfg.tags,
      "# BAM flags:" ++ (if cfg.tab then "\t" else "         ") ++ String.intercalate "," flags, "",
      formatRow cfg "# Group" "QC" "count" "combined" (titles cfg)]

-- The report multiplies the base digest twice, excluding qualities.
def combined (row : Row) : Nat :=
  match row.sums with
  | b::n::_::xs => xs.foldl (fun x y => x*y % prime) (row.count*b*b*n % prime)
  | _ => 1

def render (cfg : Config) (group qc : String) (row : Row) : String :=
  let sums := if row.count == 0 then List.replicate (titles cfg).length 1 else row.sums
  let number := fun n => if cfg.tab then String.ofList ((hex n).toList.dropWhile (· == '0')) else hex n
  if cfg.compat then tabs ([if group == "-" then "" else group,qc,toString row.count,""] ++ sums.map hex) ++ "\n"
  else formatRow cfg group qc (toString row.count) (number (combined row)) (sums.map number) ++ "\n"

structure Group where
  total : Row := {}
  passed : Row := {}
  failed : Row := {}
  deriving Inhabited

def update (g : Group) (cs : List Nat) (bad : Bool) : Group :=
  { total := add g.total cs
    passed := if bad then g.passed else add g.passed cs
    failed := if bad then add g.failed cs else g.failed }

def showGroup (cfg : Config) (name : String) (g : Group) : String :=
  let line := fun q (r : Row) =>
    if r.count != 0 || cfg.verbose then render cfg name q r else ""
  line "all" g.total ++
    if cfg.qc then line "pass" g.passed ++ (if cfg.compat then "" else line "fail" g.failed) else ""

def report (cfg : Config) (p : String) (sam : Sam) : String := Id.run do
  let refs := sam.refs.map Prod.fst
  let mut groups : List (String × Group) := [("-",{})]
  let mut total : Group := {}
  for r in sam.reads do
    if r.has cfg.excl || r.flag &&& cfg.req != cfg.req then continue
    let cs := checks cfg refs r
    let bad := r.has 0x200
    let key := r.tag "RG" "-"
    let prev := (groups.lookup key).getD {}
    let cs := if cfg.ordered then
        let m := crc32 (little prev.total.count 8)
        cs.map (fun x => factor (x.toUInt32 ^^^ m))
      else cs
    total := update total cs bad
    let g := update prev cs bad
    groups := (key,g) :: groups.filter (·.1 != key)
    if cfg.limit != 0 && total.total.count >= cfg.limit then break
  let sorted := groups.mergeSort (fun a b => a.1 ≤ b.1)
  return header cfg p ++ showGroup cfg "all" total ++
    String.join (sorted.map fun (k,g) => showGroup cfg k g)

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := options c.args
  let cfg := configure o
  let mut output := ""
  let mut err := ""
  let failed := "[checksum] Failed to process data\n"
  for p in (if o.pos.isEmpty then ["-"] else o.pos) do
    if !c.exists p && p != "-" then
      return fail (err ++ openErr p ++ "samtools checksum: Cannot open input file \"" ++ p ++
        "\": No such file or directory\n" ++ failed)
    if (c.raw p).getD [] == [] then return fail (err ++ failed)
    let sam := loadSam p
    err := err ++ sam.warn
    if sam.bad != 0 then return fail (err ++ failed)
    output := output ++ report cfg p sam
  return Resp.put { err } (o.get "o") output

end Aln.Checksum
