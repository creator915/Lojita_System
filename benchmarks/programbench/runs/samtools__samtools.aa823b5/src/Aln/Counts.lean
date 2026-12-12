import Std.Data.TreeMap.Basic
import Aln.Core
import Aln.Usage
import Aln.Fa
namespace Aln.Counts
open Aln.Core

-- Count each QC class independently. Secondary takes precedence over
-- supplementary; pairing tests apply to primary records only.
structure Totals where
  total : Nat := 0
  secondary : Nat := 0
  supplementary : Nat := 0
  dup : Nat := 0
  primaryDup : Nat := 0
  mapped : Nat := 0
  primaryMapped : Nat := 0
  paired : Nat := 0
  first : Nat := 0
  second : Nat := 0
  proper : Nat := 0
  both : Nat := 0
  single : Nat := 0
  diff : Nat := 0
  diffHigh : Nat := 0

def Totals.primary (t : Totals) := t.total - t.secondary - t.supplementary

def countIf (b : Bool) : Nat := if b then 1 else 0

def Totals.add (t : Totals) (r : Rec) : Totals := Id.run do
  let mapped := !r.has 4
  let dup := countIf (r.has 1024)
  let t := { t with
    total := t.total+1, dup := t.dup+dup,
    mapped := t.mapped + countIf mapped }
  if r.has 256 then return { t with secondary := t.secondary+1 }
  if r.has 2048 then return { t with supplementary := t.supplementary+1 }
  let t := { t with
    primaryDup := t.primaryDup+dup,
    primaryMapped := t.primaryMapped + countIf mapped }
  if !r.has 1 then return t
  let both := mapped && !r.has 8
  let diff := both && r.mate != "=" && r.mate != r.ref
  return { t with
    paired := t.paired + 1
    first := t.first + countIf (r.has 64)
    second := t.second + countIf (r.has 128)
    proper := t.proper + countIf (mapped && r.has 2)
    both := t.both + countIf both
    single := t.single + countIf (mapped && r.has 8)
    diff := t.diff + countIf diff
    diffHigh := t.diffHigh + countIf (diff && r.mq >= 5) }

structure Row where
  name : String
  value : Totals → Nat
  denom : Option (Totals → Nat) := none

def rows : List Row := [
  ⟨"total", Totals.total, none⟩,
  ⟨"primary", Totals.primary, none⟩,
  ⟨"secondary", Totals.secondary, none⟩,
  ⟨"supplementary", Totals.supplementary, none⟩,
  ⟨"duplicates", Totals.dup, none⟩,
  ⟨"primary duplicates", Totals.primaryDup, none⟩,
  ⟨"mapped", Totals.mapped, some Totals.total⟩,
  ⟨"primary mapped", Totals.primaryMapped, some Totals.primary⟩,
  ⟨"paired in sequencing", Totals.paired, none⟩,
  ⟨"read1", Totals.first, none⟩,
  ⟨"read2", Totals.second, none⟩,
  ⟨"properly paired", Totals.proper, some Totals.paired⟩,
  ⟨"with itself and mate mapped", Totals.both, none⟩,
  ⟨"singletons", Totals.single, some Totals.paired⟩,
  ⟨"with mate mapped to a different chr", Totals.diff, none⟩,
  ⟨"with mate mapped to a different chr (mapQ>=5)", Totals.diffHigh, none⟩]

def percent (n d : Nat) (json := false) :=
  if d == 0 then (if json then "null" else "N/A")
  else frac (n * 100) d 2 ++ if json then "" else "%"

def jsonGroup (qc : String) (t : Totals) : String :=
  let entry := fun (name v : String) => "  \"" ++ (name.replace "mapQ>=5" "mapQ >= 5") ++ "\": " ++ v
  let fields := rows.flatMap fun r =>
    let n := r.value t
    entry r.name (toString n) :: match r.denom with
      | none => []
      | some d => [entry (r.name ++ " %") (percent n (d t) true)]
  " \"QC-" ++ qc ++ " reads\": { \n" ++ String.intercalate ", \n" fields ++ " \n }"

def render (fmt : String) (a b : Totals) : String :=
  if fmt == "json" then
    "{\n" ++ jsonGroup "passed" a ++ ",\n" ++ jsonGroup "failed" b ++ "\n}\n"
  else unlines <| rows.flatMap fun r =>
    let x := r.value a
    let y := r.value b
    let name := if r.name == "total" then "total (QC-passed reads + QC-failed reads)" else r.name
    if fmt == "tsv" then
      tabs [toString x, toString y, name] :: match r.denom with
        | none => []
        | some d => [tabs [percent x (d a), percent y (d b), name ++ " %"]]
    else
      let label := if r.name == "total" then "in " ++ name else name
      let suffix := match r.denom with
        | none => ""
        | some d => " (" ++ percent x (d a) ++ " : " ++ percent y (d b) ++ ")"
      [toString x ++ " + " ++ toString y ++ " " ++ label ++ suffix]

def flagstat (fmt : String) (s : Sam) : Resp := Id.run do
  let mut passed : Totals := {}
  let mut failed : Totals := {}
  for r in s.reads do
    if r.has 512 then failed := failed.add r
    else passed := passed.add r
  let warn := if s.bad == 0 then "" else "[bam_flagstat_core] Truncated file? Continue anyway.\n"
  return { out := render fmt passed failed, err := s.warn ++ warn }

def isBam (c : Ctx) (p : String) : Bool :=
  ((c.raw p).getD []).take 4 == [66,65,77,1]

-- Only the outer format and header matter to the two header-only commands.
def hasData (c : Ctx) (p : String) (s : Sam) : Bool :=
  isBam c p || !s.header.isEmpty || !s.reads.isEmpty ||
    (((c.read p).takeWhile (· != '\n')).toString.splitOn "\t").length >= 11

def hasIndex (c : Ctx) (p : String) : Bool :=
  let stem := if p.endsWith ".bam" || p.endsWith ".sam" then take p (p.length-4)
              else if p.endsWith ".cram" then take p (p.length-5) else p
  [".bai",".csi",".crai"].any fun ext => c.exists (p ++ ext) || c.exists (stem ++ ext)

def idxstats (c : Ctx) (p : String) (s : Sam) (indexed : Bool) : Resp := Id.run do
  let mut err := ""
  if isBam c p && !indexed then
    err := "[E::idx_find_and_load] Could not retrieve index file for '" ++ p ++ "'\n" ++
      "samtools idxstats: fail to load index for \"" ++ p ++ "\", reverting to slow method\n"
  err := err ++ s.warn
  let mut counts : Std.TreeMap String (Nat × Nat) := {}
  let mut last := ""
  let failed := "samtools idxstats: failed to process \"" ++ p ++ "\"\n"
  for r in s.reads do
    if !indexed && last != r.ref && counts.contains r.ref then
      return fail (err ++ "samtools idxstats: file is not position sorted\n" ++ failed)
    last := r.ref
    let (m,u) := counts.getD r.ref (0,0)
    counts := counts.insert r.ref (if r.has 4 then (m,u+1) else (m+1,u))
  if s.bad != 0 then return fail (err ++ failed)
  let out := (s.refs ++ [("*",(0 : Nat))]).map fun (pair : String × Nat) =>
    let (name,len) := pair
    let (m,u) := counts.getD name (0,0)
    tabs [name, toString len, toString m, toString u]
  return { out := unlines out, err }

def quickcheck (c raw : Ctx) (o : Opts) (loadSam : String → Sam) : Resp := Id.run do
  let v := (o.all "v").length
  let mut err := if v >= 2 then "verbosity set to " ++ toString v ++ "\n" else ""
  let mut bad := []
  let mut code := 0
  for p in o.pos do
    if v >= 3 then err := err ++ "checking " ++ p ++ "\n"
    let mut problem := ""
    if !c.exists p then
      code := code ||| 2
      problem := " could not be opened for reading."
    else
      if v >= 3 then err := err ++ "opened " ++ p ++ "\n"
      let s := loadSam p
      if !hasData c p s then
        code := code ||| 4
        problem := " was not identified as sequence data."
      else
        if v >= 3 then err := err ++ p ++ " is sequence data\n"
        if s.refs.isEmpty && !o.has "u" then
          code := code ||| 8
          problem := " had no targets in header."
        else if v >= 3 then
          err := err ++ p ++ " has " ++ toString s.refs.length ++ " targets in header.\n"
    let data := (raw.raw p).getD []
    let short := isBam c p && data.take 2 == [31,139] &&
      data.drop (data.length-28) != [31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0,27,0,3,0,0,0,0,0,0,0,0,0]
    if short then
      code := code ||| 16
      problem := " was missing EOF block when one should be present."
    if problem != "" then
      bad := p :: bad
      if !o.has "q" then err := err ++ p ++ problem ++ "\n"
    if v >= 3 && !short && c.exists p then
      err := err ++ p ++ if isBam c p then " has good EOF block.\n"
        else " cannot be checked for EOF block because its filetype does not contain one.\n"
  return { code, err, out := if v > 0 then unlines bad.reverse else "" }

-- Match reference dictionaries by name and length, using the supplied .fai files.
def references (c : Ctx) (o : Opts) : List (String × List (String × Nat)) :=
  let paths := o.all "f" ++ (o.all "F").flatMap (fun f => lines (c.read f))
  paths.map fun p =>
    let entries := (lines (c.read (p ++ ".fai"))).map fun line =>
      let fs := line.splitOn "\t"
      (fs.headD "", nat (fs[1]?.getD ""))
    (p,entries)

def samples (c : Ctx) (o : Opts) (loadSam : String → Sam) : Resp := Id.run do
  let tag := o.get "T" "SM"
  if tag.length != 2 then return fail ("samtools samples: Length of tag \"" ++ tag ++ "\" is not 2.\n")
  let refs := references c o
  let withRef := o.has "f" || o.has "F"
  let mut result := []
  if o.has "h" then
    result := [tabs (["#" ++ tag,"PATH"] ++ (if o.has "i" then ["INDEX"] else []) ++
      if withRef then ["REFERENCE"] else [])]
  let ps := if o.pos.isEmpty then lines (c.read "-") else o.pos
  if o.has "X" && ps.length % 2 != 0 then return fail "samtools samples: Odd number of filenames detected! Each BAM file should have an index file\n"
  for p in (if o.has "X" then ps.take (ps.length / 2) else ps) do
    if !c.exists p then
      return {out := unlines result.reverse,code := 1,err := openErr p ++ "samtools samples: Failed to open \"" ++ p ++ "\" for reading: No such file or directory\n"}
    let s := loadSam p
    if !hasData c p s then
      return {out := unlines result.reverse,code := 1,err := "samtools samples: Failed to read the header from \"" ++ p ++ "\"\n"}
    let names := (s.header.filterMap fun line =>
      if line.startsWith "@RG\t" then
        let name := field (line.splitOn "\t") (tag ++ ":")
        if name == "" then none else some name
      else none).eraseDups
    let mut cols := [p]
    if o.has "i" then cols := cols ++ [if hasIndex c p then "Y" else "N"]
    if withRef then
      let found := refs.find? fun (_,entries) =>
        !s.refs.isEmpty && s.refs.all (fun (name,len) => entries.lookup name == some len)
      cols := cols ++ [(found.map Prod.fst).getD "."]
    for name in (if names.isEmpty then ["."] else names) do
      result := tabs (name :: cols) :: result
  return ({} : Resp).put (o.get "o" "-") (unlines result.reverse)

def run (c : Ctx) (loadSam : String → Sam) (raw : Ctx) : Resp := Id.run do
  let opts := match c.cmd with
    | "samples" => parse c.args "oFf@T" [] [("header","h"),("index","i"),("output","o"),
        ("reference","f"), ("reference-list","F")]
    | "quickcheck" => parse c.args "" [] [("verbose","v"),("quiet","q"),("unmapped","u")]
    | _ => parse c.args "@O" ["input-fmt","input-fmt-option","reference","verbosity"]
        [("output-fmt","O"),("threads","@"),("customized-index","X")]
  if opts.missing != "" then
    return fail (c.cmd ++ ": option requires an argument -- '" ++ opts.missing ++ "'\n")
  let allowed := match c.cmd with
    | "quickcheck" => ["v","q","u"]
    | "samples" => ["h","i","o","f","F","@","T","X"]
    | _ => ["@","input-fmt","input-fmt-option","reference","verbosity",
            if c.cmd == "flagstat" then "O" else "X"]
  if let some (k,_) := opts.opts.find? (fun x => !allowed.contains x.1) then
    return fail (c.cmd ++ if k.length == 1 then ": invalid option -- '" ++ k ++ "'\n"
      else ": unrecognized option '--" ++ k ++ "'\n")
  if c.cmd != "samples" && opts.pos.isEmpty then return Usage.noArgs c.cmd
  if c.cmd == "quickcheck" then return quickcheck c raw opts loadSam
  if c.cmd == "samples" then
    let mut added := []
    for p in opts.all "f" ++ (opts.all "F").flatMap (fun f => lines (c.read f)) do
      if c.exists (p ++ ".fai") then continue
      let r := Fa.run {c with cmd := "faidx", args := [p]}
      if r.code != 0 then return fail ((r.err.splitOn "[faidx]").headD "" ++ "samtools samples: Cannot load index from \"" ++ p ++ "\": No such file or directory\n")
      added := added ++ r.files
    let r := samples {c with files := added ++ c.files} opts loadSam
    return {r with files := added ++ r.files}
  let flag := c.cmd == "flagstat"
  let custom := !flag && opts.has "X"
  if opts.pos.length > 1 && !custom || custom && opts.pos.length != 2 then
    return fail ("samtools " ++ c.cmd ++ ": incorrect number of arguments\n")
  let fmt := (opts.get "O" "default").toLower

  let p := opts.file
  let pre := "samtools " ++ c.cmd ++ ": "
  if !c.exists p then
    return fail (openErr p ++ pre ++ (if flag then "Cannot open input file " else "failed to open ") ++
      "\"" ++ p ++ "\": No such file or directory\n")
  let s := loadSam p
  if !hasData c p s then
    return fail ((if flag then "Failed" else pre ++ "failed") ++ " to read header for \"" ++ p ++ "\"\n")
  if flag && s.bad != 0 then return fail (s.warn ++ "samtools flagstat: error reading from \"" ++ p ++ "\"\n")
  if flag then return flagstat fmt s
  let indexed := isBam c p && (if custom then c.exists (opts.pos[1]?.getD "") else hasIndex c p)
  return idxstats c p s indexed

end Aln.Counts
