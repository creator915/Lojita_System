import Bed.Types
import Bed.BamData
import Bed.Binary
import Bed.Inflate
import Bed.Help
import Bed.Validate
namespace Bed.Adapt
open Bed.Types Bed.BamData

def removeOpts (keys : List (String × Nat)) : List String → List String
  | [] => []
  | x::xs => match keys.lookup x with
    | none => x :: removeOpts keys xs
    | some n => removeOpts keys (xs.drop n)
termination_by a => a.length
decreasing_by all_goals simp_wf <;> omega

def genomeBam (run : Ctx → Res) (c : Ctx) : Res := Id.run do
  let p := c.val "-ibam"
  if (c.file? p).isNone then return fail ("[E::hts_open_format_impl] Failed to open file " ++ p ++ "\nFailed to open BAM file " ++ p ++ "\n")
  let some b := read c p | return fail ("[W::sam_read1] Parse error at line 1\nFailed to open BAM file " ++ p ++ "\n")
  let mut spans := []
  for a in b.alns do
    if !a.mapped then continue
    let str := if c.has "-du" && a.has 128 then (if a.has 16 then "+" else "-") else a.strand
    if c.has "-strand" && c.val "-strand" != str then continue
    let ds := if c.has "-pc" then
        if a.has 2 && a.template > 0 then [(a.pos,a.pos+a.template)] else []
      else if c.has "-fs" then
        let n := int (c.val "-fs")
        if a.has 16 then [(max 0 (a.stop-n),a.stop)] else [(a.pos,a.pos+n)]
      else if c.has "-5" || c.has "-3" then
        let pos := if c.has "-5" != a.has 16 then a.pos else a.stop-1
        [(pos,pos+1)]
      else a.blocks (!c.has "-ignoreD") (c.has "-split")
    for (l,r) in ds do spans := tab [chrOf b.refs a.rid,toString l,toString r] :: spans
  let args := removeOpts [("-ibam",1),("-g",1),("-i",1),("-pc",0),("-du",0),("-fs",1),("-strand",1),("-split",0),("-ignoreD",0),("-5",0),("-3",0)] c.args
  let genName := "<alignment header>"
  let gen := lines (b.refs.map fun (k,n) => tab [k,toString n])
  let ctx := {c with args := ["-i",p,"-g",genName] ++ args,files := (p,lines spans.reverse)::(genName,gen)::c.files}
  let r := run ctx
  if c.has "-g" then return {r with err := "\n*****\n*****WARNING: Genome (-g) files are ignored when BAM input is provided. \n*****\n" ++ r.err}
  return r

def textRows (b : Bam) := b.alns.filterMap fun a => if a.mapped then some (bedRec b.refs a).text else none

/-- Column reducers access alignment fields in their native order. The
    BED12 prefix remains available independently for overlap and strand tests. -/
def columnRows (b : Bam) : List String := b.alns.filterMap fun a =>
  if !a.mapped then none else
    let shown := fun (s : String) => if s.isEmpty then "." else s
    let cigar := String.join (a.cigar.map fun (n,op) => String.singleton op ++ toString n)
    let sam := [a.idName,toString a.flag,chrOf b.refs a.rid,toString a.pos,toString a.mq,shown cigar,
      chrOf b.refs a.mateId,toString a.matePos,toString a.template,shown a.bases,shown a.qual]
    some (tab ((bedRec b.refs a).fields ++ sam))

def route (run : Ctx → Res) (c : Ctx) : Res := Id.run do
  if c.cmd == "genomecov" && c.has "-ibam" then return genomeBam run c
  if ["bamtobed","bedtobam","bedpetobam","bamtofastq","tag","multicov"].contains c.cmd then return run c
  let mut bc := c
  let mut found : List (String × Bam) := []
  for (p,bs) in c.rawFiles do
    if isBam bs then
      if let some b := fromBam bs then
        found := (p,b)::found
        let aggregate := (c.cmd == "map" && p == c.val "-b") || c.cmd == "merge"
        if aggregate && ((c.val "-c").splitOn ",").contains "2" then
          return {err := "\n*****\n***** ERROR: Requested column 2 of a BAM file, which is the Flags field.\n             We currently do not support this, but may in future versions.\n"}
        if c.cmd == "window" && p == c.val "-b" then
          return fail "Unexpected file format.  Please use tab-delimited BED, GFF, or VCF. Perhaps you have non-integer starts or ends at line 1?\n"
        let rows := if aggregate then columnRows b else textRows b
        bc := {bc with files := (p,lines rows) :: bc.files}
  if found.isEmpty then return run c
  bc := {bc with args := bc.args.map (fun a => if a == "-abam" then "-a" else a)}
  let query := bc.val "-a" (bc.val "-i" "stdin")
  let some b := found.lookup query | return run bc
  if c.cmd == "pairtobed" && c.has "-abam" then
    let q := Bed.Binary.toBed {c with cmd := "bamtobed",args := ["-bedpe"] ++ (if c.has "-ed" then ["-ed"] else [])} b
    let r := run {bc with files := (query,q.out) :: bc.files}
    if c.has "-bedpe" || r.code != 0 then return {r with err := q.err ++ r.err}
    let names := (dataLines r.out).foldl (fun (s : Std.HashSet String) l => s.insert (atS (l.splitOn "\t") 6)) {}
    return {rawOut := some (packed {b with alns := b.alns.filter (fun a => names.contains a.name)}), err := q.err ++ r.err}
  if c.cmd == "window" then
    let six := lines <| b.alns.filterMap fun a => if a.mapped then some (tab ((bedRec b.refs a).fields.take 6)) else none
    bc := {bc with files := (query,six)::bc.files}
  if c.has "-bed" then return run bc
  if ["spacing","map","closest"].contains c.cmd then
    let r := run bc
    if r.code != 0 then return r
    let msg := if c.cmd == "map" then "\n*****\n*****WARNING: -wb and -loj are ignored with bam input, unless bed output is specified with -bed option.\n*****\n" else ""
    return {rawOut := some (packed (if c.cmd == "closest" then {b with alns := []} else b)),err := msg ++ r.err}
  if c.cmd == "subtract" then
    let r := run {bc with args := (bc.args.filter fun x => !["-wb","-wo","-wao"].contains x) ++ ["-wa"]}
    if r.code != 0 then return r
    let hits := (cleanLines r.out).foldl (fun (s : Std.HashSet String) l => s.insert l) {}
    return {rawOut := some (packed {b with alns := b.alns.filter fun a => hits.contains (bedRec b.refs a).text}),err := r.err}
  if !["intersect","window","sample"].contains c.cmd then return run bc
  if c.cmd == "intersect" then
    for (bad,n) in [("-c","writeCount"),("-wo","writeAllOverlap"),("-wao","writeAllOverlap")] do
      if c.has bad then return Bed.Validate.msg c (n ++ " option is not valid with BAM query input, unless bed output is specified with -bed option.")
  let warn := if c.cmd == "intersect" && (c.has "-wb" || c.has "-loj") then "\n*****\n*****WARNING: -wb and -loj are ignored with bam input, unless bed output is specified with -bed option.\n*****\n" else ""
  let args := if c.cmd == "sample" then bc.args else (removeOpts [("-wb",0),("-loj",0),("-header",0)] bc.args) ++ (if bc.has "-v" then [] else ["-u"])
  let r := run {bc with args}
  if r.code != 0 then return r
  let hits := (cleanLines r.out).foldl (fun (s : Std.HashSet String) l => s.insert l) {}
  let row := fun a => if c.cmd == "window" then tab ((bedRec b.refs a).fields.take 6) else (bedRec b.refs a).text
  let alns := if c.cmd == "sample" then
      let idx := b.alns.foldl (fun (m : Std.HashMap String Aln) a => m.insert (row a) a) {}
      (cleanLines r.out).filterMap (fun l => idx[l]?)
    else b.alns.filter fun a => if a.mapped then hits.contains (row a) else bc.has "-v"
  return {rawOut := some (packed {b with alns}), err := warn ++ r.err}

end Bed.Adapt

