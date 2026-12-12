import Aln.Core
import Aln.Usage
import Aln.Filter
import Aln.SamIO
import Aln.Fa
namespace Aln.View
open Aln.Core Aln.Usage Aln.Filter Aln.SamIO

def shared : Strs := ["input-fmt-option","output-fmt-option","verbosity"]
def stdNames := [("reference","T"),("threads","@"),("output-fmt","O"),("output","o")]

def viewOpts (args : Strs) := parse args "oUtrRNqflmFLsGxdDezOT@"
    (shared ++ ["save-counts","rf","add-flags","remove-flags","keep-tag","subsample","subsample-seed","region-file","regions-file"])
    (stdNames ++ [("with-header","h"),("header-only","H"),("count","c"),("unoutput","U"),("output-unselected","U"),
      ("bam","b"),("cram","C"),("fast","1"),("uncompressed","u"),("unmap","p"),("fetch-pairs","P"),
      ("fai-reference","t"),("use-index","M"),("regions-file","region-file"),("customized-index","X"),
      ("target-file","L"),("targets-file","L"),("qname-file","N"),("read-group","r"),("read-group-file","R"),
      ("exclude-no-read_group","n"),("exclude-no-read-group","n"),("tag","d"),("tag-file","D"),("min-MQ","q"),
      ("library","l"),("min-qlen","m"),("expr","e"),("require-flags","f"),("excl-flags","F"),("exclude-flags","F"),
      ("incl-flags","rf"),("include-flags","rf"),("remove-tag","x"),("remove-B","B"),("sanitize","z")])

def head (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := parse c.args "hnT@" shared (stdNames ++ [("headers","h"),("records","n")])
  if o.missing != "" then return invalid c.cmd o.missing true
  for (k,_) in o.opts do
    if !"hnT@".contains k && !shared.contains k then return invalid c.cmd k
  if o.pos.length > 1 then return fail (usage "head")
  let p := o.file
  if !c.exists p then return missing "head" p
  let s := loadSam p
  if !valid s then return fail (s.warn ++ "samtools head: failed to read the header\n")
  let hn := if !o.has "h" || (o.get "h").startsWith "-" then s.header.length else o.num "h"
  let n := if (o.get "n").startsWith "-" then s.reads.length+1 else o.num "n"
  let out := lined (s.header.take hn) (s.reads.take n)
  if s.bad != 0 && n > s.reads.length then return {out,code := 1,err := s.warn ++ "samtools head: \"" ++ p ++ "\" is truncated\n"}
  return {out,err := if n == 0 then "" else s.warn}

def strip (s : String) := if s.startsWith "^" then drop s 1 else s

def tagKeys (xs : Strs) := xs.flatMap fun t => (strip t).splitOn ","

def optionsError (c : Ctx) (o : Opts) : Option Resp := Id.run do
  let mut tag := ""
  if o.missing != "" then return some (invalid "view" o.missing)
  for (k,v) in o.opts do
    if !("bC1uhHcoUptPMXtLNrRndDqlmefFGsxBzSOT@".contains k || shared.contains k ||
        ["no-header","save-counts","region-file","rf","subsample","subsample-seed","add-flags",
        "remove-flags","keep-tag","no-PG","write-index"].contains k) then return some (invalid "view" k)
    if ["f","F","rf","G","add-flags","remove-flags"].contains k && (toFlag v).isNone then
      return some (fail ("samtools view: Unknown flag '" ++ v ++ "'\n"))
    if k == "s" && (!v.contains "." || !v.toList.all (fun ch => ch.isDigit || ch == '.')) then
      return some (fail ("samtools view: Incorrect sampling argument \"" ++ v ++ "\"\n"))
    if k == "subsample" && v != "1" && v != "0" && !v.startsWith "0." && !v.startsWith "." && !(v.startsWith "1." && nat (drop v 2) == 0) then
      return some (fail ("samtools view: Incorrect sampling argument \"" ++ v ++ "\"\n") 0)
    if (k == "N" || k == "R") && !c.exists (strip v) then
      return some (fail ("samtools view: failed to open \"" ++ strip v ++ "\" for reading: No such file or directory\n"))
    if (k == "L" || k == "region-file") && !c.exists v then
      return some (fail ("samtools view: Could not read file \"" ++ v ++ "\": No such file or directory\n"))
    if k == "d" || k == "D" then
      if v.length < 2 || (v.length > 2 && take (drop v 2) 1 != ":") then
        return some (fail ("samtools view: Invalid \"tag:value\" option: \"" ++ v ++ "\"\n"))
      if tag != "" && tag != take v 2 then
        return some (fail ("samtools view: Different tag \"" ++ tag ++ "\" was specified before: \"" ++ v ++ "\"\n"))
      tag := take v 2
      if k == "D" && !c.exists (drop v 3) then
        return some (fail ("samtools view: failed to open \"" ++ drop v 3 ++ "\" for reading: No such file or directory\n"))
    if k == "O" && !["sam","bam","cram","fastq","fasta","fq","fa"].contains ((v.toLower.splitOn ",").headD "") then
      return some (fail shortView)
  return none

def tagEdit (o : Opts) : Rec → Rec :=
  let keeps := tagKeys (o.all "keep-tag" ++ (o.all "x").filter (·.startsWith "^"))
  let rems := tagKeys ((o.all "x").filter (!·.startsWith "^"))
  let add := (toFlag (o.get "add-flags")).getD 0
  let rm := (toFlag (o.get "remove-flags")).getD 0
  fun r =>
    let f := r.flag ||| add
    let tags := r.tags.filter fun t =>
      if keeps.isEmpty then !rems.contains (take t 2) else keeps.contains (take t 2)
    {r with flag := f - (f &&& rm),tags}

def matchesRG (c : Ctx) (o : Opts) : String → Bool :=
  let groups := o.all "r" ++ (o.all "R").flatMap fun s => lines (c.read (strip s))
  let neg := (o.get "R").startsWith "^"
  fun id => (!o.has "R" && !o.has "r") || groups.contains id != neg

def predicate (c : Ctx) (o : Opts) (s : Sam) : Rec → Bool :=
  let fl := fun k => (o.all k).foldl (fun v x => v ||| (toFlag x).getD 0) 0
  let f := fl "f"
  let excl := fl "F"
  let g := fl "G"
  let any := fl "rf"
  let q := o.num "q"
  let m := o.num "m"
  let tags := o.all "d" ++ o.all "D"
  let tag := take (tags.headD "") 2
  let vals := ((o.all "d").filter (·.length > 2)).map (drop · 3) ++
      (o.all "D").flatMap fun t => lines (c.read (drop t 3))
  let names := (o.all "N").flatMap fun p => lines (c.read (strip p))
  let neg := (o.get "N").startsWith "^"
  let rg := matchesRG c o
  let libs := ((s.header.filter (·.startsWith "@RG\t")).map (·.splitOn "\t")).map fun fs => (field fs "ID:", field fs "LB:")
  let beds := bed (c.read (o.get "L" (o.get "region-file")))
  let sf := ((o.get "s" (o.get "subsample")).splitOn ".")[1]?.getD ""
  let seed := initSeed (o.num "subsample-seed" (nat (((o.get "s").splitOn ".").headD "")))
  let prob := nat sf
  let den := 10^sf.length
  fun r =>
    let id := r.tag "RG"
    let val := r.tag tag "\x01"
    r.mq >= q && r.flag &&& f == f && !r.has excl && (any == 0 || r.has any) &&
      (g == 0 || r.flag &&& g != g) && (m == 0 || cigarLen r.cigar "MISH=X" >= m) &&
      (tag == "" || (val != "\x01" && (vals.isEmpty || vals.contains val))) &&
      (if id.isEmpty then !o.has "n" else rg id) && (!o.has "l" || libs.lookup id == some (o.get "l")) &&
      (!o.has "N" || names.contains r.name != neg) &&
      ((!o.has "L" && !o.has "region-file") || inBed r beds) &&
      (prob == 0 || hashQ r.name seed * den < prob * 16777216)

def counts (n m : Nat) := "{\n    \"records_processed\" : " ++ toString n ++
  ",\n    \"records_filter_accepted\" : " ++ toString m ++
  ",\n    \"records_filter_rejected\" : " ++ toString (n-m) ++ "\n}\n"

def asSQ (index : String) : Strs := (lines index).filterMap fun l =>
  let fs := ((l.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
  match fs with
  | k :: v :: _ => some ("@SQ\tSN:" ++ k ++ "\tLN:" ++ v)
  | _ => none

def withRef (c : Ctx) (o : Opts) (s : Sam) : Sam × Resp := Id.run do
  let mut r : Resp := {}
  let mut idx := c.read (o.get "t")
  if o.has "T" then
    let p := o.get "T"
    if c.exists (p++".fai") then idx := c.read (p++".fai")
    else if !c.exists p then r := {err := "[E::fai_build3_core] Failed to open the file " ++ p ++
        " : No such file or directory\n[E::fai_path] Failed to build index file for reference file '" ++ p ++ "'\n"}
    else
      let result := Fa.run {c with cmd := "faidx",args := [p]}
      idx := str ((result.files.lookup (p++".fai")).getD [])
      r := result
  if idx != "" && s.refs.isEmpty then return (parseSam (c.read o.file) (asSQ idx),r)
  return (s,r)

def format (o : Opts) : String :=
  let fmt := (o.get "O").toLower.splitOn ","
  if o.has "O" then fmt.headD ""
  else if o.has "b" || o.has "u" || o.has "1" || (o.get "o").endsWith ".bam" then "bam"
  else if o.has "C" || (o.get "o").endsWith ".cram" then "cram"
  else "sam"

def subset (s : Sam) (c : Ctx) (o : Opts) : Except String (List Rec) := do
  let regs := o.pos.drop (if o.has "X" then 2 else 1)
  let multi := o.has "M" || o.has "P" || o.has "region-file"
  let p := o.file
  if o.has "X" && o.pos.length < 3 then throw "samtools view: Incorrect number of arguments for -X option. Aborting.\n"
  if regs.isEmpty && !multi then return s.reads
  if ![p++".bai",p++".csi",p++".crai",(p.dropEnd 4).toString++".bai"].any c.exists then
    throw (noIndex p ++ "samtools view: Random alignment retrieval only works for indexed SAM.gz, BAM or CRAM files.\n")
  if regs.isEmpty then return s.reads
  if multi then return s.reads.filter (fun r => regs.any (inRegion r))
  return regs.flatMap fun k => s.reads.filter (inRegion · k)

def view (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := viewOpts c.args
  let p := o.file
  if let some r := optionsError c o then return r
  if !c.exists p then return missing "view" p
  let (s,base) := withRef c o (loadSam p)
  if !valid s then return {base with code := 1,err := base.err ++ s.warn ++ "[main_samview] fail to read the header from \"" ++ p ++ "\".\n"}
  let count := o.has "c"
  let hdrOnly := o.has "H"
  let hdr := !count && ((o.has "h" && !o.has "no-header") || hdrOnly || format o != "sam" || o.has "write-index" || (o.get "U").endsWith ".bam")
  let h := if hdr then s.header.filter (fun h => !h.startsWith "@RG\t" || matchesRG c o (field (h.splitOn "\t") "ID:")) else []
  let header := if !hdr || o.has "no-PG" then h else pg (c.permuted o.pos) h
  let dest := o.get "o"
  let selected := if hdrOnly then Except.ok [] else subset s c o
  let .ok reads := selected | return (Resp.put {base with code := 1,err := base.err ++ (match selected with | .error e => e | _ => "")} dest (unlines header))
  let accept := predicate c o s
  let edit := tagEdit o
  let mut keep := []
  let mut rejected := []
  let mut err := base.err
  let mut code := 0
  let mut n := 0
  let mut matched := 0
  let expr := o.get "e"
  let mut invalidNum := false
  for (k,v) in [("q","mapQ"),("m","qlen")] do
    if o.has k && (o.get k).toInt?.isNone then
      invalidNum := true
      err := err ++ "samtools view: Incorrect min_" ++ v ++ " \"" ++ o.get k ++ "\"\n"
  if !invalidNum then
    for r in reads do
      n := n+1
      let mut ok := accept r
      if ok && !expr.isEmpty then
        let some v := evalExpr r expr (expr.length+1) | do
          code := 1
          err := err ++ "[E::sam_passes_filter] Couldn't process filter expression\n"
          break
        ok := truth v
      if ok then
        matched := matched+1
        if !count then keep := edit r :: keep
      else if o.has "p" && !count then
        keep := {r with flag := r.flag ||| 4, cigar := "*", mq := 0, tlen := 0} :: keep
      else if o.has "U" then rejected := r::rejected
  if !hdrOnly && code == 0 then
    err := err ++ s.warn
    if s.bad != 0 then code := 1
  if code != 0 then err := err ++ "samtools view: error reading file \"" ++ p ++ "\"\n"
  let out := if count then (if code == 0 then toString matched ++ "\n" else "") else lined header keep.reverse
  let mut result := Resp.put {base with err,code} dest out
  if o.has "U" && !count then result := result.put (o.get "U") (lined header rejected.reverse)
  if o.has "save-counts" then result := result.put (o.get "save-counts") (counts n matched)
  return result

end Aln.View
