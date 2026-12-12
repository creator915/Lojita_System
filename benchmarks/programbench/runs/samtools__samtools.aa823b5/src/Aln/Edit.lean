import Aln.Core
import Aln.Usage
namespace Aln.Edit
open Aln.Core

private def emit (c : Ctx) (o : Opts) (s : Sam) (h : Strs) (rs : List Rec) : Resp :=
  let h := if o.has "no-PG" || (c.cmd == "reheader" && o.has "P") then h else
    if c.cmd == "reset" then (pg c h).map fun l => if h.contains l then l else l.replace "\tVN:5855b7e\t" "\t"
    else if c.cmd == "addreplacerg" && o.has "r" then pg c h.dropLast ++ h.drop (h.length-1)
    else pg c h
  let err := s.warn ++ if s.bad == 0 then "" else "samtools " ++ c.cmd ++ ": error reading input file\n"
  Resp.put { err, code := if s.bad == 0 then 0 else 1 } (o.get "o")
    (unlines h ++ unlines (rs.map Rec.line))

private def isRG (h : String) := h.startsWith "@RG\t"
private def rgId (h : String) := field (h.splitOn "\t") "ID:"

private def rgHeader (o : Opts) (header : Strs) : Except String (String × Strs) := do
  let old := header.filter isRG
  let mode := o.get "m" "overwrite_all"
  if mode != "overwrite_all" && mode != "orphan_only" then
    throw ("Invalid mode: " ++ mode ++ "\n")
  if o.has "r" && o.has "R" then
    throw "The -r and -R options are mutually exclusive.\n"
  let prune := mode == "overwrite_all"
  if !o.has "r" then
    let id := o.get "R" (rgId (old.headD ""))
    if id == "" then
      throw "No RG specified on command line or in existing header.\n"
    if !old.any (fun x => rgId x == id) then
      throw "RG ID supplied does not exist in header. Supply full @RG line with -r instead?\n"
    return (id, header.filter fun x => !prune || !isRG x || rgId x == id)
  let raw := (tabs (o.all "r")).replace "\\t" "\t"
  let line := if isRG raw then raw else "@RG\t" ++ raw
  let id := rgId line
  if id == "" then throw "[parse_args] Missing ID in supplied RG line.\n"
  let same := fun x => isRG x && rgId x == id
  if header.any same && !o.has "w" then
    throw ("[init] RG line with ID:" ++ id ++ " already present in the header. Use -w to overwrite.\n")
  let kept := header.filter fun x => !(if prune then isRG x else same x)
  return (id, kept ++ [line])

private def addGroup (c : Ctx) (o : Opts) (s : Sam) : Resp :=
  match rgHeader o s.header with
  | .error e => fail e
  | .ok (id, h) =>
    let orphan := o.get "m" == "orphan_only"
    let rs := s.reads.map fun r =>
      if orphan && r.tags.any (·.startsWith "RG:") then r
      else { r with tags := (r.tags.filter fun t => !t.startsWith "RG:") ++ ["RG:Z:" ++ id] }
    emit c o s h rs

private def keys (o : Opts) (k : String) := (o.all k).flatMap (·.splitOn ",")

private def resetTags : Strs :=
  ["AS","CC","CG","CP","H0","H1","H2","HI","IH","MC","MD","MQ","NM","SA","SM","TC","UQ",
   "NH","OA","OC","OP","PQ","PT","Q2","R2","S2","ms","ct"]

private def resetHD (x : String) : String :=
  if !x.startsWith "@HD\t" then x else
  tabs ((x.splitOn "\t").filterMap fun f =>
    if f.startsWith "SO:" then none
    else if f.startsWith "SS:" || f.startsWith "GO:" then none
    else some f)

private def reset (c : Ctx) (o : Opts) (s : Sam) : Resp := Id.run do
  let exclude := keys o "x"
  let keep := keys o "keep-tag"
  let invert := (exclude.headD "").startsWith "^"
  let excl := if invert then drop (exclude.headD "") 1 :: exclude.drop 1 else exclude
  if (excl ++ keep).any (·.length != 2) then
    return fail "samtools reset: Invalid tag name\n"
  let retain := fun (t : String) =>
    let k := take t 2
    if keep.contains k then true
    else if invert then excl.contains k
    else !resetTags.contains k && !excl.contains k
  let h := s.header.filterMap fun x =>
    if x.startsWith "@SQ\t" || (o.has "no-RG" && isRG x) ||
       (o.has "remove-PG" && x.startsWith "@PG\t") ||
       (o.has "remove-CO" && x.startsWith "@CO\t") then none
    else some (resetHD x)
  let h := if h.any (·.startsWith "@HD\t") then h else "@HD\tVN:1.6" :: h
  let rs := s.reads.filterMap fun r =>
    if r.has 0x900 then none else
    let f := (r.flag &&& 0x2c1) ||| (if r.has 1 then 12 else 4)
    some ({ name := r.name, flag := f, tags := r.tags.filter retain,
            seq := if r.has 16 then revComp r.seq else r.seq,
            qual := if r.has 16 then String.ofList r.qual.toList.reverse else r.qual } : Rec)
  return emit c o s h rs

-- A mate's record is located at the other end when only one end is placed.
private def clearBits (v m : Nat) := v - (v &&& m)

private def score (r : Rec) : Nat :=
  if r.qual == "*" then 255 * r.len else
  r.qual.toList.foldl (fun n ch =>
    let q := ch.toNat - 33
    if q >= 15 then n + q else n) 0

private def ctPart (r : Rec) :=
  (if r.has 64 then "1" else "2") ++ (if r.has 16 then "R" else "F") ++ r.cigar

private def isFR (l r : Rec) :=
  l.ref == r.ref && !l.has 4 && !r.has 4 && !l.has 16 && r.has 16

private def link (o : Opts) (a b : Rec) (len : Int) (proper : Bool) (ct : String) : Rec := Id.run do
  let f := clearBits (a.flag ||| 1) (if proper || o.has "p" then 40 else 42)
  let f := f ||| (if b.has 4 then 8 else 0) ||| (if b.has 16 then 32 else 0)
  let mut ts := a.tags.filter fun t =>
    !t.startsWith "MC:" && !t.startsWith "MQ:" &&
    !(o.has "m" && t.startsWith "ms:") && !(o.has "c" && t.startsWith "ct:")
  if !b.has 4 then ts := ts ++ ["MQ:i:" ++ toString b.mq]
  if !a.has 4 || !b.has 4 then ts := ts ++ ["MC:Z:" ++ b.cigar]
  if ct != "" then ts := ts ++ ["ct:Z:" ++ ct]
  if o.has "m" then ts := ts ++ ["ms:i:" ++ toString (score b)]
  return { a with
           flag := f, tlen := len, mpos := b.pos, tags := ts,
           mate := if b.ref == a.ref && b.ref != "*" then "=" else b.ref }

private def pair (o : Opts) (a b : Rec) : Rec × Rec :=
  let a := if a.has 4 && !b.has 4 then { a with ref := b.ref, pos := b.pos } else a
  let b := if b.has 4 && !a.has 4 then { b with ref := a.ref, pos := a.pos } else b
  let first := a.pos <= b.pos
  let (l,r) := if first then (a,b) else (b,a)
  let both := l.ref == r.ref && !l.has 4 && !r.has 4
  let len : Int := if both then Int.ofNat (max l.last r.last + 1 - l.pos) else 0
  let ct := if both && o.has "c" then
    ctPart l ++ toString (Int.ofNat r.pos - l.last - 1) ++ "T" ++ ctPart r else ""
  let left := link o l r len (isFR l r) ct
  let right := link o r l (-len) (isFR l r) ""
  if first then (left,right) else (right,left)

private def single (a : Rec) : Rec :=
  let f := clearBits a.flag 34
  { a with
    flag := f, mate := "*", mpos := 0, tlen := 0,
    tags := a.tags.filter fun t => !t.startsWith "MC:" && !t.startsWith "MQ:" }

private def sanitize (o : Opts) (refs : List (String × Nat)) (a : Rec) : Rec := Id.run do
  let z := (o.get "z" "on").splitOn ","
  let use := fun (v : String) => z.contains "on" || z.contains "all" || z.contains v
  let mut r := a
  if use "pos" && a.pos > (refs.lookup a.ref).getD a.pos then
    r := { r with ref := "*", pos := 0 }
  if use "unmap" && (r.ref == "*" || r.pos == 0 || r.cigar == "*") then
    r := { r with flag := r.flag ||| 4 }
  if r.has 4 then
    if use "mqual" then r := { r with mq := 0 }
    if use "cigar" then r := { r with cigar := "*" }
    if use "aux" then
      r := { r with tags := r.tags.filter fun t => !["NM","MD","CG","SM"].contains (take t 2) }
  return r

-- Repair primary entries in place, preserving intervening records and their order.
private def fixGroup (o : Opts) (rs : List Rec) : List Rec := Id.run do
  let prim := rs.filter fun r => !r.has 0x900
  let mut updated := match prim with
    | [] => []
    | [a] => [single a]
    | a :: b :: rest =>
      let p := pair o a b
      p.1 :: p.2 :: rest
  let mut out := []
  for r in rs do
    let q := if r.has 0x900 then r else updated.headD r
    if !r.has 0x900 then updated := updated.drop 1
    if !(o.has "r" && q.has 0x104) then out := q :: out
  return out.reverse

private def fixmate (c : Ctx) (o : Opts) (s : Sam) : Resp := Id.run do
  if s.header.any (fun h => h.startsWith "@HD\t" && field (h.splitOn "\t") "SO:" == "coordinate") then
    return fail "[bam_mating_core] ERROR: Coordinate sorted, require grouped/sorted by queryname.\n"
  let mut group : List Rec := []
  let mut result := []
  for r in s.reads do
    if !group.isEmpty && (group.headD r).name != r.name then
      result := (fixGroup o group.reverse).reverse ++ result
      group := []
    group := sanitize o s.refs r :: group
  return emit c o s s.header (result.reverse ++ fixGroup o group.reverse)

private def reheader (c : Ctx) (o : Opts) (loadSam : String → Sam) : Resp := Id.run do
  if o.has "c" then return fail "samtools reheader: external commands are not supported\n"
  let [hp,p] := o.pos | return fail "Usage: samtools reheader <in.header.sam> <in.bam>\n"
  if !c.exists hp then return fail (openErr hp ++ "Failed to open the header file '" ++ hp ++ "'.\n")
  if !c.exists p then return fail (openErr p ++ "Failed to open the file '" ++ p ++ "'.\n")
  if !(p.endsWith ".bam" || ((c.raw p).getD []).take 4 == bytes "BAM\x01") then
    return fail ("samtools reheader: input file '" ++ p ++ "' must be BAM or CRAM\n")
  if o.has "i" then return fail "samtools reheader: in-place editing only works on CRAM files\n"
  let h := (loadSam hp).header
  if h.isEmpty then return fail ("Failed to read the header from '" ++ hp ++ "'.\n")
  let s := loadSam p
  let mapping := (s.refs.map Prod.fst).zip ((refsOf h).map Prod.fst)
  let rename := fun x => (mapping.lookup x).getD x
  return emit c o s h (s.reads.map fun r => { r with ref := rename r.ref, mate := rename r.mate })

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let (args, flags) := match c.cmd with
    | "addreplacerg" => ("rRmo", "wu")
    | "reset" => ("ox", "u")
    | "fixmate" => ("z", "rpcmMu")
    | "reheader" => ("c", "iP")
    | _ => ("", "")
  let global := ["input-fmt","input-fmt-option","output-fmt","output-fmt-option","reference","verbosity"]
  let o := parse c.args (args ++ "O@") (global ++ ["keep-tag"])
    [("threads","@"),("output","o"),("remove-tag","x"),("sanitize","z")]
  let c := c.permuted o.pos
  let label := "samtools " ++ c.cmd ++ ": "
  if o.missing != "" then return fail (label ++ "option requires an argument -- '" ++ o.missing ++ "'\n")
  for (k,_) in o.opts do
    if !(global ++ ["no-PG","write-index","no-RG","remove-PG","remove-CO","keep-tag"]).contains k &&
        !(k.length == 1 && (args ++ flags ++ "O@").contains k) then
      return fail (label ++ "unrecognized option '--" ++ k ++ "'\n")
  if c.cmd == "reheader" then return reheader c o loadSam
  let fix := c.cmd == "fixmate"
  if fix && o.pos.length != 2 then return fail (Usage.usage "fixmate")
  if !fix && o.pos.length > 1 then return fail (label ++ "too many arguments\n")
  let p := o.file
  if !c.exists p then
    return fail (openErr p ++ if fix then "samtools fixmate: Cannot read input file\n"
      else label ++ "failed to open \"" ++ p ++ "\": No such file or directory\n")
  if c.cmd == "reset" && (c.raw p).getD [] == [] then return fail "Failed to read header from file!\n"
  if (c.raw p).getD [] == [] then return fail (label ++ "failed to read header from \"" ++ p ++ "\"\n")
  let s := loadSam p
  match c.cmd with
  | "addreplacerg" => return addGroup c o s
  | "reset" => return reset c o s
  | "fixmate" => return fixmate c { o with opts := ("o",o.pos[1]?.getD "-") :: o.opts } s
  | _ => return fail (label ++ "unsupported command\n")

end Aln.Edit
