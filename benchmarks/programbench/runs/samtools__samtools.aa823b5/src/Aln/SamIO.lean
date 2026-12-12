import Aln.Core
namespace Aln.SamIO
open Aln.Core

def valid (s : Sam) := s.bad != 0 || !s.reads.isEmpty || !s.header.isEmpty

def norm (s : String) : String :=
  if s == "*" then s else String.ofList <| s.toList.map fun x =>
    let c := x.toUpper
    if c == 'U' then 'T' else if "=ACMGRSVTWYHKDBN".contains c then c else 'N'

def fastFormat (ls : Strs) (qual : Bool) : Sam := Id.run do
  let mut name := ""
  let mut seq := ""
  let mut q := ""
  let mut inQ := false
  let mut rs := []
  for l in ls do
    if l.startsWith (if qual then "@" else ">") && (!qual || name.isEmpty || (inQ && q.length >= seq.length)) then
      if !name.isEmpty then
        rs := ({name, seq := norm seq, flag := 4, qual := if qual then q else "*"} : Rec) :: rs
      name := String.ofList (((drop l 1).toList).takeWhile (!·.isWhitespace))
      if name.endsWith "/1" || name.endsWith "/2" then name := (name.dropEnd 2).toString
      q := ""
      seq := ""
      inQ := false
    else if inQ then q := q ++ trim l
    else if qual && l.startsWith "+" then inQ := true
    else seq := seq ++ trim l
  if !name.isEmpty && (!qual || (inQ && q.length == seq.length)) then
    rs := ({name, seq := norm seq, flag := 4, qual := if qual then q else "*"} : Rec) :: rs
  return {reads := rs.reverse}

def aux (ts : Strs) : Except String Strs := do
  let mut tags := []
  for t in ts do
    if t.length < 5 then throw "[E::aux_parse] Incomplete aux field\n"
    let ty := take (drop t 3) 1
    if !(take (drop t 2) 1 == ":" && take (drop t 4) 1 == ":") then
      throw "[E::aux_parse] Incomplete aux field\n"
    if !"AiZHBfd".contains ty then throw ("[E::aux_parse] unrecognized type '" ++ ty ++ "'\n")
    let v := drop t 5
    let val := if ty == "i" then toString (int v)
               else if ty == "A" then take v 1
               else if (ty == "f" || ty == "d") && v.contains '.' then
                 let a := String.ofList ((v.toList.reverse.dropWhile (· == '0')).reverse)
                 if a.endsWith "." then (a.dropEnd 1).toString else a
               else v
    tags := (take t 5 ++ val) :: tags
  return tags.reverse

def parseRecord (refs : Strs) (cols : Strs) : Except String (Rec × String) := do
  let name :: f :: rf :: po :: mq :: cg :: mt :: mp :: tl :: seq :: qual :: auxs := cols
    | throw ""
  let some flag := parseNum f | throw ""
  let some pos := po.toNat? | throw ""
  let some mapq := mq.toNat? | throw ""
  let some mpos := mp.toNat? | throw ""
  let some tlen := tl.toInt? | throw ""
  if flag >= 65536 || mapq > 255 then throw "[E::sam_parse1] number outside allowed range\n"
  let mut ref := rf
  let mut mate := if mt == "=" then rf else mt
  let mut warn := ""
  let mut fl := flag
  if ref != "*" then
    if refs.isEmpty then throw "[E::sam_parse1] no SQ lines present in the header\n"
    if !refs.contains ref then
      warn := "[W::sam_parse1] unrecognized reference name \"" ++ ref ++ "\"; treated as unmapped\n"
      ref := "*"
    else if pos == 0 then
      warn := "[W::sam_parse1] mapped query cannot have zero coordinate; treated as unmapped\n"
      ref := "*"
  if ref == "*" then fl := fl ||| 4
  if cg == "*" then
    if !bit fl 4 then
      warn := warn ++ "[W::sam_parse1] mapped query must have a CIGAR; treated as unmapped\n"
      fl := fl ||| 4
  else
    if !(cg.toList.headD ' ').isDigit then
      throw ("[E::parse_cigar] CIGAR length invalid at position 1 (" ++ tabs (cols.drop 5) ++ ")\n")
    if (cg.toList.getLast?.getD ' ').isDigit || cg.toList.any (fun c => !c.isDigit && !"MIDNSHP=XB".contains c) then
      throw "[E::parse_cigar] Unrecognized CIGAR operator\n"
    if seq != "*" && cigarLen cg "MIS=X" != seq.length then
      throw "[E::sam_parse1] CIGAR and query sequence are of different length\n"
  if mate != "*" then
    if !refs.contains mate then
      warn := warn ++ "[W::sam_parse1] unrecognized mate reference name \"" ++ mate ++ "\"; treated as unmapped\n"
      mate := "*"
    else if mpos == 0 then
      warn := warn ++ "[W::sam_parse1] mapped mate cannot have zero coordinate; treated as unmapped\n"
      mate := "*"
    else if mate == ref then mate := "="
  if qual != "*" && qual.length != (if seq == "*" then 0 else seq.length) then
    throw "[E::sam_parse1] SEQ and QUAL are of different length\n"
  let tags ← aux auxs
  return ({name, flag := fl, ref, pos, mq := mapq, cigar := cg, mate, mpos, tlen, seq := norm seq, qual, tags},warn)

def parseSam (s : String) (fallback : Strs := []) : Sam := Id.run do
  let ls := lines s
  let fst := ls.headD ""
  if fst.startsWith ">" then return fastFormat ls false
  if fst.startsWith "@" && !fst.contains '\t' && (ls[2]?.getD "").startsWith "+" then return fastFormat ls true
  let hdr := ls.takeWhile (·.startsWith "@")
  if hdr.isEmpty then
    let cols := fst.splitOn "\t"
    if cols.length < 11 || (parseNum (cols[1]?.getD "")).isNone then return {}
  let mut seen : Strs := []
  for l in hdr do
    if !["@HD","@SQ","@RG","@PG","@CO"].contains (take l 3) || take (drop l 3) 1 != "\t" then return {}
    if l.startsWith "@SQ" then
      let fs := l.splitOn "\t"
      let id := field fs "SN:"
      let err := "[E::sam_hrecs_update_hashes] "
      if id == "" then return {warn := err ++ "Header includes @SQ line with no SN: tag\n"}
      if field fs "LN:" == "" then return {warn := err ++ "Header includes @SQ line \"" ++ id ++ "\" with no LN: tag\n"}
      if seen.contains id then return {warn := err ++ "Duplicate entry \"" ++ id ++ "\" in sam header\n"}
      seen := id::seen
  let header := if seen.isEmpty then hdr ++ fallback else hdr
  let refs := refsOf header
  let names := refs.map Prod.fst
  let mut reads : List Rec := []
  let mut warn := ""
  let mut bad := 0
  let mut i := hdr.length
  for l in ls.drop i do
    i := i+1
    match parseRecord names (l.splitOn "\t") with
    | .ok (r,w) =>
      reads := r::reads
      warn := warn ++ w
    | .error why =>
      bad := i
      warn := warn ++ why ++ (if i == 1 then "" else "[W::sam_read1_sam] Parse error at line " ++ toString i ++ "\n")
      break
  return {header, refs, reads := reads.reverse, warn, bad}

def missing (cmd p : String) :=
  fail (openErr p ++ "samtools " ++ cmd ++ ": failed to open \"" ++ p ++ "\" for reading: No such file or directory\n")

def noIndex (p : String) := "[E::idx_find_and_load] Could not retrieve index file for '" ++ p ++ "'\n"
def lined (h : Strs) (rs : List Rec) := unlines h ++ unlines (rs.map Rec.line)

end Aln.SamIO
