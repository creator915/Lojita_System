import Aln.Core
namespace Aln.Compare
open Aln.Core

private def references (s : String) : List (String × Array Char) := Id.run do
  let mut result := []
  let mut name := ""
  let mut seq := #[]
  for line in lines s do
    if line.startsWith ">" then
      if name != "" then result := (name, seq) :: result
      name := String.ofList ((trim (drop line 1)).toList.takeWhile (!·.isWhitespace))
      seq := #[]
    else
      for ch in line.toList do
        if !ch.isWhitespace then seq := seq.push ch.toUpper
  if name != "" then result := (name, seq) :: result
  return result.reverse

-- Separate zero-based cursors; skipped regions, padding and insertions do
-- not end a run of matches in MD.
private def scan (r : Rec) (ref : Array Char) (mark : Bool) : String × Nat × String := Id.run do
  let mut q := r.seq.toList.toArray
  let mut i := 0
  let mut j := r.pos - 1
  let mut nm := 0
  let mut md := ""
  let mut matchesSoFar := 0
  for (n, op) in cigarOps r.cigar do
    if "M=X".contains op then
      let len := min n (min (ref.size - j) (q.size - i))
      for _ in [0:len] do
        let a := q[i]?.getD 'N'
        let b := ref[j]?.getD 'N'
        if a == '=' || (a == b && a != 'N') then
          matchesSoFar := matchesSoFar + 1
          if mark then q := q.setIfInBounds i '='
        else
          md := (md ++ toString matchesSoFar).push b
          matchesSoFar := 0
          nm := nm + 1
        i := i + 1
        j := j + 1
      if len < n then break
    else if op == 'D' then
      md := md ++ toString matchesSoFar ++ "^" ++ String.ofList (ref.extract j (j+n)).toList
      matchesSoFar := 0
      nm := nm + n
      j := j + n
      if j > ref.size then break
    else if op == 'N' then j := j + n
    else if op == 'S' then i := i + n
    else if op == 'I' then
      i := i + n
      nm := nm + n
  return (if mark then String.ofList q.toList else r.seq, nm, md ++ toString matchesSoFar)

-- Preserve an unchanged field in place, append new or corrected fields.
private def update (r : Rec) (ref : Array Char) (mark quiet : Bool) : Rec × String := Id.run do
  let (seq, nm, md) := scan r ref mark
  let mut tags := r.tags
  let mut err := ""
  for (key, ty, value) in [("NM", "i", toString nm), ("MD", "Z", md)] do
    let pre := key ++ ":"
    if let some raw := tags.find? (·.startsWith pre) then
      let old := drop raw 5
      if old.toUpper == value then continue
      if !quiet then
        let quote := if ty == "Z" then "'" else ""
        err := err ++ "[bam_fillmd1] different " ++ key ++ " for read '" ++ r.name ++ "': " ++
          quote ++ old ++ quote ++ " -> " ++ quote ++ value ++ quote ++ "\n"
      tags := tags.erase raw
    tags := tags ++ [pre ++ ty ++ ":" ++ value]
  return ({ r with seq, tags }, err)

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let opts := parse c.args "@" ["input-fmt-option", "output-fmt", "output-fmt-option",
    "reference", "threads", "verbosity"]
  let p :: fasta :: _ := opts.pos | return { code := 1 }
  if !c.exists p && p != "-" then
    return fail (openErr p ++ "samtools calmd: Failed to open input file '" ++ p ++
      "': No such file or directory\n")
  let sam := loadSam p
  let h := if opts.has "no-PG" then sam.header else pg c sam.header
  if !c.exists fasta then
    return { code := 1, out := unlines h, err :=
      "[E::fai_build3_core] Failed to open the file " ++ fasta ++ " : No such file or directory\n" ++
      "samtools calmd: Failed to open reference file '" ++ fasta ++ "': No such file or directory\n" }
  let refs := references (c.read fasta)
  let quiet := opts.has "Q"
  let mark := opts.has "e"
  let mut out := h.reverse
  let mut err := ""
  let mut skipped := 0
  for read in sam.reads do
    let r := { read with seq := read.seq.toUpper }
    if r.has 4 || r.ref == "*" then
      out := r.line :: out
      continue
    let some ref := refs.lookup r.ref | do
      if opts.num "verbosity" 3 >= 3 then
        err := err ++ "[W::fai_get_val] Reference " ++ r.ref ++ " not found in FASTA file, returning empty sequence\n"
      err := err ++ "[bam_fillmd] fail to find sequence '" ++ r.ref ++ "' in the reference.\n"
      out := r.line :: out
      continue
    if r.len == 0 then
      skipped := skipped + 1
      if !quiet then
        err := err ++ "[bam_fillmd1] no sequence in alignment record for '" ++ r.name ++ "' at " ++
          r.ref ++ ":" ++ toString r.pos ++ ", skipped\n"
      out := r.line :: out
      continue
    let (result, warn) := update r ref mark quiet
    out := result.line :: out
    err := err ++ warn
  err := err ++ sam.warn
  if sam.bad != 0 then
    return { code := 1, out := unlines out.reverse, err := err ++ "samtools calmd: failed to read from input file '" ++ p ++ "'\n" }
  if skipped != 0 then
    err := err ++ "[bam_fillmd1] WARNING: " ++ toString skipped ++
      " records skipped as they did not have query sequences\n"
  return { out := unlines out.reverse, err }

end Aln.Compare
