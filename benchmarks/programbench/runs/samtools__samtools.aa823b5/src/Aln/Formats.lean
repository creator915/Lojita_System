import LojitaCtx.Posix.Types
import Aln.Core
import Aln.SamIO
import Aln.View
import Aln.Order
import Aln.Bam
import Aln.Deflate
import Aln.Inflate
import Aln.Stats
namespace Aln.Formats
open LojitaCtx.Posix Aln.Core

def block (bs : Bytes) (level : Nat) : Bytes :=
  let deflated := Deflate.encode bs level
  [31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0] ++ Bam.le 2 (25+deflated.length) ++
    deflated ++ Bam.word (Stats.crc32 bs).toNat ++ Bam.word bs.length

def eof : Bytes := [31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0,27,0,3,0,0,0,0,0,0,0,0,0]

def blocks (bs : Bytes) (level : Nat) : Bytes := Id.run do
  let mut pending := bs
  let mut result := []
  for _ in [:bs.length/65280+1] do
    if pending.isEmpty then break
    result := block (pending.take 65280) level :: result
    pending := pending.drop 65280
  return result.reverse.flatten

def pack (s : Sam) (level : Nat) (before : Option (List Rec)) :=
  let (h,d) := Bam.encode s before
  blocks h level ++ blocks d level ++ eof

def load (c : Ctx) (p : String) : Sam :=
  let b := (c.raw p).getD []
  if b.take 4 == Bam.magic then Bam.decode b
  else if b.take 4 == bytes "CRAM" then {warn := "samtools: CRAM input is not supported in this build\n", bad := 1}
  else SamIO.parseSam (str b)

def prepare (c : Ctx) : Ctx :=
  {c with files := c.files.map (fun (p,bs) => (p,Inflate.gunzip bs))}

def formatOptions (c : Ctx) :=
  match c.cmd with
  | "view" => View.viewOpts c.args
  | "sort" => Order.opts c
  | "collate" => parse c.args "olrn@" ["output-fmt","output-fmt-option"] [("output-fmt","O")]
  | _ => parse c.args "O@o" ["output-fmt-option","verbosity"] [("output-fmt","O"),("output","o")]

def asFast (s : Sam) (q : Bool) :=
  unlines (s.reads.flatMap fun r =>
    let seq := if r.seq == "*" then "" else if r.has 16 then revComp r.seq else r.seq
    let qual := if r.qual == "*" then String.ofList (List.replicate seq.length 'B') else
                if r.has 16 then String.ofList r.qual.toList.reverse else r.qual
    [(if q then "@" else ">") ++ r.name, seq] ++ if q then ["+",qual] else [])

def encoding (cmd : String) (o : Opts) (path : String) : String :=
  if o.has "O" then ((o.get "O").toLower.splitOn ",").headD ""
  else if cmd == "view" && (o.has "b" || o.has "u" || o.has "1") then "bam"
  else if (cmd == "view" && o.has "C") || path.endsWith ".cram" then "cram"
  else if path.endsWith ".sam" || path.endsWith ".sam.gz" then "sam"
  else if path.endsWith ".bam" then "bam"
  else if ["sort","fixmate","merge","collate","markdup","split","cat","reheader"].contains cmd then "bam"
  else if cmd == "depad" && !o.has "s" then "bam"
  else if cmd == "calmd" && (o.has "b" || o.has "u") then "bam" else "sam"

def convert (before : Option (List Rec)) (cmd : String) (o : Opts) (p : String) (b : Bytes) : Bytes := Id.run do
  if (cmd == "markdup" && !(str b).startsWith "@") || p.endsWith ".fai" || p.endsWith ".csi" || p.endsWith ".bai" || p == o.get "save-counts" "/" then return b
  let fmt := encoding cmd o p
  let opt := (o.get "O").splitOn "," ++ o.all "output-fmt-option"
  let level := (field opt "level=").toNat?.getD
      (if o.has "u" then 0 else if cmd == "view" && o.has "1" then 1 else if cmd == "sort" then o.num "l" 6 else 6)
  match fmt with
  | "bam" => return pack (SamIO.parseSam (str b)) level before
  | "fa" | "fasta" | "fq" | "fastq" => return bytes (asFast (SamIO.parseSam (str b)) (fmt.endsWith "q"))
  | _ =>
    if p.endsWith ".gz" || field opt "level=" != "" then return blocks b level ++ eof
    return b

def finish (c : Ctx) (r : Resp) : Resp := Id.run do
  if !["sort","view","merge","collate","markdup","split","cat","reheader","calmd","depad","reset","fixmate","import","addreplacerg"].contains c.cmd then
    if ["fasta","fastq","faidx","fqidx"].contains c.cmd then
      return {r with files := r.files.map fun (p,b) => (p,if p.endsWith ".gz" then blocks b 6 ++ eof else b)}
    return r
  let o := formatOptions c
  if c.cmd == "view" && o.has "c" then return r
  if encoding c.cmd o "-" == "cram" || r.files.any (fun (p,_) => encoding c.cmd o p == "cram") then
    if r.code != 0 then return {r with files := [], out := ""}
    return fail ("samtools " ++ c.cmd ++ ": CRAM output is not supported in this build\n")
  let before := if c.cmd == "calmd" && encoding c.cmd o "-" == "bam" then
      some (load c o.file).reads else none
  let files := r.files.map fun (p,b) => (p,convert before c.cmd o p b)
  let emptyOutput := r.code == 0 && !o.has "o" && r.files.isEmpty && c.cmd == "view"
  let emptyEOF := c.cmd == "fixmate" && r.err.startsWith "[bam_mating_core]" && o.pos[1]? == some "-"
  if !r.out.isEmpty || emptyOutput then
    return {r with out := "", files := ("-",convert before c.cmd o "-" (bytes r.out))::files}
  if emptyEOF && encoding c.cmd o "-" == "bam" then return {r with files := ("-",eof)::files}
  return {r with files}

end Aln.Formats
