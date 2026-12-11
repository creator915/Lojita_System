import Stk.Types
namespace Stk.Cli
open Stk.Types

def mainUsage := "\nUsage:   seqtk <command> <arguments>\nVersion: 1.5-r133\n\nCommand: seq       common transformation of FASTA/Q\n         size      report the number sequences and bases\n         comp      get the nucleotide composition of FASTA/Q\n         sample    subsample sequences\n         subseq    extract subsequences from FASTA/Q\n         fqchk     fastq QC (base/quality summary)\n         mergepe   interleave two PE FASTA/Q files\n         split     split one file into multiple smaller files\n         trimfq    trim FASTQ using the Phred algorithm\n\n         hety      regional heterozygosity\n         gc        identify high- or low-GC regions\n         mutfa     point mutate FASTA at specified positions\n         mergefa   merge two FASTA/Q files\n         famask    apply a X-coded FASTA to a source FASTA\n         dropse    drop unpaired from interleaved PE FASTA/Q\n         rename    rename sequence names\n         randbase  choose a random base from hets\n         cutN      cut sequence at long N\n         gap       get the gap locations\n         listhet   extract the position of each het\n         hpc       homopolyer-compressed sequence\n         telo      identify telomere repeats in asm or long reads\n\n"

def options (c : String) (args : List String) (inOrder : Bool := false) : Opts :=
  match c with
  | "seq" => parseWith c "acrxACNRSUV12" "flnqsFLMQX" inOrder args {}
  | "comp" => parseWith c "u" "r" inOrder args {}
  | "sample" => parseWith c "2" "s" inOrder args {}
  | "subseq" => parseWith c "st" "l" inOrder args {}
  | "fqchk" => parseWith c "" "q" inOrder args {}
  | "split" => parseWith c "" "ln" inOrder args {}
  | "trimfq" => parseWith c "" "belqL" inOrder args {}
  | "hety" => parseWith c "m" "tw" inOrder args {}
  | "gc" => parseWith c "w" "flx" inOrder args {}
  | "famask" => parseWith c "" "" inOrder args {}
  | "mergefa" => parseWith c "himr" "q" inOrder args {}
  | "cutN" =>
    let o := parseWith c "g" "np" inOrder args {}
    if o.err.isEmpty then o else {o with err := (o.err.splitOn "\n").head!.append "\n"}
  | "gap" => parseWith c "" "l" inOrder args {}
  | "telo" => parseWith c "P" "dmps" inOrder args {}
  | _ => {pos := args}

def isCmd (c : String) : Bool := ["seq","size","comp","sample","subseq","fqchk","mergepe","split","trimfq","hety","gc","mutfa","mergefa","famask","dropse","rename","randbase","cutN","gap","listhet","hpc","telo","hrun","kfreq"].contains c

def inputPaths (c : String) (o : Opts) (terminal : Bool) : List String := Id.run do
  let p := o.pos
  if !isCmd c then return []
  if c == "cutN" && !o.err.isEmpty then return []
  if ["subseq","mutfa","famask","mergefa","mergepe"].contains c then
    if p.length < 2 then return []
    if c == "subseq" || c == "mutfa" then return [o.path 1,o.path]
    return [o.path,o.path 1]
  if c == "sample" && p.length < 2 then return []
  if c == "split" || c == "kfreq" then return (p[1]?).toList
  let extra := if c == "seq" then (o.flags.lookup 'M').toList else
    if c == "comp" then (o.flags.lookup 'r').toList else []
  if let some path := p.head? then return extra ++ [path]
  if !terminal && ["seq","size","comp","dropse","rename","hpc","telo"].contains c then return extra ++ ["-"]
  return []

end Stk.Cli
