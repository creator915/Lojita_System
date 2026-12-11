import Std.Data.HashMap.Basic
namespace Stk.Types

structure Rec where
  name : String := ""
  comment : String := ""
  seq : String := ""
  qual : String := ""
  deriving Inhabited, Repr

def cstr (s : String) : String :=
  if s.contains (Char.ofNat 0) then String.ofList (s.toList.takeWhile (· != Char.ofNat 0)) else s

def header (r : Rec) : String := cstr r.name ++ (if r.comment.isEmpty then "" else " " ++ cstr r.comment)

def byteSpace (c : Char) : Bool := c == ' ' || (9 <= c.toNat && c.toNat <= 13)
def stripLineCR (l : String) (preceding : Bool := false) : String :=
  if l.endsWith "\r" && (preceding || l != "\r") then (l.dropSuffix "\r").toString else l

def linesOf (s : String) : List String :=
  ((s.splitOn "\n").map fun l => (l.dropSuffix "\r").toString)

def wordsOf (s : String) : List String :=
  ((s.toList.splitOnP byteSpace).filterMap fun cs => if cs.isEmpty then none else some (String.ofList cs))

def named (s : String) : Rec :=
  let cs := s.toList.drop 1
  let n := cs.takeWhile (fun c => !byteSpace c)
  { name := cstr (String.ofList n), comment := stripLineCR (String.ofList (cs.drop (n.length + 1))) }

def parseLines : List String → Option Rec → Option Nat → List Rec → List Rec
  | [], some r, none, acc => (r :: acc).reverse
  | [], _, _, acc => acc.reverse
  | l::ls, none, _, acc =>
    let t := l.toList.dropWhile (fun c => c != '>' && c != '@')
    if t.isEmpty || (ls.isEmpty && t.length == 1) then parseLines ls none none acc
    else parseLines ls (some (named (String.ofList t))) none acc
  | l::ls, some r, none, acc =>
    if l.startsWith ">" || l.startsWith "@" then
      if ls.isEmpty && l.length == 1 then (r :: acc).reverse else
      parseLines ls (some (named l)) none (r :: acc)
    else if l.startsWith "+" then parseLines ls (some r) (some r.seq.length) acc
    else parseLines ls (some {r with seq := r.seq ++ stripLineCR l (!r.seq.isEmpty)}) none acc
  | l::ls, some r, some n, acc =>
    let l := stripLineCR l (!r.qual.isEmpty)
    let rr := {r with qual := r.qual ++ l}
    if l.length > n then acc.reverse
    else if l.length == n then parseLines ls none none (rr::acc)
    else parseLines ls (some rr) (some (n-l.length)) acc

def records (s : String) : List Rec := parseLines (s.splitOn "\n") none none []

def wrapLine (s : String) (w : Nat) : String := Id.run do
  if w == 0 then return cstr s ++ "\n"
  let mut out := ""
  let mut col := 0
  for c in s.toList do
    out := out.push c
    col := col + 1
    if col == w then
      out := out.push '\n'
      col := 0
  if col != 0 then out := out.push '\n'
  return out

def render (r : Rec) (width : Nat := 0) : String :=
  let q := !r.qual.isEmpty
  (if q then "@" else ">") ++ header r ++ "\n" ++ wrapLine r.seq width ++
    (if q then "+\n" ++ wrapLine r.qual width else "")

def complement (c : Char) : Char :=
  let u := match c.toUpper with
    | 'A' => 'T' | 'T' | 'U' => 'A' | 'C' => 'G' | 'G' => 'C'
    | 'R' => 'Y' | 'Y' => 'R' | 'M' => 'K' | 'K' => 'M'
    | 'B' => 'V' | 'V' => 'B' | 'H' => 'D' | 'D' => 'H'
    | x => x
  if c.isLower then u.toLower else u

def revcomp (s : String) : String := String.ofList (s.toList.reverse.map complement)

def ntMask (c : Char) : Nat :=
  match c.toUpper with
  | 'A' => 1 | 'C' => 2 | 'M' => 3 | 'G' => 4 | 'R' => 5 | 'S' => 6
  | 'V' => 7 | 'T' => 8 | 'W' => 9 | 'Y' => 10 | 'H' => 11 | 'K' => 12
  | 'D' => 13 | 'B' => 14 | _ => 15

structure Inputs where
  data : List (String × String) := []
  tty : Bool := false
  deriving Inhabited

def Inputs.get (fs : Inputs) (p : String) : Option String := fs.data.lookup p

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  files : List (String × String) := []
  deriving Inhabited, Repr

def failure (s : String) : Result := {err := s, code := 1}

def openFail (c : String) : Result := failure ("[E::stk_" ++ c ++ "] failed to open the input file/stream.\n")

structure Opts where
  pos : List String := []
  flags : List (Char × String) := []
  err : String := ""
  deriving Inhabited, Repr

def Opts.has (o : Opts) (k : Char) : Bool := o.flags.any (fun e => e.1 == k)
def Opts.val (o : Opts) (k : Char) (d : String := "") : String := (o.flags.lookup k).getD d
def Opts.path (o : Opts) (i : Nat := 0) : String := o.pos[i]?.getD "-"

def argChars (cmd simple valued : String) (nxt : Option String) :
    List Char → Opts → Opts × Bool
  | [], o => (o,false)
  | k::ks, o =>
    if valued.contains k then
      match ks, nxt with
      | [], some n => ({o with flags := (k,n)::o.flags},true)
      | [], none => ({o with err := o.err ++ cmd ++ ": option requires an argument -- '" ++ String.singleton k ++ "'\n"},false)
      | _, _ => ({o with flags := (k,String.ofList ks)::o.flags},false)
    else if simple.contains k then argChars cmd simple valued nxt ks {o with flags := (k,"")::o.flags}
    else argChars cmd simple valued nxt ks {o with err := o.err ++ cmd ++ ": invalid option -- '" ++ String.singleton k ++ "'\n"}

def parseWith (cmd simple valued : String) (inOrder : Bool) : List String → Opts → Opts
  | [], o => {o with pos := o.pos.reverse}
  | a::args, o =>
    if a == "--" then {o with pos := o.pos.reverse ++ args}
    else if a.startsWith "-" && a != "-" then
      let (z,used) := argChars cmd simple valued args.head? (a.toList.drop 1) o
      if used then
        match args with
        | [] => {z with pos := z.pos.reverse}
        | _::as => parseWith cmd simple valued inOrder as z
      else parseWith cmd simple valued inOrder args z
    else if inOrder then {o with pos := o.pos.reverse ++ (a::args)}
    else parseWith cmd simple valued inOrder args {o with pos := a::o.pos}

def parseArgs (cmd simple valued : String) (args : List String) (o : Opts) : Opts :=
  parseWith cmd simple valued false args o

def atoi (s : String) : Int :=
  let cs := s.toList.dropWhile byteSpace
  let neg := cs.head? == some '-'
  let ds := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let n : Nat := (ds.takeWhile Char.isDigit).foldl (fun a c => a*10 + (c.toNat - 48)) 0
  if neg then -(n : Int) else n

def Opts.num (o : Opts) (k : Char) (d : Nat) : Nat := (atoi (o.val k (toString d))).toNat

def usage : String → String
  | "seq" => "\nUsage:   seqtk seq [options] <in.fq>|<in.fa>\n\nOptions: -q INT    mask bases with quality lower than INT [0]\n         -X INT    mask bases with quality higher than INT [255]\n         -n CHAR   masked bases converted to CHAR; 0 for lowercase [0]\n         -l INT    number of residues per line; 0 for 2^32-1 [0]\n         -Q INT    quality shift: ASCII-INT gives base quality [33]\n         -s INT    random seed (effective with -f) [11]\n         -f FLOAT  sample FLOAT fraction of sequences [1]\n         -M FILE   mask regions in BED or name list FILE [null]\n         -L INT    drop sequences with length shorter than INT [0]\n         -F CHAR   fake FASTQ quality []\n         -c        mask complement region (effective with -M)\n         -r        reverse complement\n         -R        output both forward and reverse complement\n         -A        force FASTA output (discard quality)\n         -C        drop comments at the header lines\n         -N        drop sequences containing ambiguous bases\n         -1        output the 2n-1 reads only\n         -2        output the 2n reads only\n         -V        shift quality by '(-Q) - 33'\n         -U        convert all bases to uppercases\n         -x        convert all lowercases to -n\n         -S        strip of white spaces in sequences\n\n"
  | "size" => "Usage: seqtk size <in.fq>\n"
  | "comp" => "Usage:  seqtk comp [-u] [-r in.bed] <in.fa>\n\nOutput format: chr, length, #A, #C, #G, #T, #2, #3, #4, #CpG, #tv, #ts, #CpG-ts\n"
  | "sample" => "\nUsage:   seqtk sample [-2] [-s seed=11] <in.fa> <frac>|<number>\n\nOptions: -s INT       RNG seed [11]\n         -2           2-pass mode: twice as slow but with much reduced memory\n\n"
  | "subseq" => "Usage:   seqtk subseq [options] <in.fa> <in.bed>|<name.list>\nOptions:\n  -t       TAB delimited output\n  -s       strand aware\n  -l INT   sequence line length [0]\nNote: Use 'samtools faidx' if only a few regions are intended.\n"
  | "fqchk" => "Usage: seqtk fqchk [-q 20] <in.fq>\nNote: use -q0 to get the distribution of all quality values\n"
  | "mergepe" => "Usage: seqtk mergepe <in1.fq> <in2.fq>\n"
  | "split" => "Usage: seqtk split [options] <prefix> <in.fa>\nOptions:\n  -n INT    number of files [10]\n  -l INT    line length [0]\n"
  | "trimfq" => "\nUsage:   seqtk trimfq [options] <in.fq>\n\nOptions: -q FLOAT    error rate threshold (disabled by -b/-e) [0.05]\n         -l INT      maximally trim down to INT bp (disabled by -b/-e) [30]\n         -b INT      trim INT bp from left (non-zero to disable -q/-l) [0]\n         -e INT      trim INT bp from right (non-zero to disable -q/-l) [0]\n         -L INT      retain at most INT bp from the 5'-end (non-zero to disable -q/-l) [0]\n         -Q          force FASTQ output\n\n"
  | "hety" => "\nUsage:   seqtk hety [options] <in.fa>\n\nOptions: -w INT   window size [50000]\n         -t INT   # start positions in a window [5]\n         -m       treat lowercases as masked\n\n"
  | "gc" => "Usage: seqtk gc [options] <in.fa>\nOptions:\n  -w         identify high-AT regions\n  -f FLOAT   min GC fraction (or AT fraction for -w) [0.60]\n  -l INT     min region length to output [20]\n  -x FLOAT   X-dropoff [10.0]\n"
  | "mutfa" => "Usage: seqtk mutfa <in.fa> <in.snp>\n\nNote: <in.snp> contains at least four columns per line which are:\n      'chr  1-based-pos  any  base-changed-to'.\n"
  | "mergefa" => "\nUsage: seqtk mergefa [options] <in1.fa> <in2.fa>\n\nOptions: -q INT   quality threshold [0]\n         -i       take intersection\n         -m       convert to lowercase when one of the input base is N\n         -r       pick a random allele from het\n         -h       suppress hets in the input\n\n"
  | "famask" => "Usage: seqtk famask <src.fa> <mask.fa>\n"
  | "dropse" => "Usage: seqtk dropse <in.fq>\n"
  | "rename" => "Usage: seqtk rename <in.fq> [prefix]\n"
  | "randbase" => "Usage: seqtk randbase <in.fa>\n"
  | "cutN" => "\nUsage:   seqtk cutN [options] <in.fa>\n\nOptions: -n INT    min size of N tract [1000]\n         -p INT    penalty for a non-N [10]\n         -g        print gaps only, no sequence\n\n"
  | "gap" => "Usage: seqtk gap [-l 50] <in.fa>\n"
  | "listhet" => "Usage: seqtk listhet <in.fa>\n"
  | "hpc" => "Usage: seqtk hpc <in.fq>\n"
  | "telo" => "Usage: seqtk telo [options] <in.fq>\nOptions:\n  -m STR     motif [CCCTAA]\n  -p INT     penalty [1]\n  -d INT     max drop [2000]\n  -s INT     min score [300]\n  -P         print scoring\n"
  | _ => ""

def usageFail (cmd : String) : Result := failure (usage cmd)

end Stk.Types
