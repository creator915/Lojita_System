import Bed.Types
import Bed.Validate
import Bed.Runtime
import Bed.Help
namespace Bed.Checks
open Bed.Types Bed.Validate

def banner (s : String) : String := "\n*****\n*****ERROR: " ++ s ++ "\n*****\n"
def legacyArgs (c : Ctx) : Option Res := Id.run do
  let cmd := c.cmd
  let h := c.has
  let g := h "-g"
  let mut err := ""
  if ["unionbedg","multiinter"].contains cmd then
    let n := (c.vals "-i").length
    if h "-examples" then return some (withHelp c (if cmd == "multiinter" then "Example usage:\n\n== Input files: ==\n\n $ cat a.bed\n chr1  6   12\n chr1  10  20\n chr1  22  27\n chr1  24  30\n\n $ cat b.bed\n chr1  12  32\n chr1  14  30\n\n $ cat c.bed\n chr1  8   15\n chr1  10  14\n chr1  32  34\n\n $ cat sizes.txt\n chr1  5000\n\n== Multi-intersect the files: ==\n\n $ multiIntersectBed -i a.bed b.bed c.bed\nchr1\t6\t8\t1\t1\t1\t0\t0\nchr1\t8\t12\t2\t1,3\t1\t0\t1\nchr1\t12\t15\t3\t1,2,3\t1\t1\t1\nchr1\t15\t20\t2\t1,2\t1\t1\t0\nchr1\t20\t22\t1\t2\t0\t1\t0\nchr1\t22\t30\t2\t1,2\t1\t1\t0\nchr1\t30\t32\t1\t2\t0\t1\t0\nchr1\t32\t34\t1\t3\t0\t0\t1\n\n== Multi-intersect the files, with a header line (titles are the file names): ==\n\n $ multiIntersectBed -header -i a.bed b.bed c.bed\n chrom\tstart\tend\tnum\tlist\ta.bed\tb.bed\tc.bed\n chr1\t6\t8\t1\t1\t1\t0\t0\n chr1\t8\t12\t2\t1,3\t1\t0\t1\n chr1\t12\t15\t3\t1,2,3\t1\t1\t1\n chr1\t15\t20\t2\t1,2\t1\t1\t0\n chr1\t20\t22\t1\t2\t0\t1\t0\n chr1\t22\t30\t2\t1,2\t1\t1\t0\n chr1\t30\t32\t1\t2\t0\t1\t0\n chr1\t32\t34\t1\t3\t0\t0\t1\n\n== Multi-intersect the files, with a header line and custom names: ==\n\n $ multiIntersectBed -header -i a.bed b.bed c.bed -names A B C\n chrom\tstart\tend\tnum\tlist\tA\tB\tC\n chr1\t6\t8\t1\tA\t1\t0\t0\n chr1\t8\t12\t2\tA,C\t1\t0\t1\n chr1\t12\t15\t3\tA,B,C\t1\t1\t1\n chr1\t15\t20\t2\tA,B\t1\t1\t0\n chr1\t20\t22\t1\tB\t0\t1\t0\n chr1\t22\t30\t2\tA,B\t1\t1\t0\n chr1\t30\t32\t1\tB\t0\t1\t0\n chr1\t32\t34\t1\tC\t0\t0\t1\n\n== Multi-intersect the files, showing empty regions (note, requires -g): ==\n\n $ multiIntersectBed -header -i a.bed b.bed c.bed -names A B C -empty -g sizes.txt\n chrom\tstart\tend\tnum\tlist\tA\tB\tC\n chr1\t0\t6\t0\tnone\t0\t0\t0\n chr1\t6\t8\t1\tA\t1\t0\t0\n chr1\t8\t12\t2\tA,C\t1\t0\t1\n chr1\t12\t15\t3\tA,B,C\t1\t1\t1\n chr1\t15\t20\t2\tA,B\t1\t1\t0\n chr1\t20\t22\t1\tB\t0\t1\t0\n chr1\t22\t30\t2\tA,B\t1\t1\t0\n chr1\t30\t32\t1\tB\t0\t1\t0\n chr1\t32\t34\t1\tC\t0\t0\t1\n chr1\t34\t5000\t0\tnone\t0\t0\t0\n\n" else "Example usage:\n\n== Input files: ==\n\n $ cat 1.bg\n chr1  1000    1500    10\n chr1  2000    2100    20\n\n $ cat 2.bg\n chr1  900 1600    60\n chr1  1700    2050    50\n\n $ cat 3.bg\n chr1  1980    2070    80\n chr1  2090    2100    20\n\n $ cat sizes.txt\n chr1  5000\n\n== Union/combine the files: ==\n\n $ unionBedGraphs -i 1.bg 2.bg 3.bg\n chr1  900 1000    0   60  0\n chr1  1000    1500    10  60  0\n chr1  1500    1600    0   60  0\n chr1  1700    1980    0   50  0\n chr1  1980    2000    0   50  80\n chr1  2000    2050    20  50  80\n chr1  2050    2070    20  0   80\n chr1  2070    2090    20  0   0\n chr1  2090    2100    20  0   20\n\n== Union/combine the files, with a header line (titles are the file names): ==\n\n $ unionBedGraphs -header -i 1.bg 2.bg 3.bg\n chrom start   end 1   2   3\n chr1  900 1000    0   60  0\n chr1  1000    1500    10  60  0\n chr1  1500    1600    0   60  0\n chr1  1700    1980    0   50  0\n chr1  1980    2000    0   50  80\n chr1  2000    2050    20  50  80\n chr1  2050    2070    20  0   80\n chr1  2070    2090    20  0   0\n chr1  2090    2100    20  0   20\n\n== Union/combine the files, with a header line and custom names: ==\n\n $ unionBedGraphs -header -i 1.bg 2.bg 3.bg -names WT-1 WT-2 KO-1\n chrom start   end WT-1    WT-2    KO-1\n chr1  900 1000    0   60  0\n chr1  1000    1500    10  60  0\n chr1  1500    1600    0   60  0\n chr1  1700    1980    0   50  0\n chr1  1980    2000    0   50  80\n chr1  2000    2050    20  50  80\n chr1  2050    2070    20  0   80\n chr1  2070    2090    20  0   0\n chr1  2090    2100    20  0   20\n\n== Union/combine, showing empty regions (note, requires -g): ==\n\n $ unionBedGraphs -header -empty -g sizes.TXT -i 1.bg 2.bg 3.bg\n chrom start   end 1   2   3\n chr1  0   900 0   0   0\n chr1  900 1000    0   60  0\n chr1  1000    1500    10  60  0\n chr1  1500    1600    0   60  0\n chr1  1600    1700    0   0   0\n chr1  1700    1980    0   50  0\n chr1  1980    2000    0   50  80\n chr1  2000    2050    20  50  80\n chr1  2050    2070    20  0   80\n chr1  2070    2090    20  0   0\n chr1  2090    2100    20  0   20\n chr1  2100    5000    0   0   0\n\n"))
    if n == 0 then return some <| fail (if cmd == "unionbedg" then "Error: missing BedGraph file names (-i) to combine.\n" else "Error: missing file names (-i) to combine.\n")
    if n == 1 then return some <| fail ("Error: Only a single " ++ (if cmd == "unionbedg" then "BedGraph " else "") ++ "file was specified. Nothing to combine, exiting.\n")
    if h "-names" && (c.vals "-names").length != n then return some <| fail "Error: The number of file titles (-names) does not match the number of files (-i).\n"
    if h "-empty" && !g then return some <| fail "Error: when using -empty, the genome sizes file (-g) must be specified using '-g FILE'.\n"
  if !["split","unionbedg","multiinter"].contains cmd then
    for k in unknownFlags c do
      err := err ++ (if ["getfasta","maskfasta","nuc"].contains cmd then "" else "\n") ++ "*****ERROR: Unrecognized parameter: " ++ k ++ " *****\n\n"
  if ["window","pairtobed","reldist","pairtopair"].contains cmd && (!(h "-a" || h "-abam") || !h "-b") then err := err ++ banner "Need -a and -b files. "
  if ["shift","slop","flank","shuffle"].contains cmd && !g then err := err ++ banner "Need both a BED (-i) and a genome (-g) file. "
  if ["slop","flank"].contains cmd then
    if !h "-b" && !h "-l" && !h "-r" then err := err ++ banner "Need -l and -r together or -b alone. "
    if h "-l" != h "-r" then err := err ++ banner "Need both -l and -r. "
    if h "-b" && h "-l" && h "-r" && h "-i" then err := err ++ banner "Use -l and -r together or just -b alone. "
  if cmd == "shift" then
    if (!h "-s" && !h "-m" && !h "-p") || (h "-s" && h "-m" && h "-p") then err := err ++ banner "Need -m and -p together or -s alone. "
    if h "-m" != h "-p" then err := err ++ banner "Need both -m and -p. "
  if cmd == "window" then
    if h "-w" && (h "-l" || h "-r") then err := err ++ banner "Cannot choose -w with -l or -r.  Either specify -l and -r or specify solely -w"
    if h "-l" != h "-r" then err := err ++ banner "Please specify both -l and -r."
    if h "-u" && h "-c" then err := err ++ banner "Request either -u OR -c, not both."
  if cmd == "sort" && (["-sizeA","-sizeD","-chrThenSizeA","-chrThenSizeD","-chrThenScoreA","-chrThenScoreD","-g","-faidx"].filter h).length > 1 then err := err ++ banner "Sorting options are mutually exclusive.  Please choose just one. "
  if cmd == "genomecov" then
    if !h "-i" && !h "-ibam" && !g then err := err ++ banner "Need both a BED (-i) and a genome (-g) file. "
    if (h "-d" || h "-dz") && (h "-bg" || h "-bga") then err := err ++ banner "Use -d/-dz or -bg, not both"
    if h "-scale" && !h "-bg" && !h "-bga" && !h "-d" && !h "-dz" then err := err ++ banner "Using -scale requires bedGraph output (use -bg or -bga) or per base depth (-d)."
    if h "-5" && h "-3" then err := err ++ banner "Use -3 or -5, not both "
    if (h "-trackline" || h "-trackopts") && !h "-bg" && !h "-bga" then err := err ++ banner "Using -trackline requires bedGraph output (use -bg or -bga)."
    if h "-strand" && !["+","-"].contains (c.val "-strand") then err := err ++ "*****ERROR: invalid -strand value (" ++ c.val "-strand" ++ "). Allowed options are + or -\n"
  if cmd == "random" && !g then err := err ++ banner "Need a genome (-g) file. "
  if cmd == "annotate" && (!h "-i" || !h "-files") then err := err ++ banner "Need -i and -files files. "
  if ["bedtobam","bedpetobam"].contains cmd && !g then err := err ++ banner "Need -g (genome) file. "
  if cmd == "bamtofastq" then
    if !h "-i" then err := err ++ banner "Need bam file (-i). "
    if !h "-fq" then err := err ++ banner "Need -fq. "
  if cmd == "tag" then
    if !h "-i" || !h "-files" then err := err ++ banner "Need -i, -files"
    if !h "-labels" && !h "-names" && !h "-scores" then err := err ++ banner "Need -labels or -names or -scores"
    if h "-names" && h "-scores" then err := err ++ banner "Use -scores or -names, not both. "
    if h "-s" && h "-S" then err := err ++ banner "Use -s or -S, not both. "
    if h "-intervals" && !h "-labels" then err := err ++ banner "Supply -labels when using -intervals. "
    if (c.val "-tag").length > 2 then err := err ++ banner "Custom tags should be at most two characters per the SAM specification. "
  if cmd == "split" then
    let bad := unknownFlags c
    if let k::_ := bad then
      let ch := (k.drop 1).take 1 |>.toString
      if k.startsWith "--" then return some <| fail ("split: unrecognized option '" ++ k ++ "'\nUnknown option -" ++ String.singleton (Char.ofNat 0) ++ ".\n")
      return some <| fail ("split: invalid option -- '" ++ ch ++ "'\nUnknown option -" ++ ch ++ ".\n")
    if num (c.val "-n") == 0 then return some (Bed.Help.empty "split")
  if cmd == "expand" && !h "-c" then err := err ++ banner "Need -opCols."
  if cmd == "overlap" && err == "" && ((c.val "-cols").splitOn ",").length != 4 then err := err ++ banner "Please specify 4, comma-separated position columns. "
  if cmd == "makewindows" then
    if !g && !h "-b" then err := err ++ banner "Need -g (genome file) or -b (BED file) for interval source. "
    if g && h "-b" then err := err ++ banner "Can't combine -g (genome file) and -b (BED file). Please use one or the other."
    if !h "-w" && !h "-n" then err := err ++ banner "Need -w (window size) or -n (number of windows). "
    if h "-w" && h "-n" then err := err ++ banner "Can't combine -w (window size) and -n (number of windows). Please use one or the other. "
    if h "-s" && h "-n" then err := err ++ banner "Can't combine -s (step size) and -n (number of windows). Please use one or the other. "
    if (g || h "-b" || h "-w" || h "-s") && !h "-n" && num (c.val "-s" (c.val "-w")) == 0 then err := err ++ banner "The step (-s) option must be greater than zero. "
    if h "-i" && !["winnum","srcwinnum","src"].contains (c.val "-i") then err := err ++ "\n*****ERROR: Invalid ID method (" ++ c.val "-i" ++ "). Possible values are: winnum, srcwinnum\n\n"
  if err != "" then return some <| fail (err ++ (Bed.Help.help cmd).err)
  if cmd == "genomecov" && !h "-ibam" then
    if !g then return some (missing c "-g" "")
    if !h "-i" then return some (missing c "-i" "")
  if ["getfasta","maskfasta","nuc"].contains cmd && (!h "-fi" || !h "-bed" || (cmd == "maskfasta" && !h "-fo")) then return some (Bed.Help.help cmd)
  if cmd == "multicov" && (!h "-bed" || !h "-bams") then return some (Bed.Help.help cmd)
  if cmd == "makewindows" && h "-n" && num (c.val "-n") == 0 then return some {code := 136}
  return none

def legacyFile (c : Ctx) (p : String) : Option Res := Id.run do
  let mut n := 0
  let mut count := none
  let vcf := vcfInput (c.file p)
  for l in (c.file p).splitOn "\n" do
    n := n + 1
    let l := ((l.dropEndWhile (· == '\r')).dropEndWhile (· == '\t')).toString
    if l.isEmpty || (headerLine l && !l.toLower.startsWith "chrom\t") then continue
    let fs := l.splitOn "\t"
    if fs.length < 3 then return some <| fail ("It looks as though you have less than 3 columns at line " ++ toString n ++ " in file " ++ p ++ ".  Are you sure your files are tab-delimited?\n")
    if count.any (· != fs.length) then return some <| fail ("Differing number of BED fields encountered at line: " ++ toString n ++ ".  Exiting...\n")
    let rec? := if vcf then vcfLine l else parseRec l
    if rec?.isNone || (count.isNone && rec?.any (fun r => r.start < 0)) then
      if count.isSome then return some {code := 134, err := "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  stoll\n"}
      return some <| fail ("Unexpected file format.  Please use tab-delimited BED, GFF, or VCF. Perhaps you have non-integer starts or ends at line " ++ toString n ++ "?\n")
    if let some r := rec? then
      if r.start > r.stop then return some <| fail ("Error: malformed BED entry at line " ++ toString n ++ ". Start was greater than end. Exiting.\n")
      if r.start < 0 then return some <| fail ("Error: malformed BED entry at line " ++ toString n ++ ". Start Coordinate detected that is < 0. Exiting.\n")
    count := some fs.length
  return none

def check (c : Ctx) : Option Res := Id.run do
  let newStyle := modern c.cmd
  if !newStyle then if let some e := legacyArgs c then return some e
  for (k,ps) in Bed.Runtime.pathGroups c do
    for p in ps do
      if (c.file? p).isNone then return some (missing c k p)
  if newStyle then if let some e := modernArgs c then return some e
  for (k,ps) in Bed.Runtime.pathGroups c do
    for p in ps do
      if newStyle && c.cmd != "groupby" && ["-i","-a","-b"].contains k then
        if let some e := modernFile c p then return some e
      else if (["sort","slop","flank","shift","cluster","window","genomecov","shuffle","annotate","reldist","igv","links","makewindows"].contains c.cmd && ["-a","-b","-i","-incl","-excl","-files"].contains k && !(c.cmd == "shuffle" && c.has "-bedpe")) then
        if let some e := legacyFile c p then return some e
  return none

def detectWarning (c : Ctx) : String := Id.run do
  if !dual c || c.has "-nonamecheck" then return ""
  let af := [c.val "-a" "stdin"]
  let bf := c.vals "-b"
  let ps := if sortedCmd c then af ++ bf else bf ++ af
  let mut prev : Option Bool := none
  let mut lead : Option Bool := none
  for p in ps do
    for r in records (c.file p) do
      let ch := r.chrom
      let hasChr := ch.toLower.startsWith "chr"
      let digitName := if hasChr then (ch.drop 3).toString else ch
      let leading := digitName.startsWith "0"
      let reason := if prev.any (· != hasChr) then " has inconsistent naming convention for record:"
        else if (digitName.toNat?).isSome && lead.any (· != leading) then " has a record where naming convention (leading zero) is inconsistent with other files:" else ""
      if reason != "" then
        let s := "***** WARNING: File " ++ p ++ reason ++ "\n" ++ r.text ++ "\n\n"
        return s ++ s
      prev := some hasChr
      if (digitName.toNat?).isSome then lead := some leading
  return ""

end Bed.Checks
