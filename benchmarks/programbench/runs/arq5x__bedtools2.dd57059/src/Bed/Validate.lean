import Bed.Types
import Bed.Help
import Bed.Runtime
namespace Bed.Validate
open Bed.Types

def modern (cmd : String) : Bool := ("intersect closest coverage map jaccard fisher subtract merge sample spacing groupby complement summary".splitOn " ").contains cmd
def dual (c : Ctx) := (["intersect","map","closest","coverage","subtract","fisher","jaccard"] : List String).contains c.cmd
def sortedCmd (c : Ctx) : Bool := c.has "-sorted" || (["merge","closest","map","spacing","jaccard","fisher","complement"] : List String).contains c.cmd
def withHelp (c : Ctx) (s : String) : Res := fail <| (Bed.Help.help c.cmd).err ++ s
def msg (c : Ctx) (s : String) := withHelp c ("***** ERROR: " ++ s ++ " *****\n")
def flagList : String → String
  | "intersect" => "-wa -wb -loj -wo -wao -u -c -C -v -ubam -s -S -f -F -r -e -split -g -nonamecheck -sorted -names -filenames -sortout -bed -header -nobuf -iobuf -a -b -abam -i --help"
  | "window" => "-abam -ubam -bed -w -l -r -sw -sm -Sm -u -c -v -header -a -b -g"
  | "closest" => "-d -D -io -iu -id -fu -fd -t -mdb -k -N -s -S -f -F -r -e -split -g -nonamecheck -names -filenames -sortout -bed -header -nobuf -iobuf -a -b -abam -i -sorted -ubam --help"
  | "coverage" => "-hist -d -counts -mean -s -S -f -F -r -e -split -g -nonamecheck -sorted -bed -header -nobuf -iobuf -a -b -abam -i -ubam --help"
  | "map" => "-c -o -delim -prec -s -S -f -F -r -e -split -g -nonamecheck -bed -header -nobuf -iobuf -a -b -abam -i -sorted -ubam --help -null"
  | "genomecov" => "-ibam -g -d -dz -bg -bga -split -ignoreD -strand -pc -fs -du -5 -3 -max -scale -trackline -trackopts -i"
  | "merge" => "-s -S -d -c -o -delim -prec -bed -header -nobuf -iobuf -i -g -sorted -nonamecheck -ubam --help -n -nms -scores -score"
  | "cluster" => "-s -d -i -g"
  | "complement" => "-L -i -g -sorted -nonamecheck -bed -nobuf -iobuf -header -ubam --help"
  | "shift" => "-s -p -m -pct -header -i -g"
  | "subtract" => "-A -N -wb -wo -s -S -f -F -r -e -split -g -nonamecheck -sorted -bed -header -nobuf -iobuf -a -b -abam -i -ubam --help -wa -c -u -v -wao -loj"
  | "slop" => "-b -l -r -s -pct -header -i -g"
  | "flank" => "-b -l -r -s -pct -header -i -g"
  | "sort" => "-sizeA -sizeD -chrThenSizeA -chrThenSizeD -chrThenScoreA -chrThenScoreD -g -faidx -header -i"
  | "random" => "-l -n -seed -i -g"
  | "shuffle" => "-excl -incl -chrom -seed -f -chromFirst -bedpe -maxTries -noOverlapping -allowBeyondChromEnd -i -g"
  | "sample" => "-n -seed -ubam -s -header -bed -nobuf -iobuf -i -g -sorted -nonamecheck --help"
  | "spacing" => "-bed -header -nobuf -iobuf -i -g -sorted -nonamecheck -ubam --help"
  | "annotate" => "-names -counts -both -s -S -i -g -files"
  | "multiinter" => "-cluster -header -names -g -empty -filler -examples -i"
  | "unionbedg" => "-header -names -g -empty -filler -examples -i"
  | "pairtobed" => "-abam -ubam -bedpe -ed -f -s -S -type -a -b -g"
  | "pairtopair" => "-f -type -slop -ss -is -rdn -a -b -abam -g"
  | "bamtobed" => "-bedpe -mate1 -bed12 -split -splitD -ed -tag -color -cigar -i -g"
  | "bedtobam" => "-mapq -bed12 -ubam -i -g"
  | "bamtofastq" => "-fq2 -tags -i -g -fq"
  | "bedpetobam" => "-mapq -ubam -i -g"
  | "bed12tobed6" => "-n -i -g"
  | "getfasta" => "-fi -fo -bed -name -name+ -nameOnly -split -tab -bedOut -s -fullHeader -rna -i -g"
  | "maskfasta" => "-fi -bed -fo -soft -mc -fullHeader -i -g"
  | "nuc" => "-fi -bed -s -seq -pattern -C -fullHeader"
  | "multicov" => "-bams -bed -split -s -S -f -r -q -D -F -p -i -g"
  | "tag" => "-s -S -f -tag -names -scores -intervals -i -g -files -labels"
  | "jaccard" => "-s -S -f -F -r -e -split -g -nonamecheck -bed -header -nobuf -iobuf -a -b -abam -i -sorted -ubam --help"
  | "reldist" => "-detail -a -b -abam -g"
  | "fisher" => "-m -s -S -f -F -r -e -split -g -nonamecheck -bed -header -nobuf -iobuf -a -b -abam -i -sorted -ubam --help"
  | "overlap" => "-i -cols"
  | "igv" => "-path -sess -sort -clps -name -slop -img -i"
  | "links" => "-base -org -db -i -g"
  | "makewindows" => "-g -b -w -s -n -reverse -i"
  | "groupby" => "-i -g -c -o -full -inheader -outheader -header -ignorecase -prec -delim -sorted -nonamecheck -bed -nobuf -iobuf -ubam --help -grp -opCols -ops"
  | "expand" => "-i -c"
  | "split" => "-i -g -n -p -a -s -h"
  | "summary" => "-i -g -sorted -nonamecheck -bed -nobuf -iobuf -header -ubam --help"
  | _ => ""

def arity (cmd k : String) : Nat :=
  if k == "-names" then (if cmd == "tag" then 0 else 2)
  else if k == "-b" then (if ["intersect","map","closest","coverage","subtract","fisher","jaccard"].contains cmd then 2 else 1)
  else if k == "-i" then (if ["unionbedg","multiinter"].contains cmd then 2 else 1)
  else if ["-files","-bams","-labels"].contains k then 2
  else if k == "-a" then 1
  else if k == "-c" then (if ["groupby","map","merge","expand"].contains cmd then 1 else 0)
  else if k == "-D" then (if cmd == "closest" then 1 else 0)
  else if k == "-d" then (if ["merge","cluster"].contains cmd then 1 else 0)
  else if k == "-o" then 1
  else if k == "-n" then (if ["sample","random","split","makewindows"].contains cmd then 1 else 0)
  else if k == "-S" then (if ["merge","fisher","jaccard"].contains cmd then 1 else 0)
  else if k == "-s" then (if ["shift","makewindows","sample","split"].contains cmd then 1 else 0)
  else if k == "-r" then (if ["window","slop","flank"].contains cmd then 1 else 0)
  else if k == "-m" then (if cmd == "shift" then 1 else 0)
  else if k == "-p" then (if ["split","shift"].contains cmd then 1 else 0)
  else if k == "-bed" then (if ["getfasta","maskfasta","nuc","multicov"].contains cmd then 1 else 0)
  else if k == "-F" then (if cmd == "multicov" then 0 else 1)
  else if ["-f","-g","-fi","-fo","-t","-mdb","-k","-prec","-delim","-null","-iobuf","-abam","-ibam","-faidx","-max","-scale","-strand","-trackopts","-fs","-w","-l","-seed","-excl","-incl","-maxTries","-filler","-type","-slop","-tag","-color","-mapq","-fq","-fq2","-mc","-pattern","-q","-cols","-path","-sess","-sort","-img","-db","-base","-org","-grp","-opCols","-ops"].contains k then 1 else 0

def unknownFlags (c : Ctx) : List String := Id.run do
  let known := (flagList c.cmd).splitOn " "
  let mut skip := 0
  let mut bad := []
  let mut rest := c.args
  for k in c.args do
    rest := rest.drop 1
    if skip == 1 then skip := 0; continue
    if skip == 2 && (!k.startsWith "-" || k == "-") then continue
    skip := 0
    if !known.contains k then bad := k :: bad
    else
      let ar := arity c.cmd k
      if ar == 1 && rest.isEmpty then bad := k :: bad else skip := ar
  return bad.reverse

def missing (c : Ctx) (k p : String) : Res :=
  if k == "-g" || k == "-faidx" then
    if c.cmd == "sort" then fail ("Cannot open \"" ++ p ++ "\"No such file or directory\n")
    else if modern c.cmd || c.cmd == "genomecov" then fail ("Error: Can't open genome file " ++ p ++ ". Exiting...\n")
    else fail ("Error: The requested genome file (" ++ p ++ ") could not be opened. Exiting!\n")
  else if modern c.cmd then fail ("Error: Unable to open file " ++ p ++ ". Exiting.\n")
  else if k == "-fi" then fail ("Error: The requested fasta database file (" ++ p ++ ") could not be opened. Exiting!\n")
  else if ["bed12tobed6","igv"].contains c.cmd then fail ("Error: The requested bed file (" ++ p ++ ") could not be opened. Exiting!\n")
  else if c.cmd == "multicov" && k == "-bams" then fail ("[E::hts_open_format_impl] Failed to open file " ++ p ++ "\nCould not open input BAM files.\n\n")
  else if ["bamtofastq","bamtobed","tag"].contains c.cmd && k == "-i" then
    let e := "[E::hts_open_format_impl] Failed to open file " ++ p ++ "\n"
    fail (e ++ (if c.cmd == "bamtofastq" then e else "") ++ "Failed to open BAM file " ++ p ++ "\n")
  else
    let label := if c.cmd == "pairtopair" || (c.cmd == "pairtobed" && k == "-a") then "BEDPE file" else "file"
    let r := fail ("Error: The requested " ++ label ++ " (" ++ p ++ ") could not be opened. Error message: (No such file or directory). Exiting!\n")
    if c.cmd == "split" then {r with err := (Bed.Help.help "split").out ++ r.err} else r

def formatErr (p : String) : Res := fail ("Error: unable to open file or unable to determine types for file " ++ p ++ "\n\n- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n- Also ensure that your file has integer chromosome coordinates in the \n  expected columns (e.g., cols 2 and 3 for BED).\n")
def fieldErr : Res := fail "Error: Type checker found wrong number of fields while tokenizing data line.\nPerhaps you have extra TAB at the end of your line? Check with \"cat -t\"\n"

def modernFile (c : Ctx) (p : String) : Option Res := Id.run do
  let mut last : Option Rec := none
  let mut seen : List String := []
  let mut count := none
  let chroms := c.genome.map Prod.fst
  let vcf := vcfInput (c.file p)
  for line in dataLines (c.file p) do
    let fs := line.splitOn "\t"
    if count.any (· != fs.length) || line.endsWith "\t" then return some fieldErr
    let some r := (if vcf then vcfLine line else parseRec line) | do
      if last.isSome then
        let v := if (atS fs 1).toInt?.isNone then atS fs 1 else atS fs 2
        return some <| fail ("***** ERROR: illegal number \"" ++ v ++ "\". Exiting...\n")
      let rows := dataLines (c.file p)
      if rows.take 80 |>.any (fun l => (l.splitOn "\t").length != fs.length) then return some fieldErr
      return some (formatErr p)
    if r.kind == "vcf" && !vcf then return some (formatErr p)
    if last.isNone && r.kind != "vcf" && r.start > r.stop then return some (formatErr p)
    if r.start < 0 || r.stop < r.start then return some <| fail ("Error: Invalid record in file " ++ p ++ ". Record is \n" ++ line ++ "\n")
    count := some fs.length
    if sortedCmd c then
      if c.has "-g" && !chroms.contains r.chrom then
        return some <| fail ("Error: requested chromosome " ++ r.chrom ++ " does not exist in the genome file " ++ c.val "-g" ++ ". Exiting.\n")
      if let some prev := last then
        let moved := prev.chrom != r.chrom
        if c.has "-g" && moved && chroms.idxOf prev.chrom > chroms.idxOf r.chrom then
          return some <| fail ("Error: Sorted input specified, but the file " ++ p ++ " has the following record with a different sort order than the genomeFile " ++ c.val "-g" ++ "\n" ++ line ++ "\n")
        if (!moved && r.start < prev.start) || (moved && seen.contains r.chrom) then
          return some <| fail ("Error: Sorted input specified, but the file " ++ p ++ " has the following out of order record\n" ++ line ++ "\n")
        if moved then seen := prev.chrom :: seen
    last := some r
  return none

def modernArgs (c : Ctx) : Option Res := Id.run do
  if c.cmd == "groupby" && !(c.has "-c" || c.has "-opCols") then return some (Bed.Help.help c.cmd)
  if ["summary","complement"].contains c.cmd && !c.has "-g" then return some (msg c "no -g genome file provided.")
  for (flag,label,noun) in [("-a","query","-a"),("-abam","query","-a"),("-i","input","-i"),("-b","database","-b")] do
    if c.has flag && c.val flag == "" then return some (msg c (noun ++ " option given, but no " ++ label ++ " file specified."))
  if dual c && !c.has "-a" && !c.has "-abam" && !c.has "-b" && !c.has "-i" then return some (msg c "No input file given. Exiting.")
  if !dual c && !["merge","groupby"].contains c.cmd && !c.has "-i" then return some (msg c "No input file given. Exiting.")
  if c.cmd == "sample" && c.has "-s" && !["forward","reverse"].contains (c.val "-s") then return some (msg c "-s option given, but \"forward\" or \"reverse\" not specified.")
  if c.cmd == "merge" then
    for k in ["-n","-nms","-scores"] do
      if c.has k then return some (msg c (k ++ " option is deprecated. Please see the documentation for the -c and -o column operation options."))
  if ["jaccard","fisher","merge"].contains c.cmd && c.has "-S" && !["+","-"].contains (c.val "-S") then return some (msg c "-S option must be followed by + or -.")
  if ["merge","map","groupby"].contains c.cmd then
    for flag in ["-c","-opCols","-g","-grp"] do
      let groups := ["-g","-grp"].contains flag
      if !c.has flag || (groups && c.cmd != "groupby") then continue
      for token in (c.val flag).splitOn "," do
        let atoms := if groups then token.splitOn "-" else [token]
        for k in atoms do
          if k != "" && k.toInt?.isNone then return some <| fail ("***** ERROR: illegal number \"" ++ k ++ "\". Exiting...\n")
  let bad := unknownFlags c
  if !bad.isEmpty then return some <| withHelp c (String.join (bad.map fun k => "***** ERROR: Unrecognized parameter: " ++ k ++ " *****\n"))
  if dual c && !c.has "-a" && !c.has "-abam" && c.cmd != "coverage" then return some {code := 139}
  if dual c && ((!c.has "-a" && !c.has "-abam") || !c.has "-b") then return some (msg c "query and database files not specified.")
  if c.has "-iobuf" then
    let val := c.val "-iobuf"
    let suf := val.toLower.toList.getLastD '0'
    if !suf.isDigit && !['k','m','g'].contains suf then return some <| msg c ("Unrecognized memory buffer size suffix '" ++ String.singleton suf ++ "' given.")
    let scale := match suf with | 'k' => 1024 | 'm' => 1048576 | 'g' => 1073741824 | _ => 1
    if (num ((val.takeWhile Char.isDigit).toString))*scale < 8 then return some (msg c "specified buffer size is too small.")
  if c.cmd == "fisher" && !c.has "-g" then return some <| withHelp c "ERROR*****: specify -g genome file*****\n\n"
  if dual c then
    if c.has "-s" && c.has "-S" && !["jaccard","fisher"].contains c.cmd then return some (msg c "request -s for sameStrand, or -S for diffStrand, not both.")
    for k in ["-f","-F"] do
      if c.has k && !(decimal (c.val k) > 0 && decimal (c.val k) <= 1) then return some (msg c (k ++ " must be in the range (0.0, 1.0]."))
    if c.has "-r" && c.has "-F" then return some (msg c "-r must be used solely with -f.")
    if c.has "-e" && c.has "-F" && !c.has "-f" then return some (msg c "-e must be used with -f.")
    if c.has "-names" && (c.vals "-names").length != (c.vals "-b").length then return some (msg c "Number of database name tags given does not match number of databases.")
  if c.cmd == "intersect" then
    let wo := c.has "-wo" || c.has "-wao"
    if c.has "-u" && c.has "-v" then return some (msg c "request either -u for anyHit OR -v for noHit, not both.")
    for (y,label) in [("-u","anyHit"),("-wb","writeB"),("-wo","writeOverlap")] do
      if c.has "-c" && (c.has y || (y == "-wo" && wo)) then return some (msg c ("request either -c for writeCount OR " ++ y ++ " for " ++ label ++ ", not both."))
    if wo && c.has "-wa" then return some (msg c "request either -wa for writeA OR -wo for writeOverlap, not both.")
    if wo && c.has "-wb" then return some (msg c "request either -wb for writeB OR -wo for writeOverlap, not both.")
    if c.has "-c" && (c.has "-filenames" || c.has "-names") then return some (msg c "-c cannot be used with -filenames or -names. Use -C.")
  if c.cmd == "subtract" && c.has "-v" then return some (msg c "-v option is not valid for subtract.")
  if c.cmd == "map" && (c.vals "-b").length > 1 then return some (msg c "multiple database files currently not supported for map.")
  if c.cmd == "closest" then
    let badOpt := fun m => fail (((Bed.Help.help c.cmd).err.dropEnd 1).toString ++ m ++ "\n")
    if !["ref","a","b"].contains (c.val "-D" "ref") then return some <| badOpt "*****ERROR: -D option must be followed with \"ref\", \"a\", or \"b\""
    if !["all","first","last"].contains (c.val "-t" "all") then return some <| badOpt "*****ERROR: Request \"all\", \"first\", \"last\" for Tie Mode (-t)"
    if !["each","all"].contains (c.val "-mdb" "each") then return some <| badOpt "*****ERROR: Request \"each\" or \"last\" for Multiple Database Mode (-mdb)"
    if (c.has "-fu" || c.has "-fd") && !c.has "-D" then return some (withHelp c "*****\n*****ERROR: When requesting -fu or -fd, you also need to specify -D.\n*****\n\n")
    for (k,j,side) in [("-iu","-fu","upstream"),("-id","-fd","downstream")] do
      if c.has k && c.has j then return some (withHelp c ("*****\n*****ERROR: Can't both ignore " ++ side ++ " and force " ++ side ++ ".\n*****\n\n"))
    if (c.has "-iu" || c.has "-id") && !c.has "-D" then return some (withHelp c "*****\n*****ERROR: When requesting -iu or -id, you also need to specify -D.\n*****\n\n")
    if c.has "-k" && num (c.val "-k") == 0 then return some (msg c "-k option must be followed by a positive integer value")
  if c.cmd == "merge" && c.has "-S" && !["+", "-"].contains (c.val "-S") then return some <| msg c "-S option must be followed by + or -."
  return none

end Bed.Validate

