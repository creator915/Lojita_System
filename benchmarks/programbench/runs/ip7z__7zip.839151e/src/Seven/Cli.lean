import Seven.Types
import Seven.UpdatePolicy
namespace Seven.Cli
open Seven.Types

def banner := "\n7-Zip (a) 26.00 (x64) : Copyright (c) 1999-2026 Igor Pavlov : 2026-02-12\n 64-bit locale=C.UTF-8 Threads:32 OPEN_MAX:1024\n"
def helpText := banner ++ "\nUsage: 7za <command> [<switches>...] <archive_name> [<file_names>...] [@listfile]\n\n<Commands>\n  a : Add files to archive\n  b : Benchmark\n  d : Delete files from archive\n  e : Extract files from archive (without using directory names)\n  h : Calculate hash values for files\n  i : Show information about supported formats\n  l : List contents of archive\n  rn : Rename files in archive\n  t : Test integrity of archive\n  u : Update files to archive\n  x : eXtract files with full paths\n\n<Switches>\n  -- : Stop switches and @listfile parsing\n  -ai[r[-|0]][m[-|2]][w[-]]{@listfile|!wildcard} : Include archives\n  -ax[r[-|0]][m[-|2]][w[-]]{@listfile|!wildcard} : eXclude archives\n  -ao{a|s|t|u} : set Overwrite mode\n  -an : disable archive_name field\n  -bb[0-3] : set output log level\n  -bd : disable progress indicator\n  -bs{o|e|p}{0|1|2} : set output stream for output/error/progress line\n  -bt : show execution time statistics\n  -i[r[-|0]][m[-|2]][w[-]]{@listfile|!wildcard} : Include filenames\n  -m{Parameters} : set compression Method\n    -mmt[N] : set number of CPU threads\n    -mx[N] : set compression level: -mx1 (fastest) ... -mx9 (ultra)\n  -o{Directory} : set Output directory\n  -p{Password} : set Password\n  -r[-|0] : Recurse subdirectories for name search\n  -sa{a|e|s} : set Archive name mode\n  -scc{UTF-8|WIN|DOS} : set charset for console input/output\n  -scs{UTF-8|UTF-16LE|UTF-16BE|WIN|DOS|{id}} : set charset for list files\n  -scrc[CRC32|CRC64|SHA256|SHA1|XXH64|*] : set hash function for x, e, h commands\n  -sdel : delete files after compression\n  -seml[.] : send archive by email\n  -sfx[{name}] : Create SFX archive\n  -si[{name}] : read data from stdin\n  -slp : set Large Pages mode\n  -slt : show technical information for l (List) command\n  -snh : store hard links as links\n  -snl : store symbolic links as links\n  -sni : store NT security information\n  -sns[-] : store NTFS alternate streams\n  -so : write data to stdout\n  -spd : disable wildcard matching for file names\n  -spe : eliminate duplication of root folder for extract command\n  -spf[2] : use fully qualified file paths\n  -ssc[-] : set sensitive case mode\n  -sse : stop archive creating, if it can't open some input file\n  -ssp : do not change Last Access Time of source files while archiving\n  -ssw : compress shared files\n  -stl : set archive timestamp from the most recently modified file\n  -stm{HexMask} : set CPU thread affinity mask (hexadecimal number)\n  -stx{Type} : exclude archive type\n  -t{Type} : Set type of archive\n  -u[-][p#][q#][r#][x#][y#][z#][!newArchiveName] : Update options\n  -v{Size}[b|k|m|g] : Create volumes\n  -w[{path}] : assign Work directory. Empty path means a temporary directory\n  -x[r[-|0]][m[-|2]][w[-]]{@listfile|!wildcard} : eXclude filenames\n  -y : assume Yes on all queries\n"
def infoText := "\nFormats:\n   C...F..........c.a.m+..  7z       7z            7 z BC AF ' 1C\n    ...F..................  Cab      cab           M S C F 00 00 00 00\n    ......................  Split    001           \n   CK.....................  bzip2    bz2 bzip2 tbz2 (.tar) tbz (.tar) B Z h\n   CK.................m+..  gzip     gz gzip tgz (.tar) tpz (.tar) apk (.tar) 1F 8B 08\n    K.....O...............  lzma     lzma          \n    K.....................  lzma86   lzma86        \n   C......O...LH......m+..  tar      tar ova       offset=257 u s t a r\n   CK.....................  xz       xz txz (.tar) FD 7 z X Z 00\n   C...FMG........c.a.m+..  zip      zip z01 zipx jar xpi odt ods docx xlsx epub ipa apk appx P K 03 04  ||  P K 05 06  ||  P K 06 06  ||  P K 07 08 P K  ||  P K 0 0 P K\n    K.....................  zstd     zst tzst (.tar) ( B5 / FD\n   CK.....O.....XC........  Hash     sha256 sha512 sha384 sha224 sha512-224 sha512-256 sha3-224 sha3-256 sha3-384 sha3-512 sha1 sha2 sha3 sha md5 blake2s blake2b blake2sp xxh64 crc32 crc64 cksum asc \n\nCodecs:\n   4ED   303011B BCJ2\n    EDF  3030103 BCJ\n    EDF  3030205 PPC\n    EDF  3030401 IA64\n    EDF  3030501 ARM\n    EDF  3030701 ARMT\n    EDF  3030805 SPARC\n    EDF        A ARM64\n    EDF        B RISCV\n    EDF    20302 Swap2\n    EDF    20304 Swap4\n    ED     40202 BZip2\n    ED         0 Copy\n    ED     40109 Deflate64\n    ED     40108 Deflate\n    EDF        3 Delta\n    ED        21 LZMA2\n    ED     30101 LZMA\n    ED     30401 PPMD\n    EDF  6F10701 7zAES\n    EDF  6F00181 AES256CBC\n\nHashers:\n      4        1 CRC32\n     20      201 SHA1\n     32        A SHA256\n      8      211 XXH64\n      8        4 CRC64\n"

def fileCmd (cmd : String) := ["a", "d", "rn", "u"].contains cmd
def readCmd (cmd : String) := ["e","x","t","l"].contains cmd

def beforeList (s : String) := (s.splitOn "!").head!
def volSize? (v : String) : Option Nat := do
  let cs := v.toLower.toList
  let n ← (String.ofList (cs.takeWhile Char.isDigit)).toNat?
  let m ← match String.ofList (cs.dropWhile Char.isDigit) with
    | "" | "b" => some 1
    | "k" => some 1024
    | "m" => some (1024^2)
    | "g" => some (1024^3)
    | _ => none
  return n*m

def defaultFd (o : Options) : Nat :=
  match o.val? "-bso" with
  | some n => n.toNat?.getD 1
  | none => if o.has "-so" then 0 else 1
def errFd (o : Options) : Nat := ((o.val? "-bse").bind String.toNat?).getD 2
def title (o : Options) := if o.has "-ba" then "" else banner ++ "\n"
def bb (o : Options) := ((o.val? "-bb").map (fun s => s.toNat?.getD 1)).getD 0
def cmdError (s : String) := "\n\nCommand Line Error:\n" ++ s ++ "\n"
def sysError (s : String) := "\n\nSystem ERROR:\n" ++ s ++ "\n"
def genError (s : String) := "\n\nERROR:\n" ++ s ++ "\n"
def invalidArg := "E_INVALIDARG : One or more arguments are invalid"
def notImpl := "E_NOTIMPL : Not implemented"

def keys := ["--help","-?","-h","-an","-ao","-ai","-ax","-bb","-bd","-ba","-bse","-bso","-bsp","-bt","-i","-m","-o","-p","-r","-sa","-scc","-scs","-scrc","-sdel","-seml","-sfx","-si","-slp","-slt","-snh","-snl","-sni","-sns","-snc","-snt","-snz","-sno","-snr","-so","-spd","-spe","-spf","-spm","-sps","-ssc","-sse","-ssp","-ssw","-stl","-stm","-stx","-stp","-spt","-saa","-t","-u","-v","-w","-x","-y"]

def checkSwitch (sw : String) (prev : List String) : Except String Unit := do
  let s := sw.toLower
  let some key := keys.find? (fun k => s.startsWith k) | throw ("Unknown switch:\n" ++ sw)
  let val := (sw.drop key.length).toString
  if !(["-i","-x","-ai","-ax","-m","-stx","-u","-v","-scrc"].contains key) && prev.any (fun p => p.toLower.startsWith key) then
    throw ("Multiple instances for switch:\n" ++ sw)
  let minLen := if ["-i","-ai","-x","-ax"].contains key then 2 else if ["-ao","-bse","-bso","-bsp","-m","-o","-sa","-t","-v","-stx"].contains key then 1 else 0
  if val.length < minLen then throw ("Too short switch:\n" ++ sw)
  let post := match key with
    | "-ao" => "astu"
    | "-bse" | "-bso" | "-bsp" => "012"
    | "-sa" => "aes"
    | "-r" => "-0"
    | "-ssc" | "-sns" | "-slp" | "-snc" | "-snl" | "-snh" => "-"
    | "-seml" => "."
    | _ => ""
  if post != "" then
    if val.length > 1 then throw ("Too long switch:\n" ++ sw)
    if val != "" && !post.contains val.toLower then throw ("Incorrect switch postfix:\n" ++ sw)
  if val != "" && ["--help","-?","-h","-an","-bd","-ba","-bt","-sdel","-slt","-so","-spd","-spe","-sse","-ssp","-ssw","-stl","-y"].contains key then
    throw ("Too long switch:\n" ++ sw)
  if key == "-bb" && val != "" && val.toNat?.isNone then throw ("Unsupported switch postfix -bb\n" ++ val)

def splitArgs (args : List String) : Except String (List String × List String) := do
  let mut ss : List String := []
  let mut ns : List String := []
  let mut stop := false
  for a in args do
    if !stop && a == "--" then stop := true; ss := a::ss
    else if !stop && a.startsWith "-" then
      checkSwitch a ss
      ss := a::ss
    else ns := (if stop && a.startsWith "@" then String.singleton (Char.ofNat 1) ++ a else a)::ns
  return (ss.reverse, ns.reverse)

def parse (ss ns : List String) : Except String Options := do
  let some command := ns.head? | throw "The command must be specified"
  let cmd := command.toLower
  if !(fileCmd cmd || readCmd cmd || ["b","i","h"].contains cmd) then throw ("Unsupported command:\n" ++ command)
  let o : Options := { cmd, switches := ss }
  for sw in ss do
    let s := sw.toLower
    for k in ["-scc","-scs"] do
      if s.startsWith k then
        let v := (s.drop k.length).toString
        if !(["utf-8","win","dos"].contains v || (k == "-scs" && (["utf-16le","utf-16be"].contains v || v.toNat?.isSome))) then throw ("Unsupported charset:\n" ++ v)
    if s.startsWith "-spf" && !(["-spf","-spf2"].contains s) then throw ("Unsupported -spf:\n" ++ (sw.drop 4).toString)
    if s.startsWith "-v" && fileCmd cmd then
      let v := (sw.drop 2).toString
      let some n := volSize? v | throw ("Incorrect volume size:\n" ++ v)
      if n == 0 then throw "zero size last volume is not allowed"
    if ["-i","-x","-ax","-ai"].any (fun k => s.startsWith k) && !(s.contains "!" || s.contains "@") then
      throw ("Incorrect wildcard type marker\n" ++ (sw.drop (if s.startsWith "-a" then 3 else 2)).toString)
    if fileCmd cmd && s.startsWith "-u" && s != "-u-" then
      let v := (sw.drop 2).toString
      let mask := beforeList v
      if (Seven.UpdatePolicy.parseMask .update mask).isOk == false || (v.contains '!' && ((v.drop (mask.length+1)).isEmpty)) then
        throw ("incorrect update switch command\n" ++ v)
  let xs := ns.drop 1
  let noArc := ["i","b","h"].contains cmd || o.has "-an" || (readCmd cmd && (o.val? "-si").isSome)
  if !noArc && xs.isEmpty then throw "Cannot find archive name"
  let rawArc := if noArc then "" else xs.head!
  let arc := if rawArc.startsWith (String.singleton (Char.ofNat 1)) then (rawArc.drop 1).toString else rawArc
  if !noArc && arc.isEmpty then throw "Archive name cannot by empty"
  let names := if noArc then xs else xs.drop 1
  if names.contains "" then throw "Empty file path"
  if cmd == "rn" && names.length % 2 == 1 then throw ("There is no second file name for rename pair:\n" ++ names.getLast!)
  return {o with arc, names}

def ext (p : String) := Id.run do
  let file := (p.splitOn "/").getLast!
  let parts := file.toLower.splitOn "."
  if parts.length < 2 then return ""
  return parts.getLast!

def byExt (e : String) : String :=
  if ["zip","zipx","jar","xpi","epub","docx","xlsx","ods","odt","apk","appx","ipa"].contains e then "zip"
  else if ["gz","gzip","tgz","tpz"].contains e then "gzip"
  else if ["bz2","bzip2","tbz2","tbz"].contains e then "bzip2"
  else if ["xz","txz"].contains e then "xz"
  else if ["tar","ova"].contains e then "tar"
  else if ["zst","tzst"].contains e then "zstd"
  else if ["sha256","sha512","sha224","sha384","sha512-224","sha512-256","sha3-224","sha3-256","sha3-384","sha3-512","sha1","sha2","sha3","md5","blake2s","blake2b","blake2sp","cksum","crc32","crc64","xxh64","sha","asc"].contains e then "hash"
  else if ["7z","cab","lzma","lzma86"].contains e then e
  else if e == "001" then "split" else ""
def knownFmt (f : String) := ["7z","cab","zip","tar","gzip","bzip2","xz","split","lzma","lzma86","zstd","hash"].contains f
def forced (o : Options) := (((o.val? "-t").getD "").toLower.splitOn ":").head!
def format (o : Options) :=
  let v := forced o
  let f := byExt (ext o.arc)
  if v != "" && v != "*" && v != "#" then v else if o.has "-saa" || f == "" then "7z" else f
def arcName (o : Options) := Id.run do
  let typ := format o
  let extension := match typ with | "bzip2" => "bz2" | "gzip" => "gz" | "hash" => "sha256" | _ => typ
  if o.has "-sae" then return o.arc
  if o.has "-saa" || ((ext o.arc).isEmpty && !o.arc.endsWith ".") then return o.arc ++ "." ++ extension
  if o.arc.endsWith "." then return (o.arc.dropEnd 1).toString
  return o.arc

end Seven.Cli
