import Xz.Types
import Xz.Frame
namespace Xz.Display

open Xz.Types

/-- argv[0] in the reference CLI; callers can supply another invocation name. -/
def defaultProgram : String := "/workspace/executable"

private def KiB : Nat := 1024
private def MiB : Nat := 1024 * KiB
private def GiB : Nat := 1024 * MiB
private def TiB : Nat := 1024 * GiB

private def padLeft (width : Nat) (s : String) (ch : Char) : String :=
  String.ofList (List.replicate (width - s.length) ch) ++ s

private def ceilMiB (bytes : Nat) : Nat := (bytes + MiB - 1) / MiB

private def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d || (twice == d && q % 2 == 1) then q+1 else q

-- Match decimal formatting of an IEEE binary64 quotient, using only naturals.
-- This matters at ties, e.g. 0.0625 and quotients very close to a decimal tie.
private def doubleNat (n : Nat) : Nat :=
  let step := 2 ^ (n.log2 - 52)
  roundEven n step * step

private def decimal (num den places : Nat) : String :=
  let n := doubleNat num
  let d := doubleNat den
  let i := n.log2
  let j := d.log2
  let down := if n * 2^j < d * 2^i then 1 else 0
  let lo := 2 ^ (52 + j + down - i)
  let hi := 2 ^ (i - (52 + j + down))
  let mant := roundEven (n * lo) (d * hi)
  let scale := 10^places
  let scaled := roundEven (mant * hi * scale) lo
  toString (scaled / scale) ++ "." ++ padLeft places (toString (scaled % scale)) '0'

/-- Short size as used in the non-terminal per-file progress summary. -/
def humanSize (bytes : Nat) : String :=
  if bytes < 10000 then s!"{bytes} B"
  else
    let (divisor, label) : Nat × String :=
      if bytes < 10000*KiB then (KiB, "KiB")
      else if bytes < 10000*MiB then (MiB, "MiB")
      else if bytes < 10000*GiB then (GiB, "GiB")
      else (TiB, "TiB")
    decimal bytes divisor 1 ++ " " ++ label

private def ratioField (compressed plain : Nat) : String :=
  if plain == 0 || 1000 * compressed > 9999 * plain then " > 9.999"
  else " = " ++ decimal compressed plain 3

/-- In both directions the numerator is the *compressed* size. -/
def progressLine (name : String) (compressed plain : Nat) : String :=
  renderPath name ++ ": " ++ humanSize compressed ++ " / " ++ humanSize plain ++
    ratioField compressed plain ++ "\n"

def ttyFinal (c : Config) (input output size : Nat) (good : Bool) : String :=
  if c.verbosity < 1 then "" else
    let comp := c.mode == "compress"
    let (packed,plain) := if comp then (output,input) else (input,output)
    let q := min 999 (input*1000 / max 1 size)
    let pct := if good then "  100 %" else if size == 0 then "  --- %" else
      padLeft 5 (toString (q/10) ++ "." ++ toString (q%10)) ' ' ++ " %"
    let counts := humanSize packed ++ " / " ++ humanSize plain ++ ratioField packed plain
    "\r" ++ pct ++ padLeft 36 counts ' ' ++ String.ofList (List.replicate 36 ' ') ++ "\n"

/-- Unit suffixes in a filter string must represent the exact value. -/
def dictionaryText (n : Nat) : String :=
  if n != 0 && n % GiB == 0 then s!"{n/GiB}GiB"
  else if n != 0 && n % MiB == 0 then s!"{n/MiB}MiB"
  else if n != 0 && n % KiB == 0 then s!"{n/KiB}KiB"
  else toString n

-- Supply host measurements explicitly to keep the rendering layer pure.
structure Hardware where
  ramBytes : Nat
  cpuThreads : Nat
  deriving Repr, Inhabited

/-- Reference runtime measurements. These are inputs to formatting, not host probes. -/
def defaultHardware : Hardware := ⟨265856708608, 32⟩

private def padRight (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

private def memoryValue (n : Nat) : String := s!"{ceilMiB n} MiB ({n} B)"

private def limitValue (n : Nat) : String :=
  if n == 0 || n == 0xffffffffffffffff then "Disabled" else memoryValue n

/-- Limit fields are in bytes; 0 denotes an unset limit, not a zero-byte cap. -/
def memoryReport (hw : Hardware) (compress decompress mtDecompress : Nat) (robot : Bool) : String :=
  let autoLimit := hw.ramBytes / 4
  let mt := if mtDecompress == 0 then autoLimit else mtDecompress
  let mt := if decompress == 0 then mt else min mt decompress
  if robot then
    String.intercalate "\t" ([hw.ramBytes, compress, decompress, mt, autoLimit, hw.cpuThreads].map toString) ++ "\n"
  else
    let row := fun (title val : String) => padRight 36 ("  " ++ title ++ ":") ++ val ++ "\n"
    "Hardware information:\n" ++
    row "Amount of physical memory (RAM)" (memoryValue hw.ramBytes) ++
    row "Number of processor threads" (toString hw.cpuThreads) ++
    "\nMemory usage limits:\n" ++
    row "Compression" (limitValue compress) ++ row "Decompression" (limitValue decompress) ++
    row "Multi-threaded decompression" (limitValue mt) ++ row "Default for -T0" (memoryValue autoLimit)

-- Defaults implied by a level; a preset selects settings, it isn't a filter.
private structure EncoderShape where
  mode : String
  nice : Nat
  mf : String
  depth : Nat
  deriving Inhabited

private def presetShape (level : Nat) (extreme : Bool) : EncoderShape :=
  if extreme then
    if level == 3 || level == 5 then ⟨"normal", 192, "bt4", 0⟩
    else ⟨"normal", 273, "bt4", 512⟩
  else
    match level with
    | 0 => ⟨"fast", 128, "hc3", 4⟩
    | 1 => ⟨"fast", 128, "hc4", 8⟩
    | 2 => ⟨"fast", 273, "hc4", 24⟩
    | 3 => ⟨"fast", 273, "hc4", 48⟩
    | 4 => ⟨"normal", 16, "bt4", 0⟩
    | 5 => ⟨"normal", 32, "bt4", 0⟩
    | _ => ⟨"normal", 64, "bt4", 0⟩

private def lzmaText (lzma1 decode : Bool) (dict lc lp pb : Nat) (sh : EncoderShape) : String :=
  let key := if lzma1 then "--lzma1" else "--lzma2"
  let basic := key ++ "=dict=" ++ dictionaryText dict
  let props := s!",lc={lc},lp={lp},pb={pb}"
  if decode then basic ++ (if lzma1 then props else "") else
    basic ++ props ++ s!",mode={sh.mode},nice={sh.nice},mf={sh.mf},depth={sh.depth}"

-- Resolve already parsed filters for display. Validation and codec selection
-- live in the command-line/coder layer, not in this module.
private structure LzOptions where
  dict : Nat
  lc : Nat
  lp : Nat
  pb : Nat
  shape : EncoderShape
  deriving Inhabited

private def lzPreset (level : Nat) (extreme : Bool) : LzOptions :=
  ⟨presetDict level, 3, 0, 2, presetShape level extreme⟩

private def fromConfig (c : Config) : LzOptions :=
  ⟨dictionary c, c.lc, c.lp, c.pb, presetShape c.preset c.extreme⟩

private def sizeOption? (s : String) : Option Nat := do
  let chars := s.toList
  let n ← (String.ofList (chars.takeWhile Char.isDigit)).toNat?
  match (String.ofList (chars.dropWhile Char.isDigit)).toLower with
  | "" | "b" => return n
  | "k" | "kb" | "kib" => return n * KiB
  | "m" | "mb" | "mib" => return n * MiB
  | "g" | "gb" | "gib" => return n * GiB
  | _ => none

private def optionPairs (s : String) : List (String × String) :=
  let s := ((s.trimAscii.dropPrefix "=").dropPrefix ":").toString
  (s.splitOn ",").filterMap fun item =>
    match item.splitOn "=" with
    | [k, v] => some (k.trimAscii.toString, v.trimAscii.toString)
    | _ => none

-- Order matters: "preset" resets earlier overrides, not later ones.
private def applyLzOpt (o : LzOptions) (p : String × String) : LzOptions :=
  let v := p.2
  match p.1 with
  | "preset" =>
    let extreme := v.endsWith "e"
    let level := if extreme then (v.dropEnd 1).toString else v
    match level.toNat? with
    | some n => if n ≤ 9 then lzPreset n extreme else o
    | none => o
  | "dict" => { o with dict := (sizeOption? v).getD o.dict }
  | "lc" => { o with lc := v.toNat?.getD o.lc }
  | "lp" => { o with lp := v.toNat?.getD o.lp }
  | "pb" => { o with pb := v.toNat?.getD o.pb }
  | "mode" => { o with shape := { o.shape with mode := v } }
  | "nice" => { o with shape := { o.shape with nice := v.toNat?.getD o.shape.nice } }
  | "mf" => { o with shape := { o.shape with mf := v } }
  | "depth" => { o with shape := { o.shape with depth := v.toNat?.getD o.shape.depth } }
  | _ => o

private inductive DisplayFilter where
  | lzma (one : Bool) (o : LzOptions)
  | delta (distance : Nat)
  | bcj (kind : String) (start : Nat)
  | other (kind options : String)

private def resolveFilter (c : Config) (f : Filter) : DisplayFilter :=
  let kind := (f.name.dropPrefix "--").toString
  let opts := optionPairs f.options
  let number := fun k (init : Nat) =>
    opts.foldl (fun n p => if p.1 == k then (sizeOption? p.2).getD n else n) init
  match kind with
  | "lzma1" | "lzma2" => .lzma (kind == "lzma1") (opts.foldl applyLzOpt (fromConfig c))
  | "delta" => .delta (number "dist" 1)
  | "x86" | "arm" | "armthumb" | "arm64" | "riscv" | "powerpc" | "ia64" | "sparc" =>
    .bcj kind (number "start" 0)
  | _ => .other kind f.options

private def resolveChain (c : Config) (fs : List Filter) : List DisplayFilter :=
  if fs.isEmpty then [.lzma (c.format == "lzma") (fromConfig c)]
  else fs.map (resolveFilter c)

private def DisplayFilter.text (decode : Bool) : DisplayFilter → String
  | .lzma one o => lzmaText one decode o.dict o.lc o.lp o.pb o.shape
  | .delta n => s!"--delta=dist={n}"
  | .bcj k n => "--" ++ k ++ (if n == 0 then "" else s!"=start={n}")
  | .other k opts => "--" ++ k ++ (if opts.isEmpty then "" else "=" ++ opts)

private def primaryFilters (c : Config) : List Filter :=
  if c.filters.isEmpty then (c.chains.lookup 0).getD [] else c.filters

/-- Effective options in encoder order, independent of file names and counters. -/
def filterChainText (c : Config) (filters : List Filter := primaryFilters c) : String :=
  String.intercalate " " ((resolveChain c filters).map (DisplayFilter.text false))

private def chainInputs (c : Config) : List (Nat × List Filter) :=
  (List.range 10).filterMap fun i =>
    if (c.blockList.isEmpty && i == 0) || c.blockList.any (·.1 == i) then
      some (i, if i == 0 then primaryFilters c else (c.chains.lookup i).getD [])
    else none

/-- Resource figures from the coding plan, *in bytes*, not file byte counts.
    `threads = 1` omits the "Using up to" diagnostic. -/
structure CodingUsage where
  threads : Nat
  requiredBytes : Nat
  decoderBytes : Nat
  deriving Inhabited, Repr

-- A display estimate for drivers without codec telemetry. For ordinary LZ
-- match finders: window + hash tables + one link (HC) or two (BT) per slot.
-- Fixed coder/workspace overheads are calibrated to the reference build;
-- this estimate is not an allocator contract or a memory-limit check.
private def hashEntries (dict : Nat) (mf : String) : Nat :=
  if mf == "bt2" then 65536 else
    let three := mf.endsWith "3"
    let main := max 65536 (2 ^ (dict - 1).log2)
    let main := if main ≤ 2^24 then main else if three then 2^24 else main / 2
    main + 1024 + (if three then 0 else 65536)

private def encoderBytes (o : LzOptions) : Nat :=
  let links := if o.shape.mf.startsWith "hc" then 1 else 2
  let index := 4 * (hashEntries o.dict o.shape.mf + links * (o.dict + 1))
  3 * o.dict / 2 + index + (512 + 356) * KiB

private def chainSizes (fs : List DisplayFilter) : Nat × Nat × Nat :=
  fs.foldl (fun (enc, dec, dict) f => match f with
    | .lzma _ o => (enc + encoderBytes o, dec + o.dict + 64 * KiB, max dict o.dict)
    | _ => (enc + 4 * KiB, dec + 4 * KiB, dict)) (0, 0, 0)

/-- Default display model for a resolved config. Drivers with exact allocator
    figures, adjusted thread counts, or a forced one-worker MT encoder can
    pass the resolved plan as `verboseHeader c (usage := some plan)`. -/
def referenceUsage (c : Config) (hw : Hardware := defaultHardware) : CodingUsage :=
  let (enc, dec, _) := (chainInputs c).foldl (fun (e, d, w) entry =>
    let (ec, dc, wc) := chainSizes (resolveChain (Frame.configured c entry.1) entry.2)
    (max e ec, max d dc, max w wc)) (0, 0, 0)
  let compress := c.mode == "compress"
  let mt := compress && (c.format == "xz" || c.format == "auto") && !c.forceSingle
  if mt then
    let n := if c.threads == 0 then max hw.cpuThreads 1 else c.threads
    let block := Frame.blockMax c
    ⟨n, n * (enc + 3 * block), dec⟩
  else
    ⟨1, if compress then enc else dec, dec⟩

/-- Verbose initialization stderr. Emit *once*, before opening the first
    file (even if open fails). Normal .xz decompression/testing has no header.
    This function has no effect on exits, warnings, or memory limits. -/
def verboseHeader (c : Config) (name : String := defaultProgram) (hw : Hardware := defaultHardware)
    (usage : Option CodingUsage := none) : String :=
  let compress := c.mode == "compress"
  let hasChain := compress || (c.format == "raw" && (c.mode == "decompress" || c.mode == "test"))
  let flushing := compress && c.flushTimeout > 0 && !c.forceSingle
  let note := if flushing && c.verbosity >= 0 then name ++ ": Switching to single-threaded mode due to --flush-timeout\n" else ""
  if c.verbosity < 2 || c.info != "" || !hasChain then note else
    let figures := match usage with
      | some u => u
      | none => referenceUsage (if flushing then { c with forceSingle := true } else c) hw
    let line := fun (s : String) => name ++ ": " ++ s ++ "\n"
    let chains := chainInputs c
    let filterLines := if chains.any (·.1 == 0) then line ("Filter chain: " ++ filterChainText c) else ""
    let limit := if compress then c.memComp else c.memDec
    let limitMsg := if limit == 0 || limit == 0xffffffffffffffff then "The limiter is disabled." else if limit < MiB then s!"The limit is {limit} B." else s!"The limit is {ceilMiB limit} MiB."
    filterLines ++ note ++
      (if figures.threads > 1 || (compress && !flushing && !c.forceSingle && (c.format == "xz" || c.format == "auto")) then line s!"Using up to {figures.threads} threads." else "") ++
      line s!"{ceilMiB figures.requiredBytes} MiB of memory is required. {limitMsg}" ++
      (if compress then line s!"Decompression will need {ceilMiB figures.decoderBytes} MiB of memory." else "")

/-- Non-terminal completion stderr, once per successful file, including any
    repeated paths. Counts are compressed/plain in *both* directions. -/
def verboseFile (c : Config) (path : String) (compressed plain : Nat) (succeeded : Bool := true) : String :=
  if c.verbosity < 1 || c.info != "" || c.mode == "list" || !succeeded then ""
  else progressLine path compressed plain

/-- File-specific failure text is separate from both phases of verbosity;
    even at normal verbosity the driver reports the underlying reason. -/
def fileError (c : Config) (path reason : String) (name : String := defaultProgram) : String :=
  if c.verbosity ≤ -2 then "" else name ++ ": " ++ renderPath path ++ ": " ++ reason ++ "\n"

-- Keep the short and long forms in sync without re-wrapping the reference text.
private def usage (name : String) : String :=
  "Usage: " ++ name ++ " [OPTION]... [FILE]...\n" ++
  "Compress or decompress FILEs in the .xz format.\n" ++
  "\n" ++
  "Mandatory arguments to long options are mandatory for short options too.\n" ++
  "\n"

private def operationRows : String :=
  "  -z, --compress      force compression\n" ++
  "  -d, --decompress    force decompression\n" ++
  "  -t, --test          test compressed file integrity\n" ++
  "  -l, --list          list information about .xz files\n"

private def modifierRows : String :=
  "  -k, --keep          keep (don't delete) input files\n" ++
  "  -f, --force         force overwrite of output file and (de)compress links\n" ++
  "  -c, --stdout        write to standard output and don't delete input files\n"

private def presetRows : String :=
  "  -0 ... -9           compression preset; default is 6; take compressor *and*\n" ++
  "                      decompressor memory usage into account before using 7-9!\n" ++
  "  -e, --extreme       try to improve compression ratio by using more CPU time;\n" ++
  "                      does not affect decompressor memory requirements\n" ++
  "  -T, --threads=NUM   use at most NUM threads; the default is 0 which uses as\n" ++
  "                      many threads as there are processor cores\n"

private def verbosityRows : String :=
  "  -q, --quiet         suppress warnings; specify twice to suppress errors too\n" ++
  "  -v, --verbose       be verbose; specify twice for even more verbose\n"

private def versionRow : String :=
  "  -V, --version       display the version number and exit\n"

private def footer : String :=
  "\n" ++
  "With no FILE, or when FILE is -, read standard input.\n" ++
  "\n" ++
  "Report bugs to <xz@tukaani.org> (in English or Finnish).\n" ++
  "XZ Utils home page: <https://tukaani.org/xz/>\n"

def shortHelp (name : String) : String :=
  usage name ++ operationRows ++ modifierRows ++ presetRows ++ verbosityRows ++
  "  -h, --help          display this short help and exit\n" ++
  "  -H, --long-help     display the long help (lists also the advanced options)\n" ++ versionRow ++ footer

private def extendedModifiers : String :=
  "      --no-sync       don't synchronize the output file to the storage device\n" ++
  "                      before removing the input file\n" ++
  "      --single-stream decompress only the first stream, and silently ignore\n" ++
  "                      possible remaining input data\n" ++
  "      --no-sparse     do not create sparse files when decompressing\n" ++
  "  -S, --suffix=.SUF   use the suffix '.SUF' on compressed files\n" ++
  "      --files[=FILE]  read filenames to process from FILE; if FILE is omitted,\n" ++
  "                      filenames are read from the standard input; filenames\n" ++
  "                      must be terminated with the newline character\n" ++
  "      --files0[=FILE] like --files but use the null character as terminator\n"

private def formatRows : String :=
  "  -F, --format=FORMAT file format to encode or decode; possible values are\n" ++
  "                      'auto' (default), 'xz', 'lzma', 'lzip', and 'raw'\n" ++
  "  -C, --check=NAME    integrity check type: 'none' (use with caution), 'crc32',\n" ++
  "                      'crc64' (default), or 'sha256'\n" ++
  "      --ignore-check  don't verify the integrity check when decompressing\n"

private def extraCompressionRows : String :=
  "      --block-size=SIZE\n" ++
  "                      start a new .xz block after every SIZE bytes of input;\n" ++
  "                      use this to set the block size for threaded compression\n" ++
  "      --block-list=BLOCKS\n" ++
  "                      start a new .xz block after the given comma-separated\n" ++
  "                      intervals of uncompressed data; optionally, specify a\n" ++
  "                      filter chain number (0-9) followed by a ':' before the\n" ++
  "                      uncompressed data size\n" ++
  "      --flush-timeout=NUM\n" ++
  "                      when compressing, if more than NUM milliseconds has\n" ++
  "                      passed since the previous flush and reading more input\n" ++
  "                      would block, all pending data is flushed out\n" ++
  "      --memlimit-compress=LIMIT\n" ++
  "      --memlimit-decompress=LIMIT\n" ++
  "      --memlimit-mt-decompress=LIMIT\n" ++
  "  -M, --memlimit=LIMIT\n" ++
  "                      set memory usage limit for compression, decompression,\n" ++
  "                      threaded decompression, or all of these; LIMIT is in\n" ++
  "                      bytes, % of RAM, or 0 for defaults\n" ++
  "      --no-adjust     if compression settings exceed the memory usage limit,\n" ++
  "                      give an error instead of adjusting the settings downwards\n"

private def customRows : String :=
  "  --filters=FILTERS   set the filter chain using the liblzma filter string\n" ++
  "                      syntax; use --filters-help for more information\n" ++
  "  --filters1=FILTERS ... --filters9=FILTERS\n" ++
  "                      set additional filter chains using the liblzma filter\n" ++
  "                      string syntax to use with --block-list\n" ++
  "  --filters-help      display more information about the liblzma filter string\n" ++
  "                      syntax and exit\n" ++
  "\n" ++
  "  --lzma1[=OPTS]\n" ++
  "  --lzma2[=OPTS]      LZMA1 or LZMA2; OPTS is a comma-separated list of zero or\n" ++
  "                      more of the following options (valid values; default):\n" ++
  "                        preset=PRE  reset options to a preset (0-9[e])\n" ++
  "                        dict=NUM    dictionary size (4KiB - 1536MiB; 8MiB)\n" ++
  "                        lc=NUM      number of literal context bits (0-4; 3)\n" ++
  "                        lp=NUM      number of literal position bits (0-4; 0)\n" ++
  "                        pb=NUM      number of position bits (0-4; 2)\n" ++
  "                        mode=MODE   compression mode (fast, normal; normal)\n" ++
  "                        nice=NUM    nice length of a match (2-273; 64)\n" ++
  "                        mf=NAME     match finder (hc3, hc4, bt2, bt3, bt4; bt4)\n" ++
  "                        depth=NUM   maximum search depth; 0=automatic (default)\n" ++
  "\n" ++
  "  --x86[=OPTS]        x86 BCJ filter (32-bit and 64-bit)\n" ++
  "  --arm[=OPTS]        ARM BCJ filter\n" ++
  "  --armthumb[=OPTS]   ARM-Thumb BCJ filter\n" ++
  "  --arm64[=OPTS]      ARM64 BCJ filter\n" ++
  "  --powerpc[=OPTS]    PowerPC BCJ filter (big endian only)\n" ++
  "  --ia64[=OPTS]       IA-64 (Itanium) BCJ filter\n" ++
  "  --sparc[=OPTS]      SPARC BCJ filter\n" ++
  "  --riscv[=OPTS]      RISC-V BCJ filter\n" ++
  "                      Valid OPTS for all BCJ filters:\n" ++
  "                        start=NUM   start offset for conversions (default=0)\n" ++
  "\n" ++
  "  --delta[=OPTS]      Delta filter; valid OPTS (valid values; default):\n" ++
  "                        dist=NUM    distance between bytes being subtracted\n" ++
  "                                    from each other (1-256; 1)\n"

def longHelp (name : String) : String :=
  usage name ++ " Operation mode:\n\n" ++ operationRows ++
  "\n Operation modifiers:\n\n" ++ modifierRows ++ extendedModifiers ++
  "\n Basic file format and compression options:\n\n" ++ formatRows ++ presetRows ++ extraCompressionRows ++
  "\n Custom filter chain for compression (an alternative to using presets):\n\n" ++ customRows ++
  "\n Other options:\n\n" ++ verbosityRows ++
  "  -Q, --no-warn       make warnings not affect the exit status\n" ++
  "      --robot         use machine-parsable messages (useful for scripts)\n" ++
  "\n" ++
  "      --info-memory   display the total amount of RAM and the currently active\n" ++
  "                      memory usage limits, and exit\n" ++
  "  -h, --help          display the short help (lists only the basic options)\n" ++
  "  -H, --long-help     display this long help and exit\n" ++ versionRow ++ footer

private def filterPatterns : List String :=
  ["lzma2:preset=<0-9[e]>,dict=<4KiB-1536MiB>,lc=<0-4>,lp=<0-4>,pb=<0-4>," ++
     "mode=<fast|normal>,nice=<2-273>,mf=<hc3|hc4|bt2|bt3|bt4>,depth=<0-4294967295>"] ++
  (["x86", "arm", "armthumb", "arm64", "riscv", "powerpc", "ia64", "sparc"].map
    fun key => key ++ ":start=<0-4294967295>") ++ ["delta:dist=<1-256>"]

private def filterIntro : String :=
  "Filter chains are set using the --filters=FILTERS or --filters1=FILTERS ...\n" ++
  "--filters9=FILTERS options. Each filter in the chain can be separated by\n" ++
  "spaces or '--'. Alternatively a preset <0-9>[e] can be specified instead of\n" ++
  "a filter chain.\n" ++
  "\n" ++
  "The supported filters and their options are:\n"

def filtersHelp (robot : Bool) : String :=
  (if robot then "" else filterIntro) ++ String.intercalate "\n" filterPatterns ++ "\n"

def versionText (robot : Bool) : String :=
  if robot then "XZ_VERSION=50080022\nLIBLZMA_VERSION=50080022\n"
  else "xz (XZ Utils) 5.8.2\nliblzma 5.8.2\n"

/-- Informational stdout, including its final LF. Accept option names with or
    without their leading dashes. An unselected/unknown request produces no text. -/
def infoText (c : Config) (name : String := defaultProgram) (hw : Hardware := defaultHardware) : String :=
  match c.info with
  | "help" | "--help" | "-h" => shortHelp name
  | "long-help" | "--long-help" | "-H" => longHelp name
  | "filters-help" | "--filters-help" => filtersHelp c.robot
  | "version" | "--version" | "-V" => versionText c.robot
  | "info-memory" | "--info-memory" | "memory" => memoryReport hw c.memComp c.memDec c.memMtDec c.robot
  | _ => ""

end Xz.Display
