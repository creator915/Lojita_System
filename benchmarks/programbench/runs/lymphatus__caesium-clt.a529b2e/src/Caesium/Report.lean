import Caesium.Types
namespace Caesium.Report
open Caesium.Types

def helpLong : String := "A fast and efficient lossy and/or lossless image compression tool\n\nUsage: executable [OPTIONS] <--quality <QUALITY>|--lossless|--max-size <MAX_SIZE>> <--output <OUTPUT>|--same-folder-as-input> [FILES]...\n\nArguments:\n  [FILES]...\n          Input files or directories to process\n\nOptions:\n  -q, --quality <QUALITY>\n          Compression quality [0-100], higher values mean better quality\n\n      --lossless\n          Use lossless compression (may increase file size for some formats)\n\n      --max-size <MAX_SIZE>\n          Target maximum file size in bytes or human-readable format (e.g., 100KB, 0.5MB)\n\n      --width <WIDTH>\n          Output image width in pixels (preserves the aspect ratio if height not set)\n\n      --height <HEIGHT>\n          Output image height in pixels (preserves the aspect ratio if width not set)\n\n      --long-edge <LONG_EDGE>\n          Size in pixels for the longest edge of the image\n\n      --short-edge <SHORT_EDGE>\n          Size in pixels for the shortest edge of the image\n\n      --no-upscale\n          Prevents upscaling of the image when resizing\n\n  -o, --output <OUTPUT>\n          Output directory path\n\n      --same-folder-as-input\n          Use input file's directory as output (WARNING: may overwrite originals)\n\n      --format <FORMAT>\n          Convert to the selected output format or keep the original\n          \n          [default: original]\n          [possible values: jpeg, png, gif, webp, tiff, original]\n\n      --png-opt-level <PNG_OPT_LEVEL>\n          PNG optimization level [0-6], higher values provide better compression\n          \n          [default: 3]\n\n      --jpeg-chroma-subsampling <JPEG_CHROMA_SUBSAMPLING>\n          Chroma subsampling for JPEG files\n          \n          [default: auto]\n          [possible values: 4:4:4, 4:2:2, 4:2:0, 4:1:1, auto]\n\n      --jpeg-baseline\n          Output baseline JPEG instead of progressive (default)\n\n      --zopfli\n          Use zopfli for PNG optimization (significantly slower but better compression)\n\n  -e, --exif\n          Keep EXIF metadata during compression\n\n      --keep-dates\n          Preserve original file timestamps\n\n      --strip-icc\n          Strips ICC profile info on JPG files, ignoring the -e flag\n\n      --suffix <SUFFIX>\n          Add suffix to output filenames\n\n  -R, --recursive\n          Scan subfolders recursively when input is a directory\n\n  -S, --keep-structure\n          Preserve directory structure (requires -R/--recursive)\n\n  -d, --dry-run\n          Simulate compression without writing files\n\n      --threads <THREADS>\n          Number of parallel jobs (0 = auto-detect, max = available processors)\n          \n          [default: 0]\n\n  -O, --overwrite <OVERWRITE>\n          Policy for handling existing output files\n\n          Possible values:\n          - all:    Always overwrite existing files\n          - never:  Never overwrite existing files\n          - bigger: Overwrite only if the existing file is bigger\n          \n          [default: all]\n\n      --min-savings <MIN_SAVINGS>\n          Minimum compression savings required to write an output file. Use percentage (e.g., '10%', '1.5%'), absolute size (e.g., '100KB', '1MB'), or plain number as bytes\n\n  -Q, --quiet\n          Suppress all output\n\n      --verbose <VERBOSE>\n          Verbosity level: 0 = quiet, 1 = progress only, 2 = errors only, 3 = all\n          \n          [default: 1]\n\n  -h, --help\n          Print help (see a summary with '-h')\n\n  -V, --version\n          Print version\n"
def helpShort : String := "A fast and efficient lossy and/or lossless image compression tool\n\nUsage: executable [OPTIONS] <--quality <QUALITY>|--lossless|--max-size <MAX_SIZE>> <--output <OUTPUT>|--same-folder-as-input> [FILES]...\n\nArguments:\n  [FILES]...  Input files or directories to process\n\nOptions:\n  -q, --quality <QUALITY>\n          Compression quality [0-100], higher values mean better quality\n      --lossless\n          Use lossless compression (may increase file size for some formats)\n      --max-size <MAX_SIZE>\n          Target maximum file size in bytes or human-readable format (e.g., 100KB, 0.5MB)\n      --width <WIDTH>\n          Output image width in pixels (preserves the aspect ratio if height not set)\n      --height <HEIGHT>\n          Output image height in pixels (preserves the aspect ratio if width not set)\n      --long-edge <LONG_EDGE>\n          Size in pixels for the longest edge of the image\n      --short-edge <SHORT_EDGE>\n          Size in pixels for the shortest edge of the image\n      --no-upscale\n          Prevents upscaling of the image when resizing\n  -o, --output <OUTPUT>\n          Output directory path\n      --same-folder-as-input\n          Use input file's directory as output (WARNING: may overwrite originals)\n      --format <FORMAT>\n          Convert to the selected output format or keep the original [default: original] [possible values: jpeg, png, gif, webp, tiff, original]\n      --png-opt-level <PNG_OPT_LEVEL>\n          PNG optimization level [0-6], higher values provide better compression [default: 3]\n      --jpeg-chroma-subsampling <JPEG_CHROMA_SUBSAMPLING>\n          Chroma subsampling for JPEG files [default: auto] [possible values: 4:4:4, 4:2:2, 4:2:0, 4:1:1, auto]\n      --jpeg-baseline\n          Output baseline JPEG instead of progressive (default)\n      --zopfli\n          Use zopfli for PNG optimization (significantly slower but better compression)\n  -e, --exif\n          Keep EXIF metadata during compression\n      --keep-dates\n          Preserve original file timestamps\n      --strip-icc\n          Strips ICC profile info on JPG files, ignoring the -e flag\n      --suffix <SUFFIX>\n          Add suffix to output filenames\n  -R, --recursive\n          Scan subfolders recursively when input is a directory\n  -S, --keep-structure\n          Preserve directory structure (requires -R/--recursive)\n  -d, --dry-run\n          Simulate compression without writing files\n      --threads <THREADS>\n          Number of parallel jobs (0 = auto-detect, max = available processors) [default: 0]\n  -O, --overwrite <OVERWRITE>\n          Policy for handling existing output files [default: all] [possible values: all, never, bigger]\n      --min-savings <MIN_SAVINGS>\n          Minimum compression savings required to write an output file. Use percentage (e.g., '10%', '1.5%'), absolute size (e.g., '100KB', '1MB'), or plain number as bytes\n  -Q, --quiet\n          Suppress all output\n      --verbose <VERBOSE>\n          Verbosity level: 0 = quiet, 1 = progress only, 2 = errors only, 3 = all [default: 1]\n  -h, --help\n          Print help (see more with '--help')\n  -V, --version\n          Print version\n"

def describe (tag : String) : String :=
  if tag == "--help" then helpLong else if tag == "-h" then helpShort else "caesiumclt 1.3.0\n"

def scaled (num den : Nat) : Nat :=
  let q := num / den
  let twice := (num % den) * 2
  if twice > den || twice == den && q % 2 == 1 then q + 1 else q

def size (n : Nat) : String := Id.run do
  if n < 1024 then return toString n ++ " B"
  let mut d := 1024
  let mut i := 0
  for _ in [:5] do
    if n < d * 1024 then break
    d := d * 1024
    i := i + 1
  let v := scaled (n * 10) d
  let unit := #["KiB","MiB","GiB","TiB","PiB","EiB"][i]?.getD "EiB"
  return toString (v / 10) ++ "." ++ toString (v % 10) ++ " " ++ unit

def pct (n d : Nat) : String :=
  let v := scaled (n * 100) d
  toString (v / 100) ++ "." ++ toString (v / 10 % 10) ++ toString (v % 10) ++ "%"

def insufficient (n m : Nat) (limit : Option Savings) : Option String :=
  let k := n - m
  let failMsg := fun s t => some ("Insufficient savings: " ++ s ++ " < " ++ t ++ ", skipped")
  match limit with
  | some (.bytes x) => if k > x then none else failMsg (size k) (size x)
  | some (.percent num den) =>
    if k * 100 * den > n * num then none else failMsg (pct (k*100) n) (pct num den)
  | none => none

def paint (color : Bool) (tone s : String) : String :=
  if color then "\x1b[" ++ tone ++ "m" ++ s ++ "\x1b[0m" else s

def styleUsage (s : String) : String :=
  let words := (s.splitOn " ").map fun w =>
    if w == "Usage:" then paint true "1m\x1b[4" w
    else if w == "executable" || w.startsWith "--" then paint true "1" w else w
  String.intercalate " " words

def helpLine (s : String) : String :=
  if s.startsWith "Usage:" then styleUsage s
  else if s == "Options:" || s == "Arguments:" then paint true "1m\x1b[4" s
  else if s.startsWith "  -" || s.startsWith "      --" then
    String.intercalate " " ((s.splitOn " ").map fun x =>
      if x.endsWith "," then paint true "1" (x.dropEnd 1).toString ++ ","
      else if x.startsWith "-" then paint true "1" x else x)
  else if s.startsWith "          - " then
    String.intercalate " " ((s.splitOn " ").map fun x =>
      if x.endsWith ":" then paint true "1" (x.dropEnd 1).toString ++ ":" else x)
  else s

def quoted (s first second : String) : String :=
  match s.splitOn "'" with
  | a::b::c::d::rest => a ++ "'" ++ paint true first b ++ "'" ++ c ++ "'" ++ paint true second d ++
      "'" ++ String.intercalate "'" rest
  | [a,b,c] => a ++ "'" ++ paint true first b ++ "'" ++ c
  | _ => s

def errorLine (s : String) : String :=
  if s.startsWith "Usage:" then styleUsage s
  else if s.startsWith "error:" then
    let next := if s.startsWith "error: invalid value" then "1" else "33"
    paint true "1m\x1b[31" "error:" ++ quoted (s.drop 6).toString "33" next
  else if s.startsWith "  <--" then "  " ++ paint true "32" (s.drop 2).toString
  else if s.startsWith "  --" then "  " ++ paint true "33" (s.drop 2).toString
  else if s.startsWith "  tip:" then
    "  " ++ paint true "32" "tip:" ++ quoted (s.drop 6).toString (if s.startsWith "  tip: to" then "33" else "32") "32"
  else if s.startsWith "  [possible values: " then
    "  [possible values: " ++ String.intercalate ", "
        ((((s.drop 20).dropEnd 1).toString.splitOn ", ").map (paint true "32")) ++ "]"
  else if s.startsWith "For more" then quoted s "1" "1"
  else s

def style (color : Bool) (code : UInt32) (s : String) :=
  if color then String.intercalate "\n" ((s.splitOn "\n").map (if code == 0 then helpLine else errorLine))
  else s

def delta (color : Bool) (n m : Nat) : String :=
  let sign := if n < m then "+" else "-"
  let k := (n - m) + (m - n)
  let tint := paint color (if n < m then "31" else "32")
  size n ++ " -> " ++ size m ++ " [" ++ tint (sign ++ size k) ++ " | " ++
    tint (sign ++ pct (k*100) n) ++ "]\n"

structure Stats where
  ok : Nat := 0
  skipped : Nat := 0
  errors : Nat := 0
  before : Nat := 0
  after : Nat := 0
  lines : List String := []
  deriving Inhabited

def Stats.count (s : Stats) := s.ok + s.skipped + s.errors

def Stats.summary (s : Stats) (color : Bool) : String :=
  String.join s.lines.reverse ++
  "Compressed " ++ toString s.count ++ " files (" ++
  paint color "32" (toString s.ok) ++ " success, " ++
  paint color "33" (toString s.skipped) ++ " skipped, " ++
  paint color "31" (toString s.errors) ++ " errors)\n" ++ delta color s.before s.after

inductive Outcome
  | success (len : Nat)
  | skipped (msg : String)
  | error (msg : String)
  deriving Inhabited

def existsMsg := "File already exists, skipped due overwrite policy"

def Stats.record (s : Stats) (verbosity : Nat) (color : Bool)
    (path dest : String) (n : Nat) (result : Outcome) : Stats :=
  let (r, m, tone, title, msg) := match result with
    | .success len => ({s with ok := s.ok + 1}, len, "32", "Success", "")
    | .skipped msg => ({s with skipped := s.skipped + 1}, n, "33", "Skipped", paint color "33" msg ++ "\n")
    | .error msg => ({s with errors := s.errors + 1}, 0, "31", "Error", paint color "31" msg ++ "\n")
  let lines := if verbosity == 3 || (verbosity == 2 && title != "Success") then
    ("[" ++ paint color tone title ++ "] " ++ path ++ " -> " ++ dest ++ "\n" ++
     delta color n m ++ msg ++ "\n") :: s.lines else s.lines
  {r with before := s.before + n, after := s.after + m, lines}

def spinner (color : Bool) (cols : Nat) (ok : Bool) : String :=
  let msg := " Collecting files..." ++ String.ofList (List.replicate (cols-21) ' ') ++ "\r\x1b[2K"
  "⠁" ++ msg ++ (if ok then paint color "36" "⠙" ++ msg else "")

def progress (color : Bool) (cols count : Nat) (dry : Bool) : String :=
  let n := toString count
  let bar := fun k =>
    let m := toString k
    let len := min 1000 cols - 15 - n.length - m.length
    "[00:00:00] [" ++ paint color "36"
      (String.ofList (List.replicate (if k == 0 then 0 else len) '#') ++
       paint color "34" (String.ofList (List.replicate (if k == 0 then len else 0) '-'))) ++ "] " ++ m ++ "/" ++ n
  (if dry then "" else bar 0 ++ "\r\x1b[2K") ++ bar count

end Caesium.Report
