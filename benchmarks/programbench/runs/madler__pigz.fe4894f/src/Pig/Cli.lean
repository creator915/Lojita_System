import Pig.Types
namespace Pig.Cli

open Pig.Types

def helpText : String := String.intercalate "\n"
  [ "Usage: pigz [options] [files ...]",
    "  will compress files in place, adding the suffix '.gz'. If no files are",
    "  specified, stdin will be compressed to stdout. pigz does what gzip does,",
    "  but spreads the work over multiple processors and cores when compressing.",
    "",
    "Options:",
    "  -0 to -9, -11        Compression level (level 11, zopfli, is much slower)",
    "  --fast, --best       Compression levels 1 and 9 respectively",
    "  -A, --alias xxx      Use xxx as the name for any --zip entry from stdin",
    "  -b, --blocksize mmm  Set compression block size to mmmK (default 128K)",
    "  -c, --stdout         Write all processed output to stdout (won't delete)",
    "  -C, --comment ccc    Put comment ccc in the gzip or zip header",
    "  -d, --decompress     Decompress the compressed input",
    "  -f, --force          Force overwrite, compress .gz, links, and to terminal",
    "  -F  --first          Do iterations first, before block split for -11",
    "  -h, --help           Display a help screen and quit",
    "  -H, --huffman        Use only Huffman coding for compression",
    "  -i, --independent    Compress blocks independently for damage recovery",
    "  -I, --iterations n   Number of iterations for -11 optimization",
    "  -J, --maxsplits n    Maximum number of split blocks for -11",
    "  -k, --keep           Do not delete original file after processing",
    "  -K, --zip            Compress to PKWare zip (.zip) single entry format",
    "  -l, --list           List the contents of the compressed input",
    "  -L, --license        Display the pigz license and quit",
    "  -m, --no-time        Do not store or restore mod time",
    "  -M, --time           Store or restore mod time",
    "  -n, --no-name        Do not store or restore file name or mod time",
    "  -N, --name           Store or restore file name and mod time",
    "  -O  --oneblock       Do not split into smaller blocks for -11",
    "  -p, --processes n    Allow up to n compression threads (default is the",
    "                       number of online processors, or 8 if unknown)",
    "  -q, --quiet          Print no messages, even on error",
    "  -r, --recursive      Process the contents of all subdirectories",
    "  -R, --rsyncable      Input-determined block locations for rsync",
    "  -S, --suffix .sss    Use suffix .sss instead of .gz (for compression)",
    "  -t, --test           Test the integrity of the compressed input",
    "  -U, --rle            Use run-length encoding for compression",
    "  -v, --verbose        Provide more verbose output",
    "  -V  --version        Show the version of pigz",
    "  -Y  --synchronous    Force output file write to permanent storage",
    "  -z, --zlib           Compress to zlib (.zz) instead of gzip format",
    "  --                   All arguments after \"--\" are treated as files",
    "" ]

def licenseText : String := "pigz 2.8\nCopyright (C) 2007-2023 Mark Adler\nSubject to the terms of the zlib license.\nNo warranty is provided or implied.\n"

def versionText (verbosity : Nat) : String :=
  if verbosity > 1 then "pigz 2.8\nzlib 1.2.11\n" else "pigz 2.8\n"

-- Either continue parsing or return a complete, channel-specific exit.
private abbrev ParseResult (α : Type) := Except Command α

private def invalid {α : Type} (o : Opts) (message : String) : ParseResult α :=
  .error (.stop 22 "" (if o.verbosity == 0 then "" else "executable: abort: " ++ message ++ "\n"))

private inductive Param where
  | aliasName | blockKiB | comment | iterations | maxSplits | processes | suffix

private def paramOf : Char → Option Param
  | 'A' => some .aliasName
  | 'b' => some .blockKiB
  | 'C' => some .comment
  | 'I' => some .iterations
  | 'J' => some .maxSplits
  | 'p' => some .processes
  | 'S' => some .suffix
  | _ => none

private def paramName : Param → String
  | .aliasName => "-A"
  | .blockKiB => "-b"
  | .comment => "-C"
  | .iterations => "-I"
  | .maxSplits => "-J"
  | .processes => "-p"
  | .suffix => "-S"

private def needsSpace : Param → Bool
  | .comment | .suffix => true
  | _ => false

-- Recognize exactly ASCII decimal, with the reference platform's unsigned
-- 64-bit input bound. This also bounds storage for all intermediate numbers.
private def decimal (cs : List Char) (acc : Nat) : Option Nat :=
  match cs with
  | [] => some acc
  | c :: rest =>
      if !c.isDigit then none
      else
        let n := 10 * acc + (c.toNat - '0'.toNat)
        if n > 18446744073709551615 then none else decimal rest n

private def readNumber (o : Opts) (s : String) : ParseResult Nat :=
  if s.isEmpty then invalid o "internal error: empty parameter"
  else match decimal s.toList 0 with
    | none => invalid o ("invalid numeric parameter: " ++ s)
    | some n => .ok n

private def setParam (o : Opts) (p : Param) (s : String) : ParseResult Opts := do
  match p with
  | .aliasName => return {o with aliasName := s}
  | .comment => return {o with comment := some s}
  | .suffix =>
      if s.isEmpty then invalid o "suffix cannot be empty"
      else return {o with suffix := some s}
  | .blockKiB =>
      let n ← readNumber o s
      if n < 32 then invalid o "block size too small (must be >= 32K)"
      else if n > 524288 then invalid o ("block size too large: " ++ s)
      else return {o with blockKiB := n}
  | .processes =>
      let n ← readNumber o s
      let low := n % 4294967296
      if low == 0 || low >= 2147483648 then invalid o ("invalid number of processes: " ++ s)
      else if n > 1073741823 && n != 2147483647 then invalid o ("too many processes: " ++ s)
      else return {o with processes := n}
  | .iterations =>
      let n ← readNumber o s
      let k := n % 4294967296
      return {o with iterations := if k >= 2147483648 then 0 else k}
  | .maxSplits =>
      let n ← readNumber o s
      return {o with maxSplits := n}

-- Only complete long spellings are options (no prefix or "=value" syntax).
private def longCode : String → Option Char
  | "--fast" => some '1'
  | "--best" => some '9'
  | "--alias" => some 'A'
  | "--ascii" => some 'a'
  | "--blocksize" => some 'b'
  | "--bits" | "--lzw" => some 'Z'
  | "--stdout" | "--to-stdout" => some 'c'
  | "--comment" => some 'C'
  | "--decompress" | "--uncompress" => some 'd'
  | "--force" => some 'f'
  | "--first" => some 'F'
  | "--help" => some 'h'
  | "--huffman" => some 'H'
  | "--independent" => some 'i'
  | "--iterations" => some 'I'
  | "--maxsplits" => some 'J'
  | "--keep" => some 'k'
  | "--zip" => some 'K'
  | "--list" => some 'l'
  | "--license" => some 'L'
  | "--no-time" => some 'm'
  | "--time" => some 'M'
  | "--no-name" => some 'n'
  | "--name" => some 'N'
  | "--oneblock" => some 'O'
  | "--processes" => some 'p'
  | "--quiet" | "--silent" => some 'q'
  | "--recursive" => some 'r'
  | "--rsyncable" => some 'R'
  | "--suffix" => some 'S'
  | "--test" => some 't'
  | "--rle" => some 'U'
  | "--verbose" => some 'v'
  | "--version" => some 'V'
  | "--synchronous" => some 'Y'
  | "--zlib" => some 'z'
  | _ => none

private def flag (o : Opts) : Char → ParseResult Opts
  | 'a' => invalid o "invalid option: no ascii conversion: -a"
  | 'Z' => invalid o "invalid option: LZW output not supported: -Z"
  | 'c' => .ok {o with toStdout := true}
  | 'd' => .ok {o with decompress := true, test := false}
  | 'f' => .ok {o with force := true}
  | 'F' => .ok {o with first := true}
  | 'h' => if o.verbosity == 0 then .ok o else .error (.stop 0 "" helpText)
  | 'H' => .ok {o with strategy := .huffman}
  | 'i' => .ok {o with independent := true}
  | 'k' => .ok {o with keep := true}
  | 'K' => .ok {o with format := .zip, suffix := some ".zip"}
  | 'l' => .ok {o with list := true}
  | 'L' => .error (.stop 0 licenseText "")
  | 'm' | 'T' => .ok {o with storeTime := some false}
  | 'M' => .ok {o with storeTime := some true}
  | 'n' => .ok {o with storeName := some false, storeTime := some false}
  | 'N' => .ok {o with storeName := some true, storeTime := some true}
  | 'O' => .ok {o with oneBlock := true}
  | 'q' => .ok {o with verbosity := 0}
  | 'r' => .ok {o with recursive := true}
  | 'R' => .ok {o with rsyncable := true}
  | 't' => .ok {o with decompress := true, test := true}
  | 'U' => .ok {o with strategy := .rle}
  | 'v' => .ok {o with verbosity := o.verbosity + 1}
  | 'V' => .error (.stop 0 (versionText o.verbosity) "")
  | 'Y' => .ok {o with synchronous := true}
  | 'z' => .ok {o with format := .zlib, suffix := some ".zz"}
  | c => invalid o ("invalid option: -" ++ String.singleton c)

private def cluster (cs : List Char) (o : Opts) (afterDigit : Bool) :
    ParseResult (Opts × Option Param) := do
  match cs with
  | [] => return (o, none)
  | c :: rest =>
      if c.isDigit then
        let level := (if afterDigit then 10 * o.level else 0) + (c.toNat - '0'.toNat)
        if level > 9 && level != 11 then invalid o "only levels 0..9 and 11 are allowed"
        else cluster rest {o with level := level} true
      else match paramOf c with
        | none =>
            let next ← flag o c
            cluster rest next false
        | some p =>
            if rest.isEmpty then return (o, some p)
            else if needsSpace p then invalid o ("invalid usage: " ++ paramName p ++ " must be followed by space")
            else
              let next ← setParam o p (String.ofList rest)
              return (next, none)

private def option (word : String) (o : Opts) : ParseResult (Opts × Option Param) :=
  if word.startsWith "--" then
    match longCode word with
    | some c => cluster [c] o false
    | none => invalid o ("invalid option: " ++ word)
  else cluster (word.toList.drop 1) o false

private def missing {α : Type} (o : Opts) (p : Param) : ParseResult α :=
  invalid o ("missing parameter after " ++ paramName p)

-- Each environment variable is parsed as a separate options-only group.
-- Normal argv interleaves option clusters with operands up to "--".
private def group (envName : Option String) (words : List String) (o : Opts)
    (pending : Option Param) (revFiles : List (Option String)) :
    ParseResult (Opts × List (Option String)) := do
  match words, pending with
  | [], none => return (o, revFiles.reverse)
  | [], some p => missing o p
  | w :: ws, some p =>
      if w.startsWith "-" then missing o p
      else
        let next ← setParam o p w
        group envName ws next none revFiles
  | w :: ws, none =>
      if w == "--" && envName.isNone then return (o, revFiles.reverse ++ ws.map some)
      else if w != "-" && w.startsWith "-" then
        let (next, p) ← option w o
        group envName ws next p revFiles
      else match envName with
        | some name => invalid o ("cannot provide files in " ++ name ++ " environment variable")
        | none => group none ws o none ((if w == "-" then none else some w) :: revFiles)

private def envWords (s : String) : List String :=
  ((s.replace "\t" " ").splitOn " ").filter (fun w => !w.isEmpty)

def parseFrom (initial : Opts) (args : List String) (gzipEnv pigzEnv : String) : Command :=
  let result : ParseResult (Opts × List (Option String)) := do
    let (o, _) ← group (some "GZIP") (envWords gzipEnv) initial none []
    let (o, _) ← group (some "PIGZ") (envWords pigzEnv) o none []
    group none args o none []
  match result with
  | .ok (cfg, files) => .run cfg files
  | .error cmd => cmd

-- For a terminal writer handling Command.stop: a bad short option is
-- diagnosed by its first *byte*. Keep the original character in the pure
-- String diagnostic, and render just its leading byte at this I/O boundary.
def stopStderrBytes (err : String) : List UInt8 :=
  let raw := err.toUTF8.data.toList
  let marker := "executable: abort: invalid option: -"
  if err.startsWith marker then
    match raw.drop marker.length with
    | b :: _ => if b.toNat >= 128 then raw.take (marker.length + 1) ++ [10] else raw
    | [] => raw
  else raw

def parse := parseFrom {}

end Pig.Cli
