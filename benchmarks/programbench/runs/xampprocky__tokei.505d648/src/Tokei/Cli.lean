import Tokei.Types
import Tokei.Catalog
namespace Tokei.Cli
open Tokei.Types

private def info (s : String) : Reply := { out := s }

private def help : String := String.intercalate "\n" [
  "Count your code, quickly.",
  "Support this project on GitHub Sponsors: https://github.com/sponsors/XAMPPRocky",
  "",
  "Usage: executable [OPTIONS] [input]...",
  "",
  "Arguments:",
  "  [input]...  The path(s) to the file or directory to be counted. (default current directory)",
  "",
  "Options:",
  "  -c, --columns <columns>              Sets a strict column width of the output, only available for",
  "                                       terminal output.",
  "  -e, --exclude <exclude>              Ignore all files & directories matching the pattern.",
  "  -f, --files                          Will print out statistics on individual files.",
  "  -i, --input <file_input>             Gives statistics from a previous tokei run. Can be given a",
  "                                       file path, or \"stdin\" to read from stdin.",
  "      --hidden                         Count hidden files.",
  "  -l, --languages                      Prints out supported languages and their extensions.",
  "      --no-ignore                      Don't respect ignore files (.gitignore, .ignore, etc.). This",
  "                                       implies --no-ignore-parent, --no-ignore-dot, and",
  "                                       --no-ignore-vcs.",
  "      --no-ignore-parent               Don't respect ignore files (.gitignore, .ignore, etc.) in",
  "                                       parent directories.",
  "      --no-ignore-dot                  Don't respect .ignore and .tokeignore files, including those",
  "                                       in parent directories.",
  "      --no-ignore-vcs                  Don't respect VCS ignore files (.gitignore, .hgignore, etc.)",
  "                                       including those in parent directories.",
  "  -o, --output <output>                Outputs Tokei in a specific format. Compile with additional",
  "                                       features for more format support.",
  "      --streaming <streaming>          prints the (language, path, lines, blanks, code, comments)",
  "                                       records as simple lines or as Json for batch processing",
  "                                       [possible values: simple, json]",
  "  -s, --sort <sort>                    Sort languages based on column [possible values: files,",
  "                                       lines, blanks, code, comments]",
  "  -r, --rsort <rsort>                  Reverse sort languages based on column [possible values:",
  "                                       files, lines, blanks, code, comments]",
  "  -t, --types <types>                  Filters output by language type, separated by a comma. i.e.",
  "                                       -t=Rust,Markdown",
  "  -C, --compact                        Do not print statistics about embedded languages.",
  "  -n, --num-format <num_format_style>  Format of printed numbers, i.e., plain (1234, default),",
  "                                       commas (1,234), dots (1.234), or underscores (1_234). Cannot",
  "                                       be used with --output. [possible values: commas, dots, plain,",
  "                                       underscores]",
  "  -v, --verbose...                     Set log output level:",
  "                                                               1: to show unknown file extensions,",
  "                                                               2: reserved for future debugging,",
  "                                                               3: enable file level trace. Not",
  "                                                               recommended on multiple files",
  "  -h, --help                           Print help",
  "  -V, --version                        Print version",
  ""]

private def version := "tokei 14.0.0 compiled with serialization support: json\n"

-- The positional argument has an id of its own; --input is a single-valued
-- option and is independent of the list of directories and source files.
private inductive Key where
  | columns | exclude | files | input | hidden | languages | noIgnore
  | noIgnoreParent | noIgnoreDot | noIgnoreVcs | output | streaming | sort
  | rsort | types | compact | numFormat | verbose | helpFlag | versionFlag | paths
  deriving BEq, Inhabited

private def switches : List Key :=
  [.columns, .exclude, .files, .input, .hidden, .languages, .noIgnore,
   .noIgnoreParent, .noIgnoreDot, .noIgnoreVcs, .output, .streaming, .sort,
   .rsort, .types, .compact, .numFormat, .verbose, .helpFlag, .versionFlag]

private structure Spelling where
  long : String
  short : Option Char := none
  metavar : String := ""

private def spelling : Key → Spelling
  | .columns       => ⟨"columns", some 'c', "columns"⟩
  | .exclude       => ⟨"exclude", some 'e', "exclude"⟩
  | .files         => { long := "files", short := some 'f' }
  | .input         => ⟨"input", some 'i', "file_input"⟩
  | .hidden        => { long := "hidden" }
  | .languages     => { long := "languages", short := some 'l' }
  | .noIgnore      => { long := "no-ignore" }
  | .noIgnoreParent => { long := "no-ignore-parent" }
  | .noIgnoreDot   => { long := "no-ignore-dot" }
  | .noIgnoreVcs   => { long := "no-ignore-vcs" }
  | .output        => ⟨"output", some 'o', "output"⟩
  | .streaming     => ⟨"streaming", none, "streaming"⟩
  | .sort          => ⟨"sort", some 's', "sort"⟩
  | .rsort         => ⟨"rsort", some 'r', "rsort"⟩
  | .types         => ⟨"types", some 't', "types"⟩
  | .compact       => { long := "compact", short := some 'C' }
  | .numFormat     => ⟨"num-format", some 'n', "num_format_style"⟩
  | .verbose       => { long := "verbose", short := some 'v' }
  | .helpFlag      => { long := "help", short := some 'h' }
  | .versionFlag   => { long := "version", short := some 'V' }
  | .paths         => { long := "" }

private def label (k : Key) : String :=
  if k == .paths then "[input]..."
  else if k == .verbose then "--verbose..."
  else
    let sp := spelling k
    "--" ++ sp.long ++ (if sp.metavar.isEmpty then "" else " <" ++ sp.metavar ++ ">")

private def choices : Key → List String
  | .sort | .rsort => ["files", "lines", "blanks", "code", "comments"]
  | .streaming => ["simple", "json"]
  | .numFormat => ["commas", "dots", "plain", "underscores"]
  | _ => []

private def usage (ks : List Key) : String :=
  if ks.isEmpty then "Usage: executable [OPTIONS] [input]..."
  else
    let flags := (ks.filter (· != .paths)).map label
    let arg := if ks.contains .paths then "<input>..." else "[input]..."
    String.intercalate " " ("Usage: executable" :: flags ++ [arg])

private def includeKey (ks : List Key) (k : Key) : List Key :=
  if ks.contains k then ks else ks ++ [k]

private def err (msg : String) : Reply :=
  { err := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n", status := 2 }

private def withChoices (msg : String) (k : Key) : String :=
  match choices k with
  | [] => msg
  | vs => msg ++ "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def missing (k : Key) : Reply :=
  err (withChoices ("a value is required for '" ++ label k ++ "' but none was supplied") k)

private def duplicate (k : Key) : Reply :=
  err ("the argument '" ++ label k ++ "' cannot be used multiple times\n\n" ++ usage [])

-- Clap suggests the best spelling whose Jaro similarity exceeds 0.7.
-- Mark matching characters within the bounded displacement window, then
-- count transpositions in the two ordered subsequences of matched characters.
private def markMatch (a : Char) (lo hi : Nat) (j : Nat) :
    List (Char × Bool) → Option (List (Char × Bool))
  | [] => none
  | (b, used) :: bs =>
    if j >= hi then none
    else if j >= lo && !used && a == b then some ((b, true) :: bs)
    else ((b, used) :: ·) <$> markMatch a lo hi (j+1) bs

private def findMatches (r i : Nat) (bs : List (Char × Bool)) (acc : List Char) :
    List Char → List Char × List (Char × Bool)
  | [] => (acc.reverse, bs)
  | a :: as =>
    match markMatch a (i-r) (i+r+1) 0 bs with
    | some bs' => findMatches r (i+1) bs' (a :: acc) as
    | none => findMatches r (i+1) bs acc as

private def asFloat (n : Nat) : Float := n.toFloat

private def jaro (a b : String) : Float :=
  let as := a.toList
  let bs := b.toList
  let na := as.length
  let nb := bs.length
  let (left, marked) := findMatches ((max na nb)/2-1) 0 (bs.map (·, false)) [] as
  let m := left.length
  if m == 0 then 0
  else
    let right := (marked.filter Prod.snd).map Prod.fst
    let t := ((left.zip right).filter (fun p => p.1 != p.2)).length / 2
    (asFloat m / asFloat na + asFloat m / asFloat nb + asFloat (m-t) / asFloat m) / 3

private def suggest {α : Type} (spell : α → String) (s : String) (xs : List α) : Option α :=
  let best := xs.foldl (init := ((0.7 : Float), (none : Option α))) fun (prior, old) x =>
    let score := jaro s (spell x)
    if score > 0.7 && score >= prior then (score, some x) else (prior, old)
  best.2

-- Plain diagnostics preserve printable argument text, not terminal styling.
private inductive StripMode where
  | text | escape | csi | osc | controlString

private def stripControls (mode : StripMode) (acc : List Char) : List Char → String
  | [] => String.ofList acc.reverse
  | c :: cs =>
    let n := c.toNat
    if n == 27 then stripControls .escape acc cs
    else
      match mode with
      | .text =>
        if n >= 32 && n != 127 || n == 9 || n == 10 || n == 12 || n == 13 then
          stripControls .text (c :: acc) cs
        else stripControls .text acc cs
      | .escape =>
        let next : StripMode :=
          if c == '[' then .csi else if c == ']' then .osc
          else if c == 'P' || c == '^' || c == '_' || c == 'X' then .controlString
          else if n >= 32 && n < 48 then .escape else .text
        stripControls next acc cs
      | .csi => stripControls (if n >= 64 && n <= 126 then .text else .csi) acc cs
      | .osc => stripControls (if n == 7 then .text else .osc) acc cs
      | .controlString => stripControls .controlString acc cs

private def plainArg (s : String) : String := stripControls .text [] s.toList

private def unexpected (ks : List Key) (name : String) (isLong : Bool) : Reply :=
  let arg := (if isLong then "--" else "-") ++ plainArg name
  let candidate := if isLong then suggest (fun k => (spelling k).long) name switches else none
  let (tip, us) := match candidate with
    | none => ("to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'", ks)
    | some k => ("a similar argument exists: '--" ++ (spelling k).long ++ "'", includeKey ks k)
  err ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ usage us)

private def unexpectedValue (ks : List Key) (k : Key) (value : String) : Reply :=
  err ("unexpected value '" ++ plainArg value ++ "' for '" ++ label k ++ "' found; no more were expected\n\n" ++
       usage (includeKey ks k))

private def invalidPrefix (k : Key) (v : String) : String :=
  "invalid value '" ++ plainArg v ++ "' for '" ++ label k ++ "'"

private def invalidChoice (k : Key) (v : String) : Reply :=
  if v.isEmpty then missing k
  else
    let tip := match suggest id v (choices k) with
      | some near => "\n\n  tip: a similar value exists: '" ++ near ++ "'"
      | none => ""
    err (withChoices (invalidPrefix k v) k ++ tip)

private def digits (n : Nat) : List Char → Except String Nat
  | [] => .ok n
  | c :: cs =>
    if c < '0' || c > '9' then .error "invalid digit found in string"
    else
      let r := 10*n + (c.toNat - '0'.toNat)
      if r > 18446744073709551615 then .error "number too large to fit in target type"
      else digits r cs

private def columnsValue (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => digits 0 cs
  | cs => digits 0 cs

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then '0'.toNat+n else 'a'.toNat+n-10)

private def hexAux : Nat → Nat → List Char → String
  | 0, _, cs => String.ofList cs
  | fuel+1, n, cs =>
    let cs' := hexChar (n%16) :: cs
    if n < 16 then String.ofList cs' else hexAux fuel (n/16) cs'

-- Rust debug-quoted strings escape nonprintable scalars and grapheme
-- extenders. Non-ASCII runs are the union of Unicode C, Z and
-- Grapheme_Extend. These are first differences between successive
-- endpoints of half-open escape ranges, starting at DEL (U+007F).
private def escapeDeltas := String.intercalate " " [
  "127 34 12 1 594 112 8 2 6 4 7 1 1 1 20 1 224 7 166 1 38 2 50 2 3 46 1 1 1 2 1 2 1 9 27 4 6 17 10 11 1 1 46",
  "21 16 1 101 8 1 6 2 2 1 4 32 2 1 1 30 29 89 11 1 14 43 9 7 3 24 4 1 9 1 3 1 7 15 1 25 5 1 1 11 5 32 16 42 57",
  "55 1 1 1 4 8 4 1 3 7 10 2 29 1 2 1 8 2 2 2 22 1 7 1 1 3 4 3 1 1 2 6 2 2 2 1 1 13 2 1 3 4 24 5 1 1 6 4 2 2 22",
  "1 7 1 2 1 2 1 2 4 3 24 4 1 1 7 10 2 3 1 1 12 1 1 9 1 3 1 22 1 7 1 2 1 5 3 4 8 1 1 2 3 1 15 2 4 12 7 1 8 2 1",
  "8 2 2 2 22 1 7 1 2 1 5 3 1 2 1 6 2 2 2 15 2 1 3 4 18 11 1 1 6 3 3 1 4 3 2 1 1 1 2 3 2 3 3 3 12 5 1 1 2 3 3 1",
  "3 3 1 21 21 6 3 1 8 1 3 1 23 1 16 3 1 3 4 19 3 1 2 2 2 4 10 7 10 1 11 1 3 1 23 1 10 1 5 3 2 2 1 1 2 23 3 1 2",
  "4 10 1 3 14 11 1 3 1 41 2 1 1 2 5 3 1 3 1 2 4 3 1 10 4 26 2 2 1 18 3 24 1 9 1 1 2 7 9 2 6 7 7 10 2 3 12 48 1",
  "2 11 8 8 13 37 2 1 1 1 5 1 24 1 1 1 10 1 2 9 1 2 5 1 1 9 10 2 4 32 24 2 27 1 1 1 1 1 14 1 36 18 1 5 1 2 5 49",
  "8 1 6 1 13 37 45 4 1 6 1 2 2 2 25 2 4 3 16 4 13 1 2 2 6 1 15 1 40 1 1 5 1 2 377 1 4 2 7 1 1 1 4 2 41 1 4 2",
  "33 1 4 2 7 1 1 1 4 2 15 1 57 1 4 2 67 5 29 3 26 6 86 2 6 2 640 1 28 3 89 7 18 13 19 3 2 9 18 14 13 1 3 15 52",
  "2 1 7 8 1 2 11 9 3 10 6 10 6 11 5 10 6 89 7 5 2 34 1 1 5 70 10 31 4 4 2 3 4 2 1 6 7 1 3 42 2 5 11 44 4 26 6",
  "11 3 57 2 2 3 56 1 1 9 1 1 2 8 6 13 10 6 10 6 14 86 48 10 4 3 8 1 29 9 12 2 32 4 2 6 56 1 1 2 3 1 1 13 48 8",
  "2 5 15 3 62 5 43 2 11 11 1 13 1 7 4 1 6 1 3 2 1 5 192 64 278 2 6 2 38 2 6 2 8 1 1 1 1 1 1 1 31 2 53 1 15 1",
  "14 2 6 1 19 2 3 1 9 17 24 8 47 17 2 2 27 1 13 3 34 62 140 4 666 22 11 21 1812 2 377 3 2 5 45 1 1 5 1 2 56 7",
  "2 15 23 9 7 1 7 1 7 1 7 1 7 1 7 1 7 1 7 33 94 34 26 1 89 12 214 26 16 1 41 6 16 1 86 4 101 5 43 1 94 1 86 9",
  "48 1 29293 3 55 9 348 20 47 4 1 10 32 2 80 2 6 8 221 20 17 1 3 1 4 1 25 2 5 4 10 6 56 8 68 10 12 24 13 1 38",
  "8 25 11 1 12 30 6 48 1 2 4 2 2 2 1 13 1 11 4 7 1 25 1 41 6 2 2 2 11 3 1 8 1 1 2 10 2 32 1 51 1 1 3 2 2 5 2 1",
  "1 1 24 17 2 8 11 6 2 6 2 6 9 7 1 7 1 60 4 117 1 2 1 4 3 10 6 11172 12 23 4 49 8452 366 2 106 38 7 12 5 5 1 1",
  "24 1 5 1 1 1 2 1 2 1 650 32 16 16 10 22 35 1 19 1 4 4 5 1 135 4 157 2 31 3 6 2 6 2 6 2 3 3 7 1 7 13 2 2 12 1",
  "26 1 19 1 2 1 15 2 14 34 123 5 3 4 45 3 88 1 13 3 1 47 45 131 29 3 49 16 27 4 36 9 30 5 38 10 30 1 37 4 14",
  "42 158 2 10 6 36 4 36 4 40 8 52 11 12 1 15 1 7 1 2 1 11 1 15 1 7 1 2 3 52 12 311 9 22 10 8 24 6 1 42 1 9 69",
  "6 2 1 1 44 1 2 3 1 2 23 1 72 8 9 48 19 1 2 5 33 3 27 5 27 38 56 4 20 2 47 15 4 1 3 1 29 10 9 7 9 7 64 32 37",
  "6 12 9 54 3 29 2 27 5 26 7 4 12 7 80 73 55 51 13 51 7 42 12 10 6 38 8 24 8 2 208 31 1 42 3 1 2 2 16 6 8 9 39",
  "40 8 22 11 9 22 18 4 4 38 28 20 23 9 1 1 54 15 7 4 30 1 2 2 1 12 49 4 2 2 2 1 4 14 25 7 10 9 36 5 1 9 18 8",
  "35 1 3 11 52 9 1 1 8 4 2 1 16 1 20 11 18 1 28 3 2 4 6 1 2 63 7 1 1 1 4 1 15 1 11 6 47 1 3 13 10 8 2 1 8 2 2",
  "2 22 1 7 1 2 1 5 3 1 1 1 1 4 2 2 2 2 3 1 12 7 28 10 1 1 2 1 1 38 1 1 1 2 15 1 1 2 3 1 1 3 1 2 39 56 8 2 3 1",
  "1 21 1 1 1 3 30 48 1 2 6 1 1 2 1 1 2 1 2 4 8 10 166 47 1 2 6 4 2 1 2 27 36 51 8 2 1 1 2 4 11 10 6 13 19 43 1",
  "1 1 2 8 2 6 10 6 20 28 27 3 1 1 2 4 1 9 23 185 47 9 1 2 1 100 83 12 8 2 1 2 8 1 2 1 24 1 5 1 2 6 4 1 3 9 10",
  "70 8 2 42 8 4 1 4 27 1 10 40 6 2 4 8 9 1 6 2 3 46 13 1 2 9 13 73 7 10 87 1 3 1 1 1 88 34 14 10 6 9 1 38 14 1",
  "1 6 10 29 3 32 25 1 7 1 2 1 75 7 1 2 1 38 21 1 9 10 6 6 1 2 1 37 4 2 1 1 1 1 7 10 6 44 4 10 246 19 2 4 9 15",
  "1 36 8 2 3 23 86 1 15 50 13 923 102 111 1 5 11 196 2636 99 13 1072 17 6 25 3995 5 583 6841 30 12 3 3 10 1734",
  "569 7 31 1 10 4 81 1 10 6 30 7 1 10 48 7 15 10 10 1 7 1 21 5 19 432 58 198 91 5 25 2 25 44 75 5 56 11 13 64",
  "4 14 5 9 7382 41 32 97 115 8701 4 1 7 1 2 1 291 15 1 29 3 2 1 14 4 8 396 2308 107 5 13 3 9 7 10 2 1 2 1 3936",
  "253 3 436 6 23 15 17 95 116 60 246 10 39 2 60 5 3 22 2 7 30 4 61 21 66 3 1 122 20 12 20 12 87 9 25 135 85 1",
  "71 1 2 2 1 2 2 2 4 1 12 1 1 1 7 1 65 1 4 2 8 1 7 1 28 1 4 1 5 1 1 3 7 1 340 2 292 2 562 55 4 50 8 1 14 1 7",
  "1140 31 6 6 261 62 146 45 10 7 2 10 4 2 320 30 18 44 4 10 5 1 464 28 4 10 214 30 2 11 4 1 192 31 1 3 1 2 1 7",
  "2 5 9 2 224 7 1 4 1 2 1 15 1 197 2 9 48 68 7 1 4 10 4 2 785 68 76 61 194 4 1 27 1 2 1 1 2 1 1 10 1 4 1 1 1 1",
  "6 1 4 1 1 1 1 1 1 3 1 2 1 1 2 1 1 1 1 1 1 1 1 1 1 2 1 1 2 4 1 7 1 4 1 4 1 1 1 10 1 17 5 3 1 5 1 17 52 2 270",
  "44 4 100 12 15 2 15 1 15 1 37 10 174 56 29 13 44 4 9 7 2 14 6 154 985 3 17 3 13 3 218 6 12 4 1 15 12 4 56 8",
  "10 6 40 8 30 2 12 4 2 14 9 39 344 8 14 2 13 3 11 3 57 1 1 4 16 2 12 4 10 7 147 1 103 1029 42720 32 4382 2",
  "5774 2 7473 15 622 2466 542 1506 4939 5 8490 904070"]

private def escapeBounds : Array Nat :=
  let (_, a) := (escapeDeltas.splitOn " ").foldl (init := (0, (#[] : Array Nat))) fun (n, a) d =>
    let next := n + d.toNat?.getD 0
    (next, a.push next)
  a

private def escapedAt (u lo hi : Nat) : Nat → Bool
  | 0 => lo%2 == 1
  | fuel+1 =>
    if lo >= hi then lo%2 == 1
    else
      let m := (lo+hi)/2
      if escapeBounds[m]?.getD 0 <= u then escapedAt u (m+1) hi fuel
      else escapedAt u lo m fuel

private def quoteChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\t' => "\\t"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | _ =>
    let n := c.toNat
    if n == 0 then "\\0"
    else if n < 32 || (n >= 127 && escapedAt n 0 escapeBounds.size (escapeBounds.size+1)) then "\\u{" ++ hexAux 6 n [] ++ "}"
    else String.singleton c

private def badFormat (v : String) : Reply :=
  let reason :=
    if v == "cbor" || v == "yaml" then
      "This version of tokei was compiled without any '" ++ v ++ "' serialization support, " ++
      "to enable serialization, reinstall tokei with the features flag.\n\n    cargo install tokei --features " ++ v ++
      "\n\nIf you want to enable all supported serialization formats, you can use the 'all' feature." ++
      "\n\n    cargo install tokei --features all\n"
    else "\"" ++ String.join (v.toList.map quoteChar) ++ "\" is not a supported serialization format"
  err (invalidPrefix .output v ++ ": " ++ reason)

private def langName (v : String) : Option String := do
  let n ← Tokei.Catalog.byName v
  if n.toLower == v.toLower then return n else none

-- Lists accumulate in reverse so that parsing many paths or -e/-t flags
-- remains linear; they are put back in argument order in finish.
private def applyKey (o : Options) (k : Key) (v : String) : Except Reply Options :=
  match k with
  | .columns =>
    match columnsValue v with
    | .ok n => .ok { o with columns := n }
    | .error why => .error (err (invalidPrefix k v ++ ": " ++ why))
  | .exclude => .ok { o with excludes := v :: o.excludes }
  | .files => .ok { o with files := true }
  | .input => .ok { o with input := v }
  | .hidden => .ok { o with hidden := true }
  | .noIgnore => .ok { o with noIgnore := true, noIgnoreParent := true, noIgnoreDot := true, noIgnoreVcs := true }
  | .noIgnoreParent => .ok { o with noIgnoreParent := true }
  | .noIgnoreDot => .ok { o with noIgnoreDot := true }
  | .noIgnoreVcs => .ok { o with noIgnoreVcs := true }
  | .output => if v == "json" then .ok { o with output := v } else .error (badFormat v)
  | .streaming =>
    if (choices k).contains v.toLower then .ok { o with streaming := v.toLower } else .error (invalidChoice k v)
  | .sort | .rsort =>
    if (choices k).contains v.toLower then .ok { o with sort := v.toLower, reverseSort := k == .rsort }
    else .error (invalidChoice k v)
  | .types =>
    let ns := (v.splitOn ",").filterMap langName
    .ok { o with types := ns.reverse ++ o.types, typeFilter := true }
  | .compact => .ok { o with compact := true }
  | .numFormat =>
    if (choices k).contains v then .ok { o with numFormat := v } else .error (invalidChoice k v)
  | .verbose => .ok { o with verbose := min (o.verbose+1) 255 }
  | .helpFlag => .error (info help)
  | .versionFlag => .error (info version)
  | .languages | .paths => .ok o

private def conflicts : Key → Key → Bool
  | .output, .numFormat | .numFormat, .output
  | .output, .columns | .columns, .output
  | .sort, .rsort | .rsort, .sort
  | .languages, .paths | .paths, .languages => true
  | _, _ => false

private def conflictError (seen : List Key) (k : Key) (others : List Key) : Reply :=
  let desc := match others with
    | [x] => " '" ++ label x ++ "'"
    | xs => ":\n" ++ String.intercalate "\n" (xs.map (fun x => "  " ++ label x))
  err ("the argument '" ++ label k ++ "' cannot be used with" ++ desc ++ "\n\n" ++
       usage (seen.filter (fun x => !others.contains x)))

private inductive Pending where
  | idle | paths | option (k : Key) (value : Option String)

private structure Scan where
  opts : Options := {
    paths := [], excludes := [], types := [], typeFilter := false,
    files := false, compact := false, hidden := false,
    noIgnore := false, noIgnoreParent := false, noIgnoreDot := false, noIgnoreVcs := false,
    docStrings := false, columns := 0, numFormat := "plain", sort := "", reverseSort := false,
    output := "", streaming := "", input := "", verbose := 0, color := false
  }
  seen : List Key := []
  pending : Pending := .idle

private def commit (s : Scan) (k : Key) (v : String) : Except Reply Scan := do
  if k != .verbose && k != .types && k != .exclude && s.seen.contains k then
    throw (duplicate k)
  let o ← applyKey s.opts k v
  let ks := if k == .verbose then s.seen.erase k ++ [k] else includeKey s.seen k
  return { opts := o, seen := ks }

-- An attached value commits immediately. A separate one is held until
-- another argument starts or argv ends. This also determines which error is
-- reported if a malformed switch follows an unfinished argument.
private def flush (s : Scan) : Except Reply Scan :=
  match s.pending with
  | .idle => .ok s
  | .paths => .ok { s with pending := .idle, seen := includeKey s.seen .paths }
  | .option k none => .error (missing k)
  | .option k (some v) => commit s k v

private def diagKeys (s : Scan) : List Key :=
  match s.pending with
  | .option k (some _) =>
    if s.seen.contains k && k != .exclude && k != .types then s.seen.erase k
    else includeKey s.seen k
  | .paths => includeKey s.seen .paths
  | _ => s.seen

private def consumeKey (s : Scan) (k : Key) (value : Option String) : Except Reply Scan := do
  let flag := (spelling k).metavar.isEmpty
  if flag then
    if let some v := value then throw (unexpectedValue s.seen k v)
  let st ← flush s
  if flag then commit st k ""
  else match value with
    | none => return { st with pending := .option k none }
    | some v => commit st k v

private def scanLong (s : Scan) (cs : List Char) : Except Reply Scan :=
  -- Split only the *first* '='; subsequent ones belong to the value.
  let parts := (String.ofList cs).splitOn "="
  let n := parts.headD ""
  let value := if parts.tail.isEmpty then none else some (String.intercalate "=" parts.tail)
  match switches.find? (fun k => (spelling k).long == n) with
  | none => .error (unexpected (diagKeys s) n true)
  | some k => consumeKey s k value

private def shortValue : List Char → Option String
  | [] => none
  | '=' :: rest => some (String.ofList rest)
  | cs => some (String.ofList cs)

private def scanShort (s : Scan) : List Char → Except Reply Scan
  | [] => .ok s
  | c :: cs =>
    match switches.find? (fun k => (spelling k).short == some c) with
    | none => .error (unexpected [] (String.singleton c) false)
    | some k =>
      if (spelling k).metavar.isEmpty then do
        let st ← consumeKey s k none
        scanShort st cs
      else consumeKey s k (shortValue cs)

private def word (s : Scan) (arg : String) : Except Reply Scan := do
  match s.pending with
  | .option k none => return { s with pending := .option k (some arg) }
  | .paths => return { s with opts := { s.opts with paths := arg :: s.opts.paths } }
  | _ =>
    let st ← flush s
    return { st with opts := { st.opts with paths := arg :: st.opts.paths }, pending := .paths }

private def finish (s : Scan) : Except Reply Options := do
  let st ← flush s
  if let some k := st.seen.find? (fun k => st.seen.any (conflicts k)) then
    throw (conflictError st.seen k (st.seen.filter (conflicts k)))
  if st.seen.contains .languages then throw (info Tokei.Catalog.listing)
  let o := st.opts
  return { o with paths := if o.paths.isEmpty then ["."] else o.paths.reverse,
                  excludes := o.excludes.reverse, types := o.types.reverse }

private def scan (s : Scan) : List String → Except Reply Options
  | [] => finish s
  | arg :: rest => do
    match arg.toList with
    | ['-', '-'] =>
      let st ← flush s
      let o := st.opts
      finish { st with opts := { o with paths := rest.reverse ++ o.paths },
                       pending := if rest.isEmpty then .idle else .paths }
    | '-' :: '-' :: cs => scan (← scanLong s cs) rest
    | '-' :: c :: cs => scan (← scanShort s (c :: cs)) rest
    | _ => scan (← word s arg) rest

/-- Parse arguments after argv[0]. Information requests and diagnostics
    return a complete reply; successful options need no filesystem I/O. -/
def parse (args : List String) : Except Reply Options := scan {} args

end Tokei.Cli
