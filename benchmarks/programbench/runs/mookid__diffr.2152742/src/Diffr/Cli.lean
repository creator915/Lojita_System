import Diffr.Types
namespace Diffr.Cli

open Diffr.Types

private def version := "diffr 0.1.5"

private def lines (ss : List String) : String :=
  String.intercalate "\n" ss ++ "\n"

private def helpHeader := lines [
    version,
    "Nathan Moreau <nathan.moreau@m4x.org>",
    "",
    "diffr adds word-level diff on top of unified diffs.",
    "word-level diff information is displayed using text attributes.",
    "",
    "USAGE:",
    "    diffr reads from standard input and writes to standard output.",
    "",
    "    Typical usage is for interactive use of diff:",
    "    diff -u <file1> <file2> | diffr",
    "    git show | diffr",
    "",
    "OPTIONS:"]

def shortHelp := helpHeader ++ lines [
    "        --colors <COLOR_SPEC>...    Configure color settings.",
    "        --line-numbers              Display line numbers.",
    "    -h, --help                      Prints help information",
    "    -V, --version                   Prints version information"]

def longHelp := helpHeader ++ lines [
    "        --colors <COLOR_SPEC>...",
    "            Configure color settings for console ouput.",
    "",
    "            There are four faces to customize:",
    "            +----------------+--------------+----------------+",
    "            |  line prefix   |      +       |       -        |",
    "            +----------------+--------------+----------------+",
    "            | common segment |    added     |    removed     |",
    "            | unique segment | refine-added | refine-removed |",
    "            +----------------+--------------+----------------+",
    "",
    "            The customization allows",
    "            - to change the foreground or background color;",
    "            - to set or unset the attributes 'bold', 'intense', 'underline';",
    "            - to clear all attributes.",
    "",
    "            Customization is done passing a color_spec argument.",
    "            This flag may be provided multiple times.",
    "",
    "            The syntax is the following:",
    "",
    "            color_spec = face-name + ':' + attributes",
    "            attributes = attribute",
    "                       | attribute + ':' + attributes",
    "            attribute  = ('foreground' | 'background') + ':' + color",
    "                       | (<empty> | 'no') + font-flag",
    "                       | 'none'",
    "            font-flag  = 'italic'",
    "                       | 'bold'",
    "                       | 'intense'",
    "                       | 'underline'",
    "            color      = 'none'",
    "                       | [0-255]",
    "                       | [0-255] + ',' + [0-255] + ',' + [0-255]",
    "                       | ('black', 'blue', 'green', 'red',",
    "                          'cyan', 'magenta', 'yellow', 'white')",
    "",
    "            For example, the color_spec",
    "",
    "                'refine-added:background:blue:bold'",
    "",
    "            sets the color of unique added segments with",
    "            a blue background, written with a bold font.",
    "",
    "        --line-numbers <compact|aligned>",
    "            Display line numbers. Style is optional.",
    "            When style = 'compact', take as little width as possible.",
    "            When style = 'aligned', align to tab stops (useful if tab is used for indentation). [default: compact]",
    "",
    "    -h, --help",
    "            Prints help information",
    "",
    "    -V, --version",
    "            Prints version information"]

private def invalidDigit := "invalid digit found in string"

private def readDigits : List Char → Nat → Except String Nat
  | [], acc => .ok acc
  | c :: cs, acc =>
    if c < '0' ∨ '9' < c then .error invalidDigit
    else
      let next := acc * 10 + (c.toNat - '0'.toNat)
      if next > 18446744073709551615 then .error "number too large to fit in target type"
      else readDigits cs next

private def readThreshold (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error invalidDigit
  | '+' :: cs => readDigits cs 0
  | cs => readDigits cs 0

private def readStyle : String → Option NumStyle
  | "compact" => some .compact
  | "aligned" => some .aligned
  | "fixed" => some .fixed
  | _ => none

private def missing (opt : String) : CliResult :=
  .exit 2 "" ("option requires an argument: '" ++ opt ++ "'\n")

-- The scan conses validated specs onto colorSpecs; restore argv order once.
private def finish (a : Args) : CliResult :=
  .run { a with colorSpecs := a.colorSpecs.reverse }

private def scan (validate : String → Except String Unit) : List String → Args → CliResult
  | [], a => finish a
  | opt :: rest, a =>
    match opt with
    | "-h" => .exit 0 shortHelp ""
    | "-V" | "--version" => .exit 0 "" (version ++ "\n")
    | "--debug" => scan validate rest { a with debug := true }
    | "--colors" =>
      match rest with
      | [] => missing opt
      | spec :: more =>
        match validate spec with
        | .error msg => .exit 255 "" msg
        | .ok _ => scan validate more { a with colorSpecs := spec :: a.colorSpecs }
    | "--line-numbers" =>
      match rest with
      | [] => finish { a with numbers := some .compact }
      | s :: more =>
        match readStyle s with
        | some style => scan validate more { a with numbers := some style }
        | none => .exit 255 "" ("unexpected line number style: got '" ++ s ++ "', expected aligned|compact|fixed\n")
    | "--large-diff-threshold" =>
      match rest with
      | [] => missing opt
      | s :: more =>
        match readThreshold s with
        | .ok n => scan validate more { a with threshold := some n }
        | .error why => .exit 255 "" ("invalid threshold value: " ++ why ++ "\n")
    | _ => .exit 2 "" ("bad argument: '" ++ opt ++ "'\n" ++ shortHelp)

def parse (validate : String → Except String Unit) (args : List String) : CliResult :=
  -- Long help wins even when its token would otherwise be an option's value.
  if args.contains "--help" then .exit 0 longHelp "" else scan validate args {}

end Diffr.Cli
