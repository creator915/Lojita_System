import Grex.Types
namespace Grex.Cli

open Grex.Types

private def versionText : String := "grex 1.4.6\n"

private def usage : String := "Usage: grex [OPTIONS] {INPUT...|--file <FILE>}"

private def helpHeader : String :=
  versionText ++ String.intercalate "\n" [
    "© 2019-today Peter M. Stahl <pemistahl@gmail.com>",
    "Licensed under the Apache License, Version 2.0",
    "Downloadable from https://crates.io/crates/grex",
    "Source code at https://github.com/pemistahl/grex",
    "",
    "grex generates regular expressions from user-provided test cases.",
    "",
    usage,
    "",
    ""]

private def shortHelp : String :=
  helpHeader ++ String.intercalate "\n" [
    "Input:",
    "  [INPUT]...         One or more test cases separated by blank space",
    "  -f, --file <FILE>  Reads test cases on separate lines from a file",
    "",
    "Digit Options:",
    "  -d, --digits      Converts any Unicode decimal digit to \\d",
    "  -D, --non-digits  Converts any character which is not a Unicode decimal digit to \\D",
    "",
    "Whitespace Options:",
    "  -s, --spaces      Converts any Unicode whitespace character to \\s",
    "  -S, --non-spaces  Converts any character which is not a Unicode whitespace character to \\S",
    "",
    "Word Options:",
    "  -w, --words      Converts any Unicode word character to \\w",
    "  -W, --non-words  Converts any character which is not a Unicode word character to \\W",
    "",
    "Escaping Options:",
    "  -e, --escape           Replaces all non-ASCII characters with unicode escape sequences",
    "      --with-surrogates  Converts astral code points to surrogate pairs if --escape is set",
    "",
    "Repetition Options:",
    "  -r, --repetitions                    Detects repeated non-overlapping substrings and converts them",
    "                                       to {min,max} quantifier notation",
    "      --min-repetitions <QUANTITY>     Specifies the minimum quantity of substring repetitions to be",
    "                                       converted if --repetitions is set [default: 1]",
    "      --min-substring-length <LENGTH>  Specifies the minimum length a repeated substring must have",
    "                                       in order to be converted if --repetitions is set [default: 1]",
    "",
    "Anchor Options:",
    "      --no-start-anchor  Removes the caret anchor `^` from the resulting regular expression",
    "      --no-end-anchor    Removes the dollar sign anchor `$` from the resulting regular expression",
    "      --no-anchors       Removes the caret and dollar sign anchors from the resulting regular",
    "                         expression",
    "",
    "Display Options:",
    "  -x, --verbose   Produces a nicer-looking regular expression in verbose mode",
    "  -c, --colorize  Provides syntax highlighting for the resulting regular expression",
    "",
    "Miscellaneous Options:",
    "  -i, --ignore-case     Performs case-insensitive matching, letters match both upper and lower case",
    "  -g, --capture-groups  Replaces non-capturing groups with capturing ones",
    "  -h, --help            Prints help information",
    "  -v, --version         Prints version information",
    ""]

private def longHelp : String :=
  helpHeader ++ String.intercalate "\n" [
    "Input:",
    "  [INPUT]...",
    "          One or more test cases separated by blank space",
    "          ",
    "          Use a hyphen `-` to read test cases from standard input.",
    "          ",
    "          Conflicts with --file.",
    "",
    "  -f, --file <FILE>",
    "          Reads test cases on separate lines from a file.",
    "          ",
    "          Lines may be ended with either a newline `\\n` or a carriage return with a line feed",
    "          `\\r\\n`. The final line ending is optional.",
    "          ",
    "          Use a hyphen `-` to read the filename from standard input.",
    "          ",
    "          Conflicts with INPUT...",
    "",
    "Digit Options:",
    "  -d, --digits",
    "          Converts any Unicode decimal digit to \\d.",
    "          ",
    "          Takes precedence over --words if both are set. Decimal digits are converted to \\d,",
    "          remaining word characters to \\w.",
    "          ",
    "          Takes precedence over --non-spaces if both are set. Decimal digits are converted to \\d,",
    "          remaining non-space characters to \\S.",
    "",
    "  -D, --non-digits",
    "          Converts any character which is not a Unicode decimal digit to \\D.",
    "          ",
    "          Takes precedence over --non-words if both are set. Non-digits which are also non-word",
    "          characters are converted to \\D.",
    "          ",
    "          Takes precedence over --non-spaces if both are set. Non-digits which are also non-space",
    "          characters are converted to \\D.",
    "",
    "Whitespace Options:",
    "  -s, --spaces",
    "          Converts any Unicode whitespace character to \\s.",
    "          ",
    "          Takes precedence over --non-digits if both are set. Whitespace is converted to \\s,",
    "          remaining non-digits to \\D.",
    "          ",
    "          Takes precedence over --non-words if both are set. Whitespace is converted to \\s,",
    "          remaining non-word characters to \\W.",
    "",
    "  -S, --non-spaces",
    "          Converts any character which is not a Unicode whitespace character to \\S",
    "",
    "Word Options:",
    "  -w, --words",
    "          Converts any Unicode word character to \\w.",
    "          ",
    "          Takes precedence over --non-digits if both are set. Word characters are converted to \\w,",
    "          remaining non-digits to \\D.",
    "          ",
    "          Takes precedence over --non-spaces if both are set. Word characters are converted to \\w,",
    "          remaining non-whitespace to \\S.",
    "",
    "  -W, --non-words",
    "          Converts any character which is not a Unicode word character to \\W.",
    "          ",
    "          Takes precedence over --non-spaces if both are set. Non-word characters which are also",
    "          non-whitespace are converted to \\W.",
    "",
    "Escaping Options:",
    "  -e, --escape",
    "          Replaces all non-ASCII characters with unicode escape sequences",
    "",
    "      --with-surrogates",
    "          Converts astral code points to surrogate pairs if --escape is set",
    "",
    "Repetition Options:",
    "  -r, --repetitions",
    "          Detects repeated non-overlapping substrings and converts them to {min,max} quantifier",
    "          notation",
    "",
    "      --min-repetitions <QUANTITY>",
    "          Specifies the minimum quantity of substring repetitions to be converted if --repetitions",
    "          is set",
    "          ",
    "          [default: 1]",
    "",
    "      --min-substring-length <LENGTH>",
    "          Specifies the minimum length a repeated substring must have in order to be converted if",
    "          --repetitions is set",
    "          ",
    "          [default: 1]",
    "",
    "Anchor Options:",
    "      --no-start-anchor",
    "          Removes the caret anchor `^` from the resulting regular expression.",
    "          ",
    "          By default, the caret anchor is added to every generated regular expression which",
    "          guarantees that the expression matches the test cases given as input only at the start of",
    "          a string.",
    "          ",
    "          This flag removes the anchor, thereby allowing to match the test cases also when they do",
    "          not occur at the start of a string.",
    "",
    "      --no-end-anchor",
    "          Removes the dollar sign anchor `$` from the resulting regular expression.",
    "          ",
    "          By default, the dollar sign anchor is added to every generated regular expression which",
    "          guarantees that the expression matches the test cases given as input only at the end of a",
    "          string.",
    "          ",
    "          This flag removes the anchor, thereby allowing to match the test cases also when they do",
    "          not occur at the end of a string.",
    "",
    "      --no-anchors",
    "          Removes the caret and dollar sign anchors from the resulting regular expression.",
    "          ",
    "          By default, anchors are added to every generated regular expression which guarantees that",
    "          the expression exactly matches only the test cases given as input and nothing else.",
    "          ",
    "          This flag removes the anchors, thereby allowing to match the test cases also when they",
    "          occur within a larger string that contains other content as well.",
    "",
    "Display Options:",
    "  -x, --verbose",
    "          Produces a nicer-looking regular expression in verbose mode",
    "",
    "  -c, --colorize",
    "          Provides syntax highlighting for the resulting regular expression",
    "",
    "Miscellaneous Options:",
    "  -i, --ignore-case",
    "          Performs case-insensitive matching, letters match both upper and lower case",
    "",
    "  -g, --capture-groups",
    "          Replaces non-capturing groups with capturing ones",
    "",
    "  -h, --help",
    "          Prints help information",
    "",
    "  -v, --version",
    "          Prints version information",
    ""]

private inductive ValueKey where
  | file | minRepetitions | minSubstringLength

private inductive Action where
  | flag (set : Config → Config)
  | value (key : ValueKey)
  | help | version

private structure Switch where
  name : String
  shortName : Option Char
  action : Action

-- Each short spelling shares its long spelling's identity for duplicate detection.
private def switches : List Switch := [
  ⟨"--file", some 'f', .value .file⟩,
  ⟨"--digits", some 'd', .flag (fun c => {c with digits := true})⟩,
  ⟨"--non-digits", some 'D', .flag (fun c => {c with nonDigits := true})⟩,
  ⟨"--spaces", some 's', .flag (fun c => {c with spaces := true})⟩,
  ⟨"--non-spaces", some 'S', .flag (fun c => {c with nonSpaces := true})⟩,
  ⟨"--words", some 'w', .flag (fun c => {c with words := true})⟩,
  ⟨"--non-words", some 'W', .flag (fun c => {c with nonWords := true})⟩,
  ⟨"--escape", some 'e', .flag (fun c => {c with escape := true})⟩,
  ⟨"--with-surrogates", none, .flag (fun c => {c with surrogates := true})⟩,
  ⟨"--repetitions", some 'r', .flag (fun c => {c with repetitions := true})⟩,
  ⟨"--min-repetitions", none, .value .minRepetitions⟩,
  ⟨"--min-substring-length", none, .value .minSubstringLength⟩,
  ⟨"--no-start-anchor", none, .flag (fun c => {c with startAnchor := false})⟩,
  ⟨"--no-end-anchor", none, .flag (fun c => {c with endAnchor := false})⟩,
  ⟨"--no-anchors", none, .flag (fun c => {c with startAnchor := false, endAnchor := false})⟩,
  ⟨"--verbose", some 'x', .flag (fun c => {c with verbose := true})⟩,
  ⟨"--colorize", some 'c', .flag (fun c => {c with colorize := true})⟩,
  ⟨"--ignore-case", some 'i', .flag (fun c => {c with ignoreCase := true})⟩,
  ⟨"--capture-groups", some 'g', .flag (fun c => {c with captureGroups := true})⟩,
  ⟨"--help", some 'h', .help⟩,
  ⟨"--version", some 'v', .version⟩]

private def Switch.label (o : Switch) : String :=
  match o.action with
  | .value .file => o.name ++ " <FILE>"
  | .value .minRepetitions => o.name ++ " <QUANTITY>"
  | .value .minSubstringLength => o.name ++ " <LENGTH>"
  | _ => o.name

private def diagnostic (msg : String) (showUsage : Bool := true) : Request :=
  let mid := if showUsage then usage ++ "\n\n" else ""
  .emit 2 "" ("error: " ++ msg ++ "\n\n" ++ mid ++ "For more information, try '--help'.\n")

private def missingValue (o : Switch) : Request :=
  diagnostic ("a value is required for '" ++ o.label ++ "' but none was supplied") false

private def invalidValue (o : Switch) (v why : String) : Request :=
  diagnostic ("invalid value '" ++ v ++ "' for '" ++ o.label ++ "': " ++ why) false

private inductive Token where
  | operand
  | delimiter
  | longOpt (o : Switch) (attached : Option String)
  | shortOpts (xs : List (Char × Switch))

private def shortEntry (ch : Char) : Option (Char × Switch) :=
  (switches.find? (fun o => o.shortName == some ch)).map (fun o => (ch, o))

private def classify (word : String) : Token :=
  match word.toList with
  | ['-', '-'] => .delimiter
  | '-' :: '-' :: cs =>
    let name := "--" ++ String.ofList (cs.takeWhile (· != '='))
    match switches.find? (fun o => o.name == name) with
    | none => .operand
    | some o =>
      match cs.dropWhile (· != '=') with
      | [] => .longOpt o none
      | _ :: v => .longOpt o (some (String.ofList v))
  | '-' :: ch :: cs =>
    -- Inspect the whole cluster before executing even its first switch.
    match (ch :: cs).mapM shortEntry with
    | none => .operand
    | some opts => .shortOpts opts
  | _ => .operand

private structure ScanState where
  cfg : Config := {}
  seen : List String := []
  fileName : Option String := none

private def commit (s : ScanState) (o : Switch) : Except Request ScanState :=
  if s.seen.contains o.name then
    .error (diagnostic ("the argument '" ++ o.label ++ "' cannot be used multiple times"))
  else
    .ok { s with seen := o.name :: s.seen }

-- Check the bound at each digit: a rejected number never needs a large Nat accumulator.
private def digitsU32 (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | ch :: cs =>
    if ch.isDigit then
      let n := acc * 10 + (ch.toNat - '0'.toNat)
      if n > 4294967295 then none else digitsU32 n cs
    else none

private def unsignedValue (v : String) : Option Nat :=
  let ds := match v.toList with | '+' :: cs => cs | cs => cs
  if ds.isEmpty then none else digitsU32 0 ds

private def setNumber (s : ScanState) (o : Switch) (v : String) (set : Config → Nat → Config) :
    Except Request ScanState :=
  match unsignedValue v with
  | none => .error (invalidValue o v "Value is not a valid unsigned integer")
  | some 0 => .error (invalidValue o v "Value must not be zero")
  | some n => commit { s with cfg := set s.cfg n } o

private def setValue (s : ScanState) (o : Switch) (k : ValueKey) (v : String) :
    Except Request ScanState :=
  if s.seen.contains o.name then
    .error (diagnostic ("the argument '" ++ o.label ++ "' cannot be used multiple times"))
  else match k with
  | .file =>
    if v.isEmpty then .error (missingValue o)
    else commit { s with fileName := some v } o
  | .minRepetitions => setNumber s o v (fun c n => { c with minRepetitions := n })
  | .minSubstringLength => setNumber s o v (fun c n => { c with minSubstringLength := n })

private def finish (s : ScanState) (items : List String) : Request :=
  if s.fileName.isSome && !items.isEmpty then
    diagnostic "the argument '--file <FILE>' cannot be used with '[INPUT]...'"
  else
    let noInput := s.fileName.isNone && items.isEmpty
    let missing :=
      (if s.cfg.surrogates && !s.cfg.escape then ["--escape"] else []) ++
      (if noInput then ["--file <FILE>"] else []) ++
      (if noInput then ["<INPUT>..."] else [])
    if missing.isEmpty then
      match s.fileName with
      | some f => .file s.cfg f
      | none => .inputs s.cfg items
    else diagnostic ("the following required arguments were not provided:\n  " ++
      String.intercalate "\n  " missing)

private inductive Step where
  | ready (s : ScanState)
  | need (s : ScanState) (o : Switch) (k : ValueKey)
  | done (request : Request)

private def toStep : Except Request ScanState → Step
  | .error r => .done r
  | .ok s => .ready s

private def visit (s : ScanState) (o : Switch) (longForm : Bool) : Step :=
  match o.action with
  | .flag set => toStep (commit { s with cfg := set s.cfg } o)
  | .value k => .need s o k
  | .help => .done (.emit 0 (if longForm then longHelp else shortHelp) "")
  | .version => .done (.emit 0 versionText "")

private def longStep (s : ScanState) (o : Switch) : Option String → Step
  | none => visit s o true
  | some v =>
    match o.action with
    | .value k => toStep (setValue s o k v)
    | _ => .done (diagnostic ("unexpected value '" ++ v ++ "' for '" ++ o.name ++
      "' found; no more were expected"))

private def shortSteps (s : ScanState) : List (Char × Switch) → Step
  | [] => .ready s
  | (_, o) :: os =>
    match visit s o false with
    | .ready next => shortSteps next os
    | .done r => .done r
    | .need next arg k =>
      match os with
      | [] => .need next arg k
      | _ :: _ => toStep (setValue next arg k (String.ofList (os.map Prod.fst)))

private def readWord (s : ScanState) (word : String) (rest : List String) : Step :=
  match classify word with
  | .operand => .done (finish s (word :: rest))
  | .delimiter => .done (finish s rest)
  | .longOpt o v => longStep s o v
  | .shortOpts opts => shortSteps s opts

private def scan (s : ScanState) : List String → Request
  | [] => finish s []
  | word :: rest =>
    match readWord s word rest with
    | .done r => r
    | .ready next => scan next rest
    | .need next o k =>
      match rest with
      | [] => missingValue o
      | v :: tail =>
        match classify v with
        | .operand =>
          match setValue next o k v with
          | .ok ready => scan ready tail
          | .error r => r
        | .longOpt p (some value) =>
          match p.action with
          | .value _ => missingValue o
          | _ => diagnostic ("unexpected value '" ++ value ++ "' for '" ++ p.name ++ "' found; no more were expected")
        | _ => missingValue o

/-- Parse argument strings after argv[0]. Reading files and standard input is left to the caller. -/
def parse (args : List String) : Request := scan {} args

end Grex.Cli
