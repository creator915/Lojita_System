import Solar.Types
import Solar.Render
namespace Solar.Cli
open Solar.Types

def longHelp := "Blazingly fast Solidity compiler\n\nUsage: executable [OPTIONS] [INPUT]...\n\nArguments:\n  [INPUT]...\n          Files to compile, or import remappings.\n          \n          `-` specifies standard input.\n          \n          Import remappings are specified as `[context:]prefix=path`. See <https://docs.soliditylang.org/en/latest/path-resolution.html#import-remapping>.\n\nOptions:\n  -j, --threads <THREADS>\n          Number of threads to use. Zero specifies the number of logical cores\n          \n          [default: 8]\n          [aliases: --jobs]\n\n      --evm-version <EVM_VERSION>\n          EVM version\n          \n          [default: prague]\n          [possible values: homestead, tangerineWhistle, spuriousDragon, byzantium, constantinople, petersburg, istanbul, berlin, london, paris, shanghai, cancun, prague, osaka]\n\n      --stop-after <STOP_AFTER>\n          Stop execution after the given compiler stage\n          \n          [possible values: parsing, lowering, analysis]\n\n      --out-dir <OUT_DIR>\n          Directory to write output files\n\n      --emit <EMIT>\n          Comma separated list of types of output for the compiler to emit\n          \n          [possible values: abi, hashes]\n\n  -Z <FLAG>\n          Unstable flags. WARNING: these are completely unstable, and may change at any time.\n          \n          See `-Zhelp` for more details.\n\n  -h, --help\n          Print help (see a summary with '-h')\n\n  -V, --version\n          Print version\n\nInput options:\n      --base-path <BASE_PATH>\n          Use the given path as the root of the source tree\n\n  -I, --include-path <INCLUDE_PATH>\n          Directory to search for files.\n          \n          Can be used multiple times.\n\n      --allow-paths <ALLOW_PATHS>\n          Allow a given path for imports\n\nDisplay options:\n      --color <COLOR>\n          Coloring\n          \n          [default: auto]\n          [possible values: auto, always, never]\n\n  -v, --verbose\n          Use verbose output\n\n      --pretty-json\n          Pretty-print JSON output.\n          \n          Does not include errors. See `--pretty-json-err`.\n\n      --pretty-json-err\n          Pretty-print error JSON output\n\n      --error-format <ERROR_FORMAT>\n          How errors and other messages are produced\n          \n          [default: human]\n          [possible values: human, json, rustc-json]\n\n      --error-format-human <VALUE>\n          Human-readable error message style\n          \n          [default: unicode]\n          [possible values: ascii, unicode, short]\n\n      --diagnostic-width <WIDTH>\n          Terminal width for error message formatting\n\n      --no-warnings\n          Whether to disable warnings\n"
def shortHelp := "Blazingly fast Solidity compiler\n\nUsage: executable [OPTIONS] [INPUT]...\n\nArguments:\n  [INPUT]...  Files to compile, or import remappings\n\nOptions:\n  -j, --threads <THREADS>          Number of threads to use. Zero specifies the number of logical cores [default: 8] [aliases: --jobs]\n      --evm-version <EVM_VERSION>  EVM version [default: prague] [possible values: homestead, tangerineWhistle, spuriousDragon, byzantium, constantinople, petersburg, istanbul, berlin, london, paris, shanghai, cancun, prague, osaka]\n      --stop-after <STOP_AFTER>    Stop execution after the given compiler stage [possible values: parsing, lowering, analysis]\n      --out-dir <OUT_DIR>          Directory to write output files\n      --emit <EMIT>                Comma separated list of types of output for the compiler to emit [possible values: abi, hashes]\n  -Z <FLAG>                        Unstable flags. WARNING: these are completely unstable, and may change at any time\n  -h, --help                       Print help (see more with '--help')\n  -V, --version                    Print version\n\nInput options:\n      --base-path <BASE_PATH>        Use the given path as the root of the source tree\n  -I, --include-path <INCLUDE_PATH>  Directory to search for files\n      --allow-paths <ALLOW_PATHS>    Allow a given path for imports\n\nDisplay options:\n      --color <COLOR>                Coloring [default: auto] [possible values: auto, always, never]\n  -v, --verbose                      Use verbose output\n      --pretty-json                  Pretty-print JSON output\n      --pretty-json-err              Pretty-print error JSON output\n      --error-format <ERROR_FORMAT>  How errors and other messages are produced [default: human] [possible values: human, json, rustc-json]\n      --error-format-human <VALUE>   Human-readable error message style [default: unicode] [possible values: ascii, unicode, short]\n      --diagnostic-width <WIDTH>     Terminal width for error message formatting\n      --no-warnings                  Whether to disable warnings\n"
def version := "solar Version: 0.1.8\nCommit SHA: 68ee0465d27e83bb91d1fb3a655d4b005394c27a\nBuild Timestamp: 2026-06-11T22:26:27.063303266Z\nBuild Features: mimalloc,tracing\nBuild Profile: release\n"
def zHelp := "error: List of all unstable flags.\nWARNING: these are completely unstable, and may change at any time!\n\nOptions:\n      -Zui-testing\n          Enables UI testing mode\n\n      -Ztrack-diagnostics\n          Prints a note for every diagnostic that is emitted with the creation and emission location.\n          \n          This is enabled by default on debug builds.\n\n      -Zparse-yul\n          Enables parsing Yul files for testing\n\n      -Zno-resolve-imports\n          Disables import resolution\n\n      -Zdump=<KIND[=PATHS...]>\n          Print additional information about the compiler's internal state.\n          \n          Valid kinds are `ast` and `hir`.\n\n      -Zast-stats\n          Print AST stats\n\n      -Zspan-visitor\n          Run the span visitor after parsing\n\n      -Zprint-max-storage-sizes\n          Print contracts' max storage sizes\n\n      -Ztypeck\n          Type check the program. WIP\n\n      -Zhelp\n          Print help\n\nUsage: solar [OPTIONS] [INPUT]...\n\nFor more information, try '--help'.\n"

structure Flag where
  name : String
  valueName : String := ""
  choices : List String := []
  many : Bool := false

def switch (name : String) : Flag := { name }
def opt (name metavar : String) (values : List String := []) (many := false) : Flag :=
  { name, valueName := metavar, choices := values, many }

def flags : List Flag :=
  [opt "threads" "THREADS",
   opt "evm-version" "EVM_VERSION"
     ["homestead", "tangerineWhistle", "spuriousDragon", "byzantium", "constantinople",
      "petersburg", "istanbul", "berlin", "london", "paris", "shanghai", "cancun", "prague", "osaka"],
   opt "stop-after" "STOP_AFTER" ["parsing", "lowering", "analysis"],
   opt "out-dir" "OUT_DIR",
   opt "emit" "EMIT" ["abi", "hashes"] true,
   opt "Z" "FLAG" [] true,
   opt "base-path" "BASE_PATH",
   opt "include-path" "INCLUDE_PATH" [] true,
   opt "allow-paths" "ALLOW_PATHS" [] true,
   opt "color" "COLOR" ["auto", "always", "never"],
   switch "verbose", switch "pretty-json", switch "pretty-json-err",
   opt "error-format" "ERROR_FORMAT" ["human", "json", "rustc-json"],
   opt "error-format-human" "VALUE" ["ascii", "unicode", "short"],
   opt "diagnostic-width" "WIDTH",
   switch "no-warnings", switch "help", switch "version"]

def shortName : Char → String
  | 'j' => "threads"
  | 'I' => "include-path"
  | 'Z' => "Z"
  | 'v' => "verbose"
  | 'h' => "help"
  | 'V' => "version"
  | _ => ""

def Flag.label (f : Flag) : String :=
  (if f.name == "Z" then "-Z" else "--" ++ f.name) ++
    (if f.valueName == "" then "" else " <" ++ f.valueName ++ ">")

def Flag.possible (f : Flag) : String :=
  if f.choices.isEmpty then ""
  else "\n  [possible values: " ++ String.intercalate ", " f.choices ++ "]"

def splitValue (s : String) : String × Option String :=
  match s.splitOn "=" with
  | [] => ("", none)
  | [name] => (name, none)
  | name :: vs => (name, some (String.intercalate "=" vs))

-- Jaro-Winkler similarity on character sequences, in millionths. Only small
-- dictionary words are compared. Long arguments cannot clear the threshold.
def similarity (s t : String) : Nat := Id.run do
  let a := s.toList.toArray
  let b := t.toList.toArray
  let m := a.size
  let n := b.size
  if m == 0 || n == 0 || m > 10*n || n > 10*m then return 0
  let window := max m n / 2 - 1
  let mut marked := Array.replicate n false
  let mut matchesA := #[]
  for i in [:m] do
    for j in [i-window : min n (i+window+1)] do
      if !marked[j]! && a[i]! == b[j]! then
        marked := marked.setIfInBounds j true
        matchesA := matchesA.push a[i]!
        break
  let k := matchesA.size
  if k == 0 then return 0
  let mut p := 0
  let mut diff := 0
  for j in [:n] do
    if marked[j]! then
      if matchesA[p]! != b[j]! then diff := diff + 1
      p := p + 1
  let scale := 1000000
  let score := ((k*k*(m+n) + m*n*(k-diff/2))*scale) / (3*m*n*k)
  if score ≤ 700000 then return score
  let mut same := 0
  for i in [:min 4 (min m n)] do
    if a[i]! != b[i]! then break
    same := same + 1
  return score + (scale-score)*same/10

def suggestions (s : String) (candidates : List String) : List String :=
  let scores := candidates.map fun t => (similarity s t, t)
  ((scores.filter (fun x => x.1 >= 700000)).mergeSort (fun a b => a.1 >= b.1)).map Prod.snd

def valueTip (v : String) (values : List String) : String :=
  match (suggestions v values).take 1 with
  | [] => ""
  | [x] => "\n\n  tip: a similar value exists: '" ++ x ++ "'"
  | xs => "\n\n  tip: some similar values exist: '" ++ String.intercalate "', '" xs ++ "'"

def usage (specific : String := "") : String :=
  "\n\nUsage: executable " ++ (if specific == "" then "[OPTIONS]" else specific) ++ " [INPUT]..."

def errorOutput (msg : String) : Output :=
  { code := 2, err := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n" }

def missing (f : Flag) : Output :=
  errorOutput ("a value is required for '" ++ f.label ++ "' but none was supplied" ++ f.possible)

def invalid (f : Flag) (v : String) (reason : String := "") : Output :=
  if v == "" && reason == "" then missing f
  else errorOutput ("invalid value '" ++ v ++ "' for '" ++ f.label ++ "'" ++
    (if reason == "" then f.possible ++ valueTip v f.choices else ": " ++ reason))

def repeated (f : Flag) : Output :=
  errorOutput ("the argument '" ++ f.label ++ "' cannot be used multiple times" ++ usage "")

def unexpected (arg : String) : Output :=
  let names := (flags.map Flag.name).filter (· != "Z")
  let hint := if arg.startsWith "--" then
    (suggestions (arg.drop 2).toString ("jobs" :: names)).head? else none
  let tip := match hint with
    | none => ""
    | some x => "\n  tip: a similar argument exists: '--" ++ x ++ "'"
  let label := match hint with
    | none => ""
    | some x => match flags.find? (fun f => f.name == (if x == "jobs" then "threads" else x)) with
      | some f => f.label
      | none => ""
  errorOutput ("unexpected argument '" ++ arg ++ "' found\n" ++ tip ++
    (if hint.isSome then "" else "\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'") ++ usage label)

def extra (f : Flag) (v : String) : Output :=
  errorOutput ("unexpected value '" ++ v ++ "' for '" ++ f.label ++
    "' found; no more were expected" ++ usage f.label)

def number (f : Flag) (v : String) : Except Output Nat := do
  if v.isEmpty then throw (invalid f v "cannot parse integer from empty string")
  let digits := if v.startsWith "+" then (v.drop 1).toString else v
  if digits.isEmpty then throw (invalid f v "invalid digit found in string")
  let mut n := 0
  for c in digits.toList do
    if !c.isDigit then throw (invalid f v "invalid digit found in string")
    n := n*10 + (c.toNat - '0'.toNat)
    if n > 18446744073709551615 then
      throw (invalid f v "number too large to fit in target type")
  return n


-- Unstable options are parsed as a second command after all normal flags.
def unstableNames : List String :=
  ["ui-testing", "track-diagnostics", "parse-yul", "no-resolve-imports", "dump",
   "ast-stats", "span-visitor", "print-max-storage-sizes", "typeck", "help"]

def unstableError (msg : String) (showUsage := true) : Output :=
  errorOutput (" " ++ msg ++
    (if showUsage then "\n\nUsage: solar [OPTIONS]" else "") ++
    "\n\nFor more information, try '-Zhelp'.\n\nUsage: solar [OPTIONS] [INPUT]...")

def checkUnstable (zs : List String) : Except Output Unit := do
  let mut used := []
  for z in zs do
    let (name, value) := splitValue z
    let label := "-Z" ++ name ++ (if name == "dump" then "=<KIND[=PATHS...]>" else "")
    if !unstableNames.contains name then
      let tip := match (suggestions name unstableNames).head? with
        | some x => "\n\n  tip: a similar argument exists: '-Z" ++ x ++ "'"
        | none => ""
      throw (unstableError ("unexpected argument '-Z" ++ name ++ "' found" ++ tip))
    if name == "dump" then
      let some v := value
        | throw (unstableError ("equal sign is needed when assigning values to '" ++ label ++ "'"))
      let kind := (splitValue v).1
      if kind != "ast" && kind != "hir" then
        throw (unstableError ("invalid value '" ++ v ++ "' for '" ++ label ++
          "': Matching variant not found") false)
    else if let some v := value then
      throw (unstableError ("unexpected value '" ++ v ++ "' for '" ++ label ++
        "' found; no more were expected\n\nUsage: solar " ++ label) false)
    if name == "help" then throw { out := zHelp }
    if used.contains name then
      throw (unstableError ("the argument '" ++ label ++ "' cannot be used multiple times"))
    used := name :: used

-- Accumulate the repeated fields in reverse. A pending flag consumes the next
-- argument only if that argument is not itself a flag.
structure State where
  opts : Options := {}
  seen : List String := []
  pending : Option Flag := none
  positional : Bool := false
  duplicateEmit : Option String := none

def validate (f : Flag) (v : String) : Except Output Unit := do
  if !f.choices.isEmpty && !f.choices.contains v then throw (invalid f v)

def assign (s : State) (f : Flag) (v : String) : Except Output State := do
  let o := s.opts
  if f.name == "emit" then
    let mut abi := o.abi
    let mut hashes := o.hashes
    let mut dup := s.duplicateEmit
    for kind in v.splitOn "," do
      validate f kind
      if dup.isNone && (if kind == "abi" then abi else hashes) then
        dup := some kind
      if kind == "abi" then abi := true else hashes := true
    return { s with opts := { o with abi, hashes }, duplicateEmit := dup }
  validate f v
  let opts : Options ← match f.name with
    | "threads" => pure { o with threads := ← number f v }
    | "diagnostic-width" => pure { o with width := ← number f v }
    | "evm-version" => pure { o with evm := v }
    | "stop-after" => pure { o with stop := v }
    | "out-dir" => pure { o with outDir := some v }
    | "base-path" => pure { o with basePath := some v }
    | "include-path" => pure { o with includes := v :: o.includes }
    | "allow-paths" => pure { o with allowPaths := (v.splitOn ",").reverse ++ o.allowPaths }
    | "color" => pure { o with color := v }
    | "error-format" => pure { o with format := v }
    | "error-format-human" => pure { o with human := v }
    | "Z" => pure { o with unstable := v :: o.unstable }
    | "verbose" => pure { o with verbose := true }
    | "pretty-json" => pure { o with pretty := true }
    | "pretty-json-err" => pure { o with prettyErr := true }
    | "no-warnings" => pure { o with noWarnings := true }
    | _ => throw (unexpected f.label)
  return { s with opts }

def consumeFlag (s : State) (f : Flag) (value : Option String) (short : Bool) :
    Except Output State := do
  if let some old := s.pending then throw (missing old)
  if f.valueName.isEmpty then
    if let some v := value then throw (extra f v)
    if f.name == "help" then throw { out := if short then shortHelp else longHelp }
    if f.name == "version" then throw { out := if short then "solar 0.1.8 (68ee046 2026-06-11T22:26:27.063303266Z)\n" else version }
  if !f.many && s.seen.contains f.name then throw (repeated f)
  let s := if f.many then s else { s with seen := f.name :: s.seen }
  if f.valueName.isEmpty then assign s f ""
  else match value with
    | some v => assign s f v
    | none => return { s with pending := some f }

def consumeLong (s : State) (arg : String) : Except Output State := do
  let (name, value) := splitValue (arg.drop 2).toString
  let canonical := if name == "jobs" then "threads" else name
  let some f := flags.find? (fun f => f.name == canonical && f.name != "Z")
    | throw (unexpected ("--" ++ name))
  consumeFlag s f value false

-- In a cluster, the first option requiring a value takes the entire suffix.
def consumeShort (s : State) (arg : String) : Except Output State := do
  let mut st := s
  let chars := arg.toList.drop 1
  let mut rest := chars
  for c in chars do
    rest := rest.drop 1
    let some f := flags.find? (fun f => f.name == shortName c)
      | throw (unexpected (String.ofList ['-', c]))
    if !f.valueName.isEmpty then
      let value := match rest with
        | [] => none
        | '=' :: tail => some (String.ofList tail)
        | xs => some (String.ofList xs)
      return ← consumeFlag st f value true
    st ← consumeFlag st f none true
  return st

def step (s : State) (arg : String) : Except Output State := do
  if !s.positional then
    if arg == "--" then
      if let some f := s.pending then throw (missing f)
      return { s with positional := true }
    if arg.startsWith "--" then return ← consumeLong s arg
    if arg.startsWith "-" && arg != "-" then return ← consumeShort s arg
    if let some f := s.pending then return ← assign { s with pending := none } f arg
  return { s with opts := { s.opts with inputs := arg :: s.opts.inputs } }

def parse (args : List String) : Except Output Options := do
  if args.isEmpty || args == ["--"] then throw { code := 2, err := shortHelp }
  let s ← args.foldlM step {}
  if let some f := s.pending then throw (missing f)
  let o := s.opts
  let unstable := o.unstable.reverse
  checkUnstable unstable
  if let some x := s.duplicateEmit then
    throw { code := 1, err := Solar.Render.render o {msg:="cannot specify `--emit " ++ x ++ "` twice"} }
  return { o with
    inputs := o.inputs.reverse
    includes := o.includes.reverse
    allowPaths := o.allowPaths.reverse
    unstable }

def styled (code s : String) := "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

def styleHelp (line : String) : String := Id.run do
  if ["Options:","Arguments:","Display options:","Input options:"].contains line then
    return styled "1m\x1b[4" line
  if line.startsWith "Usage: " then
    let rest := (line.drop 7).toString
    let cmd := (rest.splitOn " ").headD ""
    return styled "1m\x1b[4" "Usage:" ++ " " ++ styled "1" cmd ++ (rest.drop cmd.length).toString
  if line.startsWith "  -" || line.startsWith "      -" then
    let mut inFlags := true
    let mut parts := []
    for part in line.splitOn " " do
      if !part.isEmpty && !part.startsWith "-" then inFlags := false
      let mut s := part
      if inFlags && !part.isEmpty then
        if part.endsWith "," then s := styled "1" (part.dropEnd 1).toString ++ ","
        else if part.startsWith "-Zdump=" then s := styled "1" "-Zdump" ++ styled "1" "=" ++ (part.drop 7).toString
        else s := styled "1" part
      parts := s::parts
    return String.intercalate " " parts.reverse
  return line

def cliLine (line : String) : String := Id.run do
  if line.startsWith "For more information" then return line.replace "--help" (styled "1" "--help")
  if line.startsWith "  [possible values: " then
    let items := ((line.drop 20).dropEnd 1).toString.splitOn ", "
    return "  [possible values: " ++ String.intercalate ", " (items.map (styled "32")) ++ "]"
  let tip := line.startsWith "  tip:"
  if !tip && !line.startsWith "error:" then return styleHelp line
  let mut chunks := []
  for (s,i) in (line.splitOn "'").zipIdx do
    let part :=
      if i%2 == 0 then s
      else if tip && (i != 1 || !line.startsWith "  tip: to pass") then styled "32" s
      else if i > 1 then styled "1" s
      else styled "33" s
    chunks := part::chunks
  let colored := String.intercalate "'" chunks.reverse
  if tip then return colored.replace "tip:" (styled "32" "tip:")
  return colored.replace "error:" (styled "1m\x1b[31" "error:")

def terminal (s : String) := String.intercalate "\n" ((s.splitOn "\n").map cliLine)

end Solar.Cli
