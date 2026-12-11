import Jq.Types
namespace Jq.Cli
open Jq.Types

structure Options where
  print : PrintOpts := {}
  nullInput : Bool := false
  rawInput : Bool := false
  slurp : Bool := false
  stream : Bool := false
  streamErrors : Bool := false
  seqMode : Bool := false
  raw : Bool := false
  zero : Bool := false
  join : Bool := false
  exitStatus : Bool := false
  fromFile : Bool := false
  program : String := "."
  files : List String := []
  libs : List String := []
  named : List (String × J) := []
  positional : List J := []
  fileArgs : List (String × String × String) := []
  unbuffered : Bool := false
  debugDisasm : Bool := false
  debugTrace : Bool := false
  debugTraceAll : Bool := false
  runTests : Bool := false
  deriving Inhabited

-- Both immediate successes (-h, -V, ...) and failures bypass evaluation.
private abbrev Result (α : Type) := Except (Nat × String × String) α

private def usage : String :=
  "jq - commandline JSON processor [version " ++ String.ofList (version.toList.drop 3) ++
  String.join [
    "]\n",
    "\n",
    "Usage:\tjq [options] <jq filter> [file...]\n",
    "\tjq [options] --args <jq filter> [strings...]\n",
    "\tjq [options] --jsonargs <jq filter> [JSON_TEXTS...]\n",
    "\n",
    "jq is a tool for processing JSON inputs, applying the given filter to\n",
    "its JSON text inputs and producing the filter's results as JSON on\n",
    "standard output.\n",
    "\n",
    "The simplest filter is ., which copies jq's input to its output\n",
    "unmodified except for formatting. For more advanced filters see\n",
    "the jq(1) manpage (\"man jq\") and/or https://jqlang.org/.\n",
    "\n",
    "Example:\n",
    "\n",
    "\t$ echo '{\"foo\": 0}' | jq .\n",
    "\t{\n",
    "\t  \"foo\": 0\n",
    "\t}\n",
    "\n"]

private def help : String :=
  usage ++ String.join [
    "Command options:\n",
    "  -n, --null-input          use `null` as the single input value;\n",
    "  -R, --raw-input           read each line as string instead of JSON;\n",
    "  -s, --slurp               read all inputs into an array and use it as\n",
    "                            the single input value;\n",
    "  -c, --compact-output      compact instead of pretty-printed output;\n",
    "  -r, --raw-output          output strings without escapes and quotes;\n",
    "      --raw-output0         implies -r and output NUL after each output;\n",
    "  -j, --join-output         implies -r and output without newline after\n",
    "                            each output;\n",
    "  -a, --ascii-output        output strings by only ASCII characters\n",
    "                            using escape sequences;\n",
    "  -S, --sort-keys           sort keys of each object on output;\n",
    "  -C, --color-output        colorize JSON output;\n",
    "  -M, --monochrome-output   disable colored output;\n",
    "      --tab                 use tabs for indentation;\n",
    "      --indent n            use n spaces for indentation (max 7 spaces);\n",
    "      --unbuffered          flush output stream after each output;\n",
    "      --stream              parse the input value in streaming fashion;\n",
    "      --stream-errors       implies --stream and report parse error as\n",
    "                            an array;\n",
    "      --seq                 parse input/output as application/json-seq;\n",
    "  -f, --from-file           load the filter from a file;\n",
    "  -L, --library-path dir    search modules from the directory;\n",
    "      --arg name value      set $name to the string value;\n",
    "      --argjson name value  set $name to the JSON value;\n",
    "      --slurpfile name file set $name to an array of JSON values read\n",
    "                            from the file;\n",
    "      --rawfile name file   set $name to string contents of file;\n",
    "      --args                consume remaining arguments as positional\n",
    "                            string values;\n",
    "      --jsonargs            consume remaining arguments as positional\n",
    "                            JSON values;\n",
    "  -e, --exit-status         set exit status code based on the output;\n",
    "  -V, --version             show the version;\n",
    "  --build-configuration     show jq's build configuration;\n",
    "  -h, --help                show the help;\n",
    "  --                        terminates argument processing;\n",
    "\n",
    "Named arguments are also available as $ARGS.named[], while\n",
    "positional arguments are available as $ARGS.positional[].\n"]

private def usageError {α : Type} : Result α :=
  .error (2, "", usage ++ "For listing the command options, use jq --help.\n")

private def optionError {α : Type} (msg : String) : Result α :=
  .error (2, "", msg ++ "\nUse jq --help for help with command-line options,\n" ++
    "or see the jq manpage, or online docs at https://jqlang.org\n")

private def unknown {α : Type} (arg : String) : Result α :=
  optionError ("jq: Unknown option " ++ arg)

private def showInfo {α : Type} (out : String) : Result α :=
  .error (0, out, "")

-- All accumulated lists in opts are in reverse order until finish.
private inductive ArgMode where
  | files
  | strings
  | json

private structure Scan where
  opts : Options
  hasProgram : Bool := false
  terminated : Bool := false
  mode : ArgMode := .files
  mono : Bool := false

private def finish (s : Scan) (bothTty : Bool) : Result Options :=
  let o := s.opts
  if !s.hasProgram && !o.runTests && (bothTty || o.fromFile) then usageError
  else
    .ok { o with
      print := { o.print with color := o.print.color && !s.mono }
      files := o.files.reverse
      libs := o.libs.reverse
      named := o.named.reverse
      positional := o.positional.reverse
      fileArgs := o.fileArgs.reverse }

private def parseJsonArg (fromJson : String → Except String J) (flag value : String) : Result J :=
  match fromJson value with
  | .ok j => .ok j
  | .error _ => optionError ("jq: invalid JSON text passed to " ++ flag)

private def operand (fromJson : String → Except String J) (s : Scan) (arg : String) :
    Result Scan := do
  let o := s.opts
  if !s.hasProgram then
    return { s with opts := { o with program := arg }, hasProgram := true }
  match s.mode with
  | .files => return { s with opts := { o with files := arg :: o.files } }
  | .strings => return { s with opts := { o with positional := .str arg :: o.positional } }
  | .json =>
    let v ← parseJsonArg fromJson "--jsonargs" arg
    return { s with opts := { o with positional := v :: o.positional } }

private def missingPair {α : Type} (flag : String) : Result α :=
  let param := match flag with
    | "--arg" => "value"
    | "--argjson" => "text"
    | _ => "filename"
  optionError ("jq: " ++ flag ++ " takes two parameters (e.g. " ++ flag ++ " varname " ++ param ++ ")")

-- A file binding reserves the name immediately, before any file is opened.
-- This also means that a duplicate --argjson doesn't even parse its text.
private def bindArg (fromJson : String → Except String J) (s : Scan) (flag name value : String) :
    Result Scan := do
  let o := s.opts
  if o.named.any (fun p => p.1 == name) then return s
  match flag with
  | "--arg" =>
    return { s with opts := { o with named := (name, .str value) :: o.named } }
  | "--argjson" =>
    let v ← parseJsonArg fromJson flag value
    return { s with opts := { o with named := (name, v) :: o.named } }
  | _ =>
    return { s with opts := { o with
      named := (name, .null) :: o.named
      fileArgs := (flag, name, value) :: o.fileArgs } }

private def indentError {α : Type} : Result α :=
  optionError "jq: --indent takes a number between -1 and 7"

private def setIndent (s : Scan) (spaces : String) (compact : Bool := false) : Scan :=
  let o := s.opts
  { s with opts := { o with print := { o.print with indent := spaces, compact := compact } } }

-- Parse a signed decimal width; -1 requests tabs, while 0 keeps pretty line breaks.
private def indentArg (s : Scan) (arg : String) : Result Scan :=
  let cs := arg.toList.dropWhile (fun c => c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13))
  let (neg, digits) := match cs with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  if digits.isEmpty then indentError
  else match digits.dropWhile (· == '0') with
    | [] => .ok (setIndent s "")
    | ['1'] => .ok (if neg then setIndent s "\t" else setIndent s " ")
    | [c] =>
      if !neg && '2' ≤ c && c ≤ '7' then
        .ok (setIndent s (String.ofList (List.replicate (c.toNat - '0'.toNat) ' ')))
      else indentError
    | _ => indentError

private def shortFlag (s : Scan) (arg : String) (c : Char) : Result Scan :=
  let o := s.opts
  match c with
  | 'n' => .ok { s with opts := { o with nullInput := true } }
  | 's' => .ok { s with opts := { o with slurp := true } }
  | 'R' => .ok { s with opts := { o with rawInput := true } }
  | 'f' => .ok { s with opts := { o with fromFile := true } }
  | 'e' => .ok { s with opts := { o with exitStatus := true } }
  | 'r' => .ok { s with opts := { o with raw := true } }
  | 'j' => .ok { s with opts := { o with raw := true, join := true } }
  | 'c' => .ok { s with opts := { o with print.compact := true } }
  | 'a' => .ok { s with opts := { o with print.ascii := true } }
  | 'S' => .ok { s with opts := { o with print.sortKeys := true } }
  | 'C' => .ok { s with opts := { o with print.color := true } }
  | 'M' => .ok { s with mono := true }
  | _ => unknown arg

private def aliases : List (String × Char) :=
  [("--null-input", 'n'), ("--slurp", 's'), ("--raw-input", 'R'),
   ("--from-file", 'f'), ("--exit-status", 'e'), ("--raw-output", 'r'),
   ("--join-output", 'j'), ("--compact-output", 'c'), ("--ascii-output", 'a'),
   ("--sort-keys", 'S'), ("--color-output", 'C'), ("--monochrome-output", 'M')]

private def longFlag (s : Scan) (arg : String) : Result Scan :=
  let o := s.opts
  match arg with
  | "--help" => showInfo help
  | "--version" => showInfo (version ++ "\n")
  | "--build-configuration" => showInfo (buildConfig ++ "\n")
  | "--args" => .ok { s with mode := .strings }
  | "--jsonargs" => .ok { s with mode := .json }
  | "--raw-output0" => .ok { s with opts := { o with raw := true, zero := true } }
  | "--tab" => .ok (setIndent s "\t")
  | "--unbuffered" => .ok { s with opts := { o with unbuffered := true } }
  | "--seq" => .ok { s with opts := { o with seqMode := true } }
  | "--stream" => .ok { s with opts := { o with stream := true } }
  | "--stream-errors" => .ok { s with opts := { o with stream := true, streamErrors := true } }
  | "--debug-dump-disasm" => .ok { s with opts := { o with debugDisasm := true } }
  | "--debug-trace" => .ok { s with opts := { o with debugTrace := true } }
  | "--debug-trace=all" => .ok { s with opts := { o with debugTrace := true, debugTraceAll := true } }
  | _ =>
    match aliases.lookup arg with
    | some c => shortFlag s arg c
    | none => unknown arg

private def flags (s : Scan) (arg : String) : Result Scan :=
  if arg.startsWith "--" then longFlag s arg
  else
    let cs := arg.toList.drop 1
    if cs.contains 'h' then showInfo help
    else if cs.contains 'V' then showInfo (version ++ "\n")
    else cs.foldlM (fun st c => shortFlag st ("-" ++ String.singleton c) c) s

-- In particular, "-" and negative numbers / filters are not switches.
private def isOption (arg : String) : Bool :=
  if !arg.startsWith "-" then false
  else match arg.toList with
    | '-' :: c :: _ => c == '-' || c.isAlpha
    | _ => false

private def addLib (s : Scan) (dir : String) : Scan :=
  { s with opts := { s.opts with libs := dir :: s.opts.libs } }

private def scan (fromJson : String → Except String J) (s : Scan) : List String → Result Scan
  | [] => .ok s
  | arg :: tail => do
    if s.terminated || !isOption arg then
      scan fromJson (← operand fromJson s arg) tail
    else if arg == "--" then
      scan fromJson { s with terminated := true } tail
    else if arg == "--indent" then
      match tail with
      | [] => indentError
      | width :: rest => scan fromJson (← indentArg s width) rest
    else if arg == "-L" || arg == "--library-path" then
      match tail with
      | [] => optionError "-L takes a parameter: (e.g. -L /search/path or -L/search/path)"
      | dir :: rest => scan fromJson (addLib s dir) rest
    else if arg.startsWith "-L" then
      scan fromJson (addLib s (String.ofList (arg.toList.drop 2))) tail
    else if ["--arg", "--argjson", "--slurpfile", "--rawfile"].contains arg then
      match tail with
      | name :: value :: rest => scan fromJson (← bindArg fromJson s arg name value) rest
      | _ => missingPair arg
    else if arg == "--run-tests" then
      return { s with opts := { s.opts with runTests := true, files := tail.reverse } }
    else
      scan fromJson (← flags s arg) tail

def parse (fromJson : String → Except String J) (args : List String) (ttyIn ttyOut : Bool) :
    Except (Nat × String × String) Options := do
  let init : Scan := { opts := { print := { color := ttyOut } } }
  let s ← scan fromJson init args
  finish s (ttyIn && ttyOut)

end Jq.Cli
