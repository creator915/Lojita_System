import Melody.Types
namespace Melody.Cli

open Melody.Types

private def usage := "Usage: executable [OPTIONS] [INPUT_FILE_PATH]"

private def helpText : String := String.intercalate "\n" [
  "A CLI wrapping the Melody language compiler",
  "",
  usage,
  "",
  "Arguments:",
  "  [INPUT_FILE_PATH]  Read from a file",
  "                     Use '-' and or pipe input to read from stdin",
  "",
  "Options:",
  "  -o, --output <OUTPUT_FILE_PATH>           Write to a file",
  "  -n, --no-color                            Print output with no color",
  "  -r, --repl                                Start the Melody REPL",
  "      --generate-completions <completions>  Outputs completions for the selected shell",
  "                                            To use, write the output to the appropriate location for your shell",
  "  -t, --test <test>                         Test the compiled regex against a string",
  "  -f, --test-file <test-file>               Test the compiled regex against the contents of a file",
  "  -h, --help                                Print help",
  "  -V, --version                             Print version",
  ""]

private inductive Flag where
  | output | noColor | repl | completions | test | testFile | help | version | input
  deriving BEq

private def mainFlags : List Flag := [.output, .noColor, .repl, .completions, .test, .testFile]
private def allFlags := mainFlags ++ [.help, .version]

private def Flag.longName : Flag → String
  | .output => "output"
  | .noColor => "no-color"
  | .repl => "repl"
  | .completions => "generate-completions"
  | .test => "test"
  | .testFile => "test-file"
  | .help => "help"
  | .version => "version"
  | .input => "INPUT_FILE_PATH"

private def shortFlag : Char → Option Flag
  | 'o' => some .output
  | 'n' => some .noColor
  | 'r' => some .repl
  | 't' => some .test
  | 'f' => some .testFile
  | 'h' => some .help
  | 'V' => some .version
  | _ => none

private def Flag.valueName : Flag → Option String
  | .output => some "OUTPUT_FILE_PATH"
  | .completions => some "completions"
  | .test => some "test"
  | .testFile => some "test-file"
  | _ => none

private def Flag.label (f : Flag) : String :=
  let base := if f == .input then "[INPUT_FILE_PATH]" else "--" ++ f.longName
  match f.valueName with
  | some v => base ++ " <" ++ v ++ ">"
  | none => base

private def clashes (f g : Flag) : Bool :=
  if f == g || f == .noColor || g == .noColor then false
  else if f == .completions || g == .completions then true
  else if f == .input || g == .input then false
  else !((f == .output && g == .repl) || (f == .repl && g == .output))

private def usedUsage (flags : List Flag) (inputGiven : Bool) : String :=
  String.intercalate " " (["Usage: executable"] ++ flags.map Flag.label ++
    [if inputGiven then "<INPUT_FILE_PATH>" else "[INPUT_FILE_PATH]"])

private def groupUsage : String :=
  "Usage: executable <" ++ String.intercalate "|" ("INPUT_FILE_PATH" :: mainFlags.map Flag.label) ++ ">"

private def diagnostic (msg : String) (use : Option String := some usage) : Reply :=
  { code := 2, err := "error: " ++ msg ++ (match use with
      | some u => "\n\n" ++ u
      | none => "") ++ "\n\nFor more information, try '--help'.\n" }

private def missingValue (f : Flag) : Reply :=
  diagnostic ("a value is required for '" ++ f.label ++ "' but none was supplied") none

private def unexpected (arg : String) : String := "unexpected argument '" ++ arg ++ "' found"

private def unknownSwitch (arg : String) (use : String := usage) : Reply :=
  diagnostic (unexpected arg ++ "\n\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'") (some use)

-- Compare long names by matches in a sliding window and their order. Keep the
-- similarity as a fraction so suggestions need no floating-point arithmetic.
private def similarity (a b : Array Char) : Nat × Nat := Id.run do
  let x := a.size
  let y := b.size
  let radius := max x y / 2 - 1
  let mut chosen : List Nat := []
  for i in [:x] do
    for j in [i-radius:min y (i+radius+1)] do
      if a[i]? == b[j]? && !chosen.contains j then
        chosen := j :: chosen
        break
  let m := chosen.length
  if m == 0 then return (0, 1)
  let inOrder := (List.range y).filter fun j => chosen.contains j
  let mut diffs := 0
  for (j, k) in chosen.reverse.zip inOrder do
    if b[j]? != b[k]? then diffs := diffs + 1
  return (2*m*m*(x+y) + (2*m-diffs)*x*y, 6*x*y*m)

private def similarFlag (name : String) : Option Flag := Id.run do
  let chars := name.toList.toArray
  let mut best := (7, 10)
  let mut pick := none
  for f in allFlags do
    let score := similarity chars f.longName.toList.toArray
    if score.1 * 10 >= 7 * score.2 && score.1 * best.2 >= best.1 * score.2 then
      best := score
      pick := some f
  return pick

private def corrective (f : Flag) (committed : Bool) : String :=
  if !committed then usedUsage [f] false
  else if mainFlags.contains f then groupUsage
  else groupUsage.replace "executable " ("executable " ++ f.label ++ " ")

private def unknownLong (name : String) (committed : Bool) : Reply :=
  let actual := "--" ++ name
  match similarFlag name with
  | none => unknownSwitch actual (if committed then groupUsage else usage)
  | some near =>
    let use := corrective near (committed || mainFlags.contains near)
    diagnostic (unexpected actual ++ "\n\n  tip: a similar argument exists: '--" ++ near.longName ++ "'")
      (some use)

private structure Scan where
  opts : Options := {}
  shell : Option String := none
  -- Preserve occurrence order: the first of two conflicting modes is the
  -- one retained in the corrective usage.
  seen : List Flag := []
  pending : Option Flag := none
  literals : Bool := false
  delayed : Bool := false

-- The error branch of a step is a terminal Reply (including help/version).
private abbrev Step := Except Reply Scan

private def record (s : Scan) (f : Flag) (v : String := "") : Step := do
  if s.seen.contains f then
    throw (diagnostic ("the argument '" ++ f.label ++ "' cannot be used multiple times"))
  let s := { s with pending := none, seen := s.seen ++ [f], delayed := false }
  match f with
  | .output => return { s with opts.output := some v }
  | .noColor => return { s with opts.noColor := true }
  | .repl => return { s with opts.repl := true }
  | .completions => return { s with shell := some v }
  | .test => return { s with opts.test := some v }
  | .testFile => return { s with opts.testFile := some v }
  | .input => return { s with opts.input := some v }
  | .help => throw { out := helpText }
  | .version => throw { out := "melody_cli 0.20.0\n" }

private def readFlag (s : Scan) (f : Flag) (attached : Option String) : Step := do
  if let some p := s.pending then throw (missingValue p)
  if f.valueName.isSome then
    match attached with
    | some value => record s f value
    | none => return { s with pending := some f }
  else
    if let some value := attached then
      throw (diagnostic ("unexpected value '" ++ value ++ "' for '" ++ f.label ++ "' found; no more were expected")
        (some (corrective f (s.seen.length > (if s.delayed then 1 else 0)))))
    record s f

private def readShort (s : Scan) : List Char → Step
  | [] => .ok s
  | c :: cs => do
    let some f := shortFlag c | throw (unknownSwitch ("-" ++ String.singleton c))
    if f.valueName.isSome then
      -- A value-taking short option owns the whole remainder of this word.
      readFlag s f (match cs with
        | [] => none
        | '=' :: rest => some (String.ofList rest)
        | _ => some (String.ofList cs))
    else
      let next ← readFlag s f none
      readShort next cs

private def readLong (s : Scan) (cs : List Char) : Step := do
  let (name, tailChars) := cs.span (· != '=')
  let name := String.ofList name
  let some f := allFlags.find? (fun k => k.longName == name) | throw (unknownLong name (!s.seen.isEmpty))
  readFlag s f (tailChars.tail?.map String.ofList)

private def operand (s : Scan) (word : String) : Step :=
  if let some f := s.pending then (record s f word).map fun z => {z with delayed := true}
  else if s.opts.input.isSome then .error (diagnostic (unexpected word))
  else .ok { s with opts.input := some word, seen := s.seen ++ [.input], delayed := true }

private def step (s : Scan) (word : String) : Step :=
  if s.literals then operand s word
  else
    match word.toList with
    | ['-', '-'] => if let some f := s.pending then .error (missingValue f) else .ok { s with literals := true }
    | '-' :: '-' :: name => readLong s name
    | '-' :: c :: cs => readShort s (c :: cs)
    | _ => operand s word

private def conflict (s : Scan) : Option Reply := do
  let first ← s.seen.find? fun f => s.seen.any (clashes f)
  let other :: rest := s.seen.filter (clashes first) | none
  let against := if rest.isEmpty then " '" ++ other.label ++ "'"
    else ":\n" ++ String.intercalate "\n" ((other :: rest).map fun f => "  " ++ f.label)
  let kept := s.seen.filter fun k => !clashes k first
  return diagnostic ("the argument '" ++ first.label ++ "' cannot be used with" ++ against)
    (some (usedUsage (kept.filter (· != .input)) (kept.contains .input)))

private def shellReply (completions : String → Option String) (shell : String) : Reply :=
  match completions shell with
  | some script => { out := script }
  | none => { err := "Unknown or unsupported shell: '" ++ shell ++
      "'\nTry one of: 'bash', 'zsh', 'fish', 'elvish', 'powershell'\n\n" }

/-- Parse argv *after* the executable name. File handling, stdin, tests, and the
    REPL are left to the caller; the completion callback supplies final text. -/
def parse (completions : String → Option String) (args : List String) : Cmd :=
  match args.foldlM step ({} : Scan) with
  | .error reply => .finish reply
  | .ok s =>
    if let some f := s.pending then .finish (missingValue f)
    else if let some reply := conflict s then .finish reply
    else if let some shell := s.shell then .finish (shellReply completions shell)
    else .run s.opts

end Melody.Cli
