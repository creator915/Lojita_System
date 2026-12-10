import Hck.Types
namespace Hck.Cli

open Hck.Types

private inductive BadValue where
  | missing
  | invalid (reason : String)

private def digitError : BadValue := .invalid "invalid digit found in string"

private def readDigits (overflow : String) (limit acc : Nat) : List Char → Except BadValue Nat
  | [] => .ok acc
  | c :: cs =>
    if '0' ≤ c && c ≤ '9' then
      let n := acc * 10 + (c.toNat - '0'.toNat)
      if n > limit then .error (.invalid overflow)
      else readDigits overflow limit n cs
    else .error digitError

private def tooLarge : String := "number too large to fit in target type"

private def threadsValue (raw : String) : Except BadValue Nat :=
  match raw.toList with
  | [] => .error (.invalid "cannot parse integer from empty string")
  | ['+'] => .error digitError
  | '+' :: ds => readDigits tooLarge 18446744073709551615 0 ds
  | ds => readDigits tooLarge 18446744073709551615 0 ds

-- A compression level first parses as signed 64-bit decimal, then undergoes
-- a separate inclusive range check. The range diagnostic prints the number,
-- while the outer invalid-value diagnostic prints the original spelling.
private def levelDigits (neg : Bool) (ds : List Char) : Except BadValue Nat := do
  let limit := if neg then 9223372036854775808 else 9223372036854775807
  let why := if neg then "number too small to fit in target type" else tooLarge
  let n ← readDigits why limit 0 ds
  if (neg && n != 0) || n > 4294967295 then
    let shown := (if neg then "-" else "") ++ toString n
    .error (.invalid (shown ++ " is not in 0..=4294967295"))
  else pure n

private def levelValue (raw : String) : Except BadValue Nat :=
  match raw.toList with
  | [] => .error (.invalid "cannot parse integer from empty string")
  | ['+'] | ['-'] => .error digitError
  | '+' :: ds => levelDigits false ds
  | '-' :: ds => levelDigits true ds
  | ds => levelDigits false ds

private structure ValueArg where
  metavar : String
  allowHyphen : Bool
  append : Bool
  put : (String → Option String) → Opts → String → Except BadValue Opts

private inductive Action where
  | flag (put : Opts → Opts)
  | value (v : ValueArg)
  | help
  | version

private def outputPath : ValueArg :=
  ⟨"OUTPUT", true, false, fun _ c s =>
    if s.isEmpty then .error .missing else .ok { c with output := some s }⟩

private def textArg (varName : String) (put : Opts → String → Opts) : Action :=
  .value ⟨varName, true, false, fun _ c s => .ok (put c s)⟩

private def headerArg (varName : String) (put : Opts → String → Opts) : Action :=
  .value ⟨varName, true, true, fun validate c s =>
    match validate s with
    | some why => .error (.invalid why)
    | none => .ok (put c s)⟩

private def numberArg (varName : String) (read : String → Except BadValue Nat)
    (put : Opts → Nat → Opts) : Action :=
  .value ⟨varName, false, false, fun _ c s => (read s).map (put c)⟩

-- One declaration per option drives recognition, dispatch, help and error labels.
private structure Switch where
  long : String
  short : Option Char
  action : Action
  about : String
  defaultDoc : String

private def switches : List Switch :=
  [ ⟨"output", some 'o',
      .value outputPath,
      "Output file to write to, defaults to stdout", ""⟩,
    ⟨"delimiter", some 'd',
      textArg "DELIMITER" (fun c s => { c with delimiter := s }),
      "Delimiter to use on input files, this is a substring literal by default. To treat it as a literal add the `-L` flag", "\\s+"⟩,
    ⟨"delim-is-literal", some 'L',
      .flag (fun c => { c with literal := true }),
      "Treat the delimiter as a string literal. This can significantly improve performance, especially for single byte delimiters", ""⟩,
    ⟨"use-input-delim", some 'I',
      .flag (fun c => { c with useInput := true }),
      "Use the input delimiter as the output delimiter if the input is literal and no other output delimiter has been set", ""⟩,
    ⟨"output-delimiter", some 'D',
      textArg "OUTPUT_DELIMITER" (fun c s => { c with outDelim := some s }),
      "Delimiter string to use on outputs", "\"\\t\""⟩,
    ⟨"fields", some 'f',
      textArg "FIELDS" (fun c s => { c with fields := some s }),
      "Fields to keep in the output, ex: 1,2-,-5,2-5. Fields are 1-based and inclusive", ""⟩,
    ⟨"exclude", some 'e',
      textArg "EXCLUDE" (fun c s => { c with exclude := some s }),
      "Fields to exclude from the output, ex: 3,9-11,15-. Exclude fields are 1 based and inclusive. Exclude fields take precedence over `fields`", ""⟩,
    ⟨"exclude-header", some 'E',
      headerArg "EXCLUDE_HEADER" (fun c s => { c with exHeaders := s :: c.exHeaders }),
      "Headers to exclude from the output, ex: '^badfield.*$`. This is a string literal by default. Add the `-r` flag to treat as a regex", ""⟩,
    ⟨"header-field", some 'F',
      headerArg "HEADER_FIELD" (fun c s => { c with headers := s :: c.headers }),
      "A string literal or regex to select headers, ex: '^is_.*$`. This is a string literal by default. add the `-r` flag to treat it as a regex", ""⟩,
    ⟨"header-is-regex", some 'r',
      .flag (fun c => { c with headerRegex := true }),
      "Treat the header_fields as regexs instead of string literals", ""⟩,
    ⟨"try-decompress", some 'z',
      .flag (fun c => { c with decompress := true }),
      "Try to find the correct decompression method based on the file extensions", ""⟩,
    ⟨"try-compress", some 'Z',
      .flag (fun c => { c with compress := true }),
      "Try to gzip compress the output", ""⟩,
    ⟨"compression-threads", some 't',
      numberArg "COMPRESSION_THREADS" threadsValue (fun c n => { c with threads := n }),
      "Threads to use for compression, 0 will result in `hck` staying single threaded", "4"⟩,
    ⟨"compression-level", some 'l',
      numberArg "COMPRESSION_LEVEL" levelValue (fun c n => { c with level := n }),
      "Compression level", "6"⟩,
    ⟨"no-mmap", none,
      .flag (fun c => { c with noMmap := true }),
      "Disallow the possibility of using mmap", ""⟩,
    ⟨"crlf", none,
      .flag (fun c => { c with crlf := true }),
      "Support CRLF newlines", ""⟩,
    ⟨"help", some 'h',
      .help,
      "Print help", ""⟩,
    ⟨"version", some 'V',
      .version,
      "Print version", ""⟩ ]

private def valueLabel (name : String) (v : ValueArg) : String :=
  "--" ++ name ++ " <" ++ v.metavar ++ ">"

private def Switch.label (s : Switch) : String :=
  match s.action with
  | .value v => valueLabel s.long v
  | _ => "--" ++ s.long

private def longSwitch (name : String) : Option Switch :=
  switches.find? fun s => s.long == name

private def shortSwitch (key : Char) : Option Switch :=
  switches.find? fun s => s.short == some key

private def intro : String :=
  "* `delimiter` is a regex by default and a fixed substring with `-L` * `header-fields` allows for specifying a literal or a regex to match header names to select columns * both `header-fields` and `fields` order dictate the order of the output columns * input files (not stdin) are automatically compressed * the output delimiter can specified with `-D`"

private def introMore : String :=
  "\n\n## Selection by headers\n\nInstead of specifying fields to output by index ranges (i.e `1-2,4-`), you can specify a regex or string literal to select a headered column to output with the `-F` option. By default `-F` options are treated as string literals. To treat them as regexs add the `-r` flag.\n\n## Ordering of outputs\n\n*Values are written only once*. So for a `fields` value of `4-,1,5-8`, which translates to \"print columns 4 through the end and then the last column and then columns 5 through 8\", columns 5-8 won't be printed again because they were already consumed by the `4-` range.\n\nIf `field-headers` is used as a regex then the headers will be be grouped together in groups that all matched the same regex, and in the order of the regex as specified on the CLI."

private def usage : String := "Usage: executable [OPTIONS] [INPUT]..."

private def optionHelp (full : Bool) (s : Switch) : String :=
  let left := match s.short with
    | none => "      "
    | some c => "  -" ++ String.ofList [c] ++ ", "
  let about := match s.action with
    | .help => s.about ++ (if full then " (see a summary with '-h')"
      else " (see more with '--help')")
    | _ => s.about
  let dflt := if s.defaultDoc.isEmpty then "" else
    (if full then "\n          \n          " else " ") ++ "[default: " ++ s.defaultDoc ++ "]"
  left ++ s.label ++ "\n          " ++ about ++ dflt

private def helpText (full : Bool) : String :=
  let inputHelp := if full then
    "  [INPUT]...\n          Input files to parse, defaults to stdin.\n          \n          If a file has a recognizable file extension indicating that it is compressed, and a local binary to perform decompression is found, decompression will occur automagically. This requires with `-z`."
    else "  [INPUT]...  Input files to parse, defaults to stdin"
  intro ++ (if full then introMore else "") ++ "\n\n" ++ usage ++ "\n\nArguments:\n" ++
    inputHelp ++ "\n\nOptions:\n" ++
    String.intercalate (if full then "\n\n" else "\n") (switches.map (optionHelp full)) ++ "\n"

private def cliError (explanation : String) : CliResult :=
  .exit 2 "" ("error: " ++ explanation ++ "\n\nFor more information, try '--help'.\n")

private def missing (label : String) : CliResult :=
  cliError ("a value is required for '" ++ label ++ "' but none was supplied")

private def multiple (label : String) : CliResult :=
  cliError ("the argument '" ++ label ++ "' cannot be used multiple times\n\n" ++ usage)

private def usageFor (s : Switch) : String :=
  "Usage: executable " ++ s.label ++ " [INPUT]..."

-- The non-administrative switches and INPUT form one usage group. This
-- group is shown by the excess-value diagnostic once an argument has matched.
private def userSwitch (s : Switch) : Bool :=
  match s.action with
  | .help | .version => false
  | _ => true

private def groupLabel : String :=
  "<" ++ String.intercalate "|" ("INPUT" :: (switches.filter userSwitch).map Switch.label) ++ ">"

private def excess (s : Switch) (value : String) (hasPrior : Bool) : CliResult :=
  let line := if !hasPrior then usageFor s
    else "Usage: executable " ++ (if userSwitch s then "" else s.label ++ " ") ++ groupLabel
  cliError ("unexpected value '" ++ value ++ "' for '" ++ s.label ++
    "' found; no more were expected\n\n" ++ line)

-- Match characters within the Jaro window. Keep the comparison as a ratio of
-- naturals: the threshold and the ranking require no floating-point rounding.
private def markHit (c : Char) (lo hi : Nat) : List (Char × Bool) → Option (List (Char × Bool))
  | [] => none
  | (x, used) :: xs =>
    if hi == 0 then none
    else if lo == 0 && !used && c == x then some ((x, true) :: xs)
    else (markHit c (lo - 1) (hi - 1) xs).map (fun ys => (x, used) :: ys)

private def matchesInOrder (radius i : Nat) (ys : List (Char × Bool)) (rev : List Char) :
    List Char → List Char × List Char
  | [] => (rev.reverse, (ys.filter (·.2)).map Prod.fst)
  | c :: cs =>
    match markHit c (i - radius) (i + radius + 1) ys with
    | none => matchesInOrder radius (i + 1) ys rev cs
    | some ys' => matchesInOrder radius (i + 1) ys' (c :: rev) cs

private def similarity (a b : List Char) : Nat × Nat :=
  let na := a.length
  let nb := b.length
  let n := max na nb
  if min na nb == 0 || 10 * min na nb ≤ n then (0, 1) else
    let (xs, ys) := matchesInOrder (n / 2 - 1) 0 (b.map (fun c => (c, false))) [] a
    let m := xs.length
    if m == 0 then (0, 1) else
      let t := ((xs.zip ys).filter (fun p => p.1 != p.2)).length / 2
      (m * m * (na + nb) + (m - t) * na * nb, 3 * na * nb * m)

private def similarSwitch (name : String) : Option Switch :=
  let cs := name.toList
  let pick := fun (prior : (Nat × Nat) × Option Switch) (s : Switch) =>
    let (n, d) := similarity cs s.long.toList
    if n * 10 > d * 7 && n * prior.1.2 ≥ prior.1.1 * d then ((n, d), some s)
    else prior
  (switches.foldl pick ((0, 1), none)).2

private def unknown (key : String) (hint : Option Switch) (usageLine : String) : CliResult :=
  let tip := match hint with
    | some d => "  tip: a similar argument exists: '--" ++ d.long ++ "'"
    | none => "  tip: to pass '" ++ key ++ "' as a value, use '-- " ++ key ++ "'"
  cliError ("unexpected argument '" ++ key ++ "' found\n\n" ++ tip ++ "\n\n" ++ usageLine)

private def unknownShort (c : Char) : CliResult :=
  unknown ("-" ++ String.ofList [c]) none usage

private inductive Token where
  | stopOptions
  | long (name : String) (attached : Option String)
  | short (first : Char) (rest : List Char)
  | operand

private def classify (arg : String) : Token :=
  if !arg.startsWith "-" then .operand else
    match arg.toList with
    | ['-', '-'] => .stopOptions
    | '-' :: '-' :: cs =>
      let name := cs.takeWhile (fun c => c != '=')
      let value := match cs.drop name.length with
        | [] => none
        | _ :: vs => some (String.ofList vs)
      .long (String.ofList name) value
    | '-' :: c :: cs => .short c cs
    | _ => .operand

private inductive Phase where
  | options
  | operands
  | waiting (name : String) (v : ValueArg)
  | captured (name : String) (v : ValueArg) (raw : String)
  | input (raw : String)

private structure Scan where
  validate : String → Option String
  cfg : Opts := {}
  -- One entry per distinct matched switch, in reverse order of use.
  seen : List String := []
  phase : Phase := .options

private abbrev Step := Except CliResult Scan

private def remember (name : String) (seen : List String) : List String :=
  if seen.contains name then seen else name :: seen

private def longErrorUsage (s : Scan) (hint : Option Switch) : String :=
  let used := match s.phase with
    | .waiting n _ | .captured n _ _ => remember n s.seen
    | _ => s.seen
  let used := match hint with
    | some d => remember d.long used
    | none => used
  let hasInput := match s.phase with
    | .input _ => true
    | _ => !s.cfg.inputs.isEmpty
  if used.isEmpty && !hasInput then usage else
    let labels := used.reverse.filterMap (fun n => (longSwitch n).map Switch.label)
    let inputLabel := if hasInput then "<INPUT>..." else "[INPUT]..."
    "Usage: executable " ++ String.intercalate " " (labels ++ [inputLabel])

private def unknownLong (s : Scan) (name : String) : CliResult :=
  let hint := similarSwitch name
  unknown ("--" ++ name) hint (longErrorUsage s hint)

private def addInput (s : Scan) (raw : String) : Step :=
  if raw.isEmpty then .error (missing "[INPUT]...") else
    .ok { s with cfg := { s.cfg with inputs := raw :: s.cfg.inputs } }

private def storeValue (s : Scan) (name : String) (v : ValueArg) (raw : String) : Step :=
  if !v.append && s.seen.contains name then .error (multiple (valueLabel name v)) else
    match v.put s.validate s.cfg raw with
    | .ok c => .ok { s with cfg := c, seen := remember name s.seen, phase := .options }
    | .error .missing => .error (missing (valueLabel name v))
    | .error (.invalid why) =>
      .error (cliError ("invalid value '" ++ raw ++ "' for '" ++ valueLabel name v ++ "': " ++ why))

-- A separate argv value is pending until another recognized argument starts
-- or argv ends. In particular an unknown option is diagnosed before trying
-- to convert that value. Attached values are converted in their own token.
private def resolve (s : Scan) : Step :=
  match s.phase with
  | .waiting name v => .error (missing (valueLabel name v))
  | .captured name v raw => storeValue s name v raw
  | .input raw => addInput { s with phase := .options } raw
  | _ => .ok s

private def invoke (prior : Scan) (d : Switch) (attached : Option String) (full : Bool) : Step := do
  let s ← resolve prior
  match d.action, attached with
  | .value v, some raw => storeValue s d.long v raw
  | .value v, none => .ok { s with phase := .waiting d.long v }
  | _, some raw => .error (excess d raw (!s.seen.isEmpty || !s.cfg.inputs.isEmpty))
  | .help, none => .error (.exit 0 (helpText full) "")
  | .version, none => .error (.exit 0 "hck git:0e2b6ba\n" "")
  | .flag put, none =>
    if s.seen.contains d.long then .error (multiple d.label)
    else .ok { s with cfg := put s.cfg, seen := d.long :: s.seen }

private def shortGroup (s : Scan) : List Char → Step
  | [] => .ok s
  | c :: cs =>
    match shortSwitch c with
    | none => .error (unknownShort c)
    | some d =>
      match d.action with
      | .value _ =>
        let attached := match cs with
          | [] => none
          | '=' :: vs => some (String.ofList vs)
          | vs => some (String.ofList vs)
        invoke s d attached false
      | _ => do
        let s' ← invoke s d none false
        shortGroup s' cs

private def route (s : Scan) (arg : String) : Token → Step
  | .operand => do
    let s' ← resolve s
    .ok { s' with phase := .input arg }
  | .stopOptions => do
    let s' ← resolve s
    .ok { s' with phase := .operands }
  | .short c cs => shortGroup s (c :: cs)
  | .long name attached =>
    match longSwitch name with
    | some d => invoke s d attached true
    | none => .error (unknownLong s name)

private def step (s : Scan) (arg : String) : Step :=
  match s.phase with
  | .operands => addInput s arg
  | .waiting name v =>
    let captured : Step := .ok { s with phase := .captured name v arg }
    if v.allowHyphen then captured else
      match classify arg with
      | .operand => captured
      | tok => route s arg tok
  | _ => route s arg (classify arg)

private def scanArgs (s : Scan) : List String → CliResult
  | arg :: tail =>
    match step s arg with
    | .error res => res
    | .ok s' => scanArgs s' tail
  | [] =>
    match resolve s with
    | .error res => res
    | .ok s' =>
      let c := s'.cfg
      .run { c with inputs := c.inputs.reverse, headers := c.headers.reverse,
                    exHeaders := c.exHeaders.reverse }

/-- Parse arguments after argv[0]. For each header selector (-F or -E),
validate its raw value regardless of the literal/regex matching flag. A
validator failure supplies the diagnostic detail verbatim, without a final
newline (e.g. "regex parse error:..." rather than "error: invalid value..."). -/
def parseWith (validate : String → Option String) (args : List String) : CliResult :=
  scanArgs { validate := validate } args

/-- Parse without checking header regex syntax. Field ranges and delimiter
interpretation are left to the caller in both entry points. -/
def parse (args : List String) : CliResult := parseWith (fun _ => none) args

end Hck.Cli
