import Dead.Types
namespace Dead.Cli

open Dead.Types

inductive Action where
  | stop (code : UInt32) (out err : String)
  | run (opts : Dead.Types.Options) (paths excludes : List String)
  deriving Inhabited, Repr

private def usage : String := "Usage: executable [OPTIONS] [FILE_PATHS]..."

private def helpText : String := "\n".intercalate [
  "Find dead code in .nix files",
  "",
  usage,
  "",
  "Arguments:",
  "  [FILE_PATHS]...  .nix files, or directories with .nix files inside [default: .]",
  "",
  "Options:",
  "  -l, --no-lambda-arg                  Don't check lambda parameter arguments",
  "  -L, --no-lambda-pattern-names        Don't check lambda attrset pattern names (don't break nixpkgs callPackage)",
  "  -_, --no-underscore                  Don't check any bindings that start with a _",
  "                                       (Lambda arguments starting with _ are not checked anyway.)",
  "  -W, --warn-used-underscore           Warn if bindings are referenced that start with '_'",
  "  -q, --quiet                          Don't print dead code report",
  "  -e, --edit                           Remove unused code and write to source file",
  "  -h, --hidden                         Recurse into hidden subdirectories and process hidden .*.nix files",
  "      --help                           ",
  "  -f, --fail                           Exit with 1 if unused code has been found",
  "  -o, --output-format <OUTPUT_FORMAT>  Output format to use [default: human-readable] [possible values: human-readable, json]",
  "      --exclude <EXCLUDES>...          Files to exclude from analysis",
  "  -V, --version                        Print version",
  ""
]

private inductive Key where
  | noArg | noPattern | noUnderscore | warnUsed | quiet | edit | hidden | help
  | fail | format | exclude | version
  deriving BEq

private def keys : List Key :=
  [.noArg, .noPattern, .noUnderscore, .warnUsed, .quiet, .edit, .hidden, .help,
   .fail, .format, .exclude, .version]

private def Key.long : Key → String
  | .noArg => "no-lambda-arg"
  | .noPattern => "no-lambda-pattern-names"
  | .noUnderscore => "no-underscore"
  | .warnUsed => "warn-used-underscore"
  | .quiet => "quiet"
  | .edit => "edit"
  | .hidden => "hidden"
  | .help => "help"
  | .fail => "fail"
  | .format => "output-format"
  | .exclude => "exclude"
  | .version => "version"

private def Key.label (key : Key) : String :=
  "--" ++ key.long ++ (match key with
    | .format => " <OUTPUT_FORMAT>"
    | .exclude => " <EXCLUDES>..."
    | _ => "")

private def shortKey : Char → Option Key
  | 'l' => some .noArg
  | 'L' => some .noPattern
  | '_' => some .noUnderscore
  | 'W' => some .warnUsed
  | 'q' => some .quiet
  | 'e' => some .edit
  | 'h' => some .hidden
  | 'f' => some .fail
  | 'o' => some .format
  | 'V' => some .version
  | _ => none

private structure State where
  opts : Dead.Types.Options := {}
  pathsRev : List String := []
  excludesRev : List String := []
  usedRev : List Key := []

private def mark (s : State) (key : Key) : State :=
  if s.usedRev.contains key then s else { s with usedRev := key :: s.usedRev }

private def currentUsage (s : State) : String :=
  if s.pathsRev.isEmpty && s.usedRev.isEmpty then usage
  else
    let opts := s.usedRev.reverse.map fun k => " " ++ k.label
    let pos := if s.pathsRev.isEmpty then " [FILE_PATHS]..." else " <FILE_PATHS>..."
    "Usage: executable" ++ String.join opts ++ pos

private def err (body : String) : Action :=
  .stop 2 "" ("error: " ++ body ++ "\n\nFor more information, try '--help'.\n")

private def possible : String := "\n  [possible values: human-readable, json]"

private def missing (key : Key) : Action :=
  err ("a value is required for '" ++ key.label ++ "' but none was supplied" ++
    (if key == .format then possible else ""))

private def duplicate (key : Key) : Action :=
  err ("the argument '" ++ key.label ++ "' cannot be used multiple times\n\n" ++ usage)

private def unexpectedValue (s : State) (key : Key) (v : String) : Action :=
  err ("unexpected value '" ++ v ++ "' for '" ++ key.label ++
    "' found; no more were expected\n\n" ++ currentUsage (mark s key))

-- Jaro similarity as an exact fraction. Only the tiny candidate string needs
-- a list of available match positions; no edit-distance matrix is needed.
private def similarity (a b : String) : Nat × Nat := Id.run do
  let x := a.toList
  let y := b.toList
  let nx := x.length
  let ny := y.length
  let w := max nx ny / 2 - 1
  let indexed := y.zipIdx
  let mut avail := indexed
  let mut revHits : List Char := []
  for (c, i) in x.zipIdx do
    if let some hit := avail.find? (fun (d, j) => c == d && i ≤ j + w && j ≤ i + w) then
      avail := avail.erase hit
      revHits := c :: revHits
  let m := revHits.length
  if m == 0 then return (0, 1)
  let ys := (indexed.filter fun p => !avail.contains p).map Prod.fst
  let t := ((revHits.reverse.zip ys).filter fun (c, d) => c != d).length / 2
  return (m * m * (nx + ny) + (m - t) * nx * ny, 3 * m * nx * ny)

private def suggestion {α : Type} (name : α → String) (s : String) (choices : List α) :
    Option α := Id.run do
  let mut best := none
  let mut score := (7, 10)
  for candidate in choices do
    let (n, d) := similarity s (name candidate)
    if n * score.2 > score.1 * d then
      score := (n, d)
      best := some candidate
  return best

private def unknownArg (s : State) (arg : String) (hint : Option Key) : Action :=
  let (tip, ctx) := match hint with
    | some k => ("a similar argument exists: '--" ++ k.long ++ "'", mark s k)
    | none => ("to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'", s)
  err ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ currentUsage ctx)

private def invalidFormat (v : String) : Action :=
  if v.isEmpty then missing .format
  else
    let tip := match suggestion id v ["human-readable", "json"] with
      | some closest => "\n\n  tip: a similar value exists: '" ++ closest ++ "'"
      | none => ""
    err ("invalid value '" ++ v ++ "' for '" ++ Key.format.label ++ "'" ++ possible ++ tip)

private abbrev ParseResult (α : Type) := Except Action α

private def flag (s : State) (key : Key) : ParseResult State := do
  if s.usedRev.contains key then throw (duplicate key)
  let o := s.opts
  let opts : Dead.Types.Options ← match key with
    | .noArg => pure { o with noArg := true }
    | .noPattern => pure { o with noPattern := true }
    | .noUnderscore => pure { o with noUnderscore := true }
    | .warnUsed => pure { o with warnUsed := true }
    | .quiet => pure { o with quiet := true }
    | .edit => pure { o with edit := true }
    | .hidden => pure { o with hidden := true }
    | .fail => pure { o with fail := true }
    | .help => throw (.stop 0 helpText "")
    | .version => throw (.stop 0 "deadnix 1.3.1\n" "")
    | .format | .exclude => throw (missing key)
  return { (mark s key) with opts }

private def formatValue (s : State) (v : String) : ParseResult State := do
  if s.usedRev.contains .format then throw (duplicate .format)
  if v != "json" && v != "human-readable" then throw (invalidFormat v)
  return { (mark s .format) with opts := { s.opts with json := v == "json" } }

private def addExclude (s : State) (v : String) : State :=
  { (mark s .exclude) with excludesRev := v :: s.excludesRev }

private inductive Mode where
  | ready | needFormat | needExclude | moreExcludes | literal
  deriving BEq

private abbrev Next := ParseResult (State × Mode)

private def longOption (s : State) (body : String) : Next := do
  -- Split only the first '='; all further '=' characters belong to the value.
  let parts := body.splitOn "="
  let name := parts.headD ""
  let some k := keys.find? (fun k => k.long == name) |
    throw (unknownArg s ("--" ++ name) (suggestion Key.long name keys))
  match parts.tail with
  | [] =>
    match k with
    | .format => return (s, .needFormat)
    | .exclude => return (s, .needExclude)
    | _ => return (← flag s k, .ready)
  | v :: vs =>
    let value := "=".intercalate (v :: vs)
    match k with
    | .format => return (← formatValue s value, .ready)
    | .exclude =>
       if s.usedRev.contains .exclude then throw (duplicate .exclude)
       return (addExclude s value, .ready)
    | _ => throw (unexpectedValue s k value)

private def cluster (s : State) : List Char → Next
  | [] => .ok (s, .ready)
  | c :: cs => do
    let some k := shortKey c | throw (unknownArg {} ("-" ++ String.singleton c) none)
    if k == .format then
      match cs with
      | [] => return (s, .needFormat)
      | '=' :: val => return (← formatValue s (String.ofList val), .ready)
      | _ => return (← formatValue s (String.ofList cs), .ready)
    else
      cluster (← flag s k) cs

private def value (s : State) (mode : Mode) (arg : String) : Next :=
  match mode with
  | .needFormat => do return (← formatValue s arg, .ready)
  | .needExclude => if s.usedRev.contains .exclude then .error (duplicate .exclude) else .ok (addExclude s arg, .moreExcludes)
  | .moreExcludes => .ok (addExclude s arg, .moreExcludes)
  | .ready | .literal => .ok ({ s with pathsRev := arg :: s.pathsRev }, mode)

private def need : Mode → Option Key
  | .needFormat => some .format
  | .needExclude => some .exclude
  | _ => none

private def step (s : State) (mode : Mode) (arg : String) : Next := do
  if mode == .literal || !arg.startsWith "-" || arg == "-" then
    return ← value s mode arg
  if let some k := need mode then throw (missing k)
  match arg.toList with
  | ['-', '-'] => return (s, .literal)
  | '-' :: '-' :: cs => longOption s (String.ofList cs)
  | '-' :: cs => cluster s cs
  | _ => value s mode arg

private def scan (s : State) (mode : Mode) : List String → Action
  | [] =>
    match need mode with
    | some k => missing k
    | none =>
      let paths := if s.pathsRev.isEmpty then ["."] else s.pathsRev.reverse
      .run s.opts paths s.excludesRev.reverse
  | a :: args =>
    match step s mode a with
    | .error action => action
    | .ok (s', mode') => scan s' mode' args

/-- Parse the argument vector without argv[0]. All output, including errors
    and informational early exits, is returned verbatim rather than printed. -/
def parse (args : List String) : Action := scan {} .ready args

end Dead.Cli

