import I3Style.Types
namespace I3Style.Cli

open I3Style.Types

private def generalUsage (prog : String) := prog ++ " [FLAGS] [OPTIONS] [theme]"
private def versionLine := "i3-style 1.0"

private def helpText (prog : String) := String.intercalate "\n" [
  versionLine,
  "Make your i3 config a bit more stylish",
  "",
  "USAGE:",
  "    " ++ generalUsage prog,
  "",
  "FLAGS:",
  "    -h, --help        Prints help information",
  "    -l, --list-all    Print a list of all available themes",
  "    -r, --reload      Apply the theme by reloading the config",
  "    -s, --save        Set the output file to the path of the input file",
  "    -V, --version     Prints version information",
  "",
  "OPTIONS:",
  "    -c, --config <file>      The config file the theme should be applied to. Defaults to the default i3 location.",
  "    -o, --output <file>      Apply the theme, attempt to validate the result, and write it to <file>",
  "    -t, --to-theme <file>    Prints an i3-style theme based on the given config suitable for sharing with others",
  "                             [default: ]",
  "",
  "ARGS:",
  "    <theme>    The theme to use",
  ""
]

private inductive Key where
  | config | help | listAll | output | reload | save | toTheme | version
  deriving BEq

private def keys : List Key :=
  [.config, .help, .listAll, .output, .reload, .save, .toTheme, .version]

private def Key.name : Key → String
  | .config => "config"
  | .help => "help"
  | .listAll => "list-all"
  | .output => "output"
  | .reload => "reload"
  | .save => "save"
  | .toTheme => "to-theme"
  | .version => "version"

private def shortKey : Char → Option Key
  | 'c' => some .config
  | 'h' => some .help
  | 'l' => some .listAll
  | 'o' => some .output
  | 'r' => some .reload
  | 's' => some .save
  | 't' => some .toTheme
  | 'V' => some .version
  | _   => none

private def Key.takesValue : Key → Bool
  | .config | .output | .toTheme => true
  | _ => false

private def Key.label (k : Key) : String :=
  "--" ++ k.name ++ (if k.takesValue then " <file>" else "")

-- Numerator and denominator avoid rounding at the strict suggestion threshold.
private def similarity (a b : List Char) : Nat × Nat := Id.run do
  let na := a.length
  let nb := b.length
  let radius := max na nb / 2 - 1
  let slots := b.zipIdx
  let mut matched : List (Char × Nat) := []
  let mut backwards := 0
  for (c, i) in a.zipIdx do
    let hit := slots.find? fun (d, j) =>
      c == d && i <= j + radius && j <= i + radius && !(matched.any (fun p => p.2 == j))
    if let some slot := hit then
      if let some prev := matched.head? then
        if slot.2 < prev.2 then backwards := backwards + 1
      matched := slot :: matched
  let n := matched.length
  if n == 0 then return (0, 1)
  let num := n * n * (na + nb) + na * nb * (n - backwards)
  let den := 3 * n * na * nb
  let common := (((a.zip b).take 4).takeWhile (fun (c, d) => c == d)).length
  return (10 * num + common * (den - num), 10 * den)

private def suggestion (name : String) : Option Key := Id.run do
  let a := name.toList
  let mut best := none
  let mut bestNum := 4
  let mut bestDen := 5
  for k in keys do
    let (num, den) := similarity a k.name.toList
    if bestNum * den < num * bestDen then
      best := some k
      bestNum := num
      bestDen := den
  return best

private def usage (prog : String) (mentioned : List Key) : String :=
  let labels := (keys.filter mentioned.contains).map Key.label
  if labels.isEmpty then generalUsage prog else String.intercalate " " (prog :: labels)

private def failure (prog : String) (mentioned : List Key) (message : String) : ParseResult :=
  .stop 1 "" ("error: " ++ message ++ "\n\nUSAGE:\n    " ++ usage prog mentioned ++
    "\n\nFor more information try --help\n")

private def unexpected (prog : String) (mentioned : List Key) (arg : String) (hint : Option Key := none) :
    ParseResult :=
  let msg := "Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context"
  match hint with
  | none => failure prog mentioned msg
  | some k => failure prog (k :: mentioned)
      (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++ k.name ++ "\x1b[0m?")

private structure Scan where
  prog : String := "executable"
  opts : Options := {}
  -- Keep occurrence data separate from values: e.g. "-c --save" saw config
  -- but gave it no value. Neither occurrences nor values alone suffice.
  seen : List Key := []
  repeated : List Key := []
  pending : Option Key := none
  positionalOnly : Bool := false

private def Scan.note (s : Scan) (k : Key) : Scan :=
  if s.seen.contains k then
    if s.repeated.contains k then s else { s with repeated := k :: s.repeated }
  else { s with seen := s.seen ++ [k] }

private def Scan.give (s : Scan) (k : Key) (v : String) : Scan :=
  let o := s.opts
  let opts := match k with
    | .config => { o with config := some v }
    | .output => { o with output := some v }
    | .toTheme => { o with toTheme := some v }
    | _ => o
  { s with opts, pending := none }

private abbrev Step := Except ParseResult Scan

private def recognize (s : Scan) (k : Key) (value : Option String) : Step :=
  let s := (s.note k)
  let o := s.opts
  match k with
  | .help => .error (.stop 0 (helpText s.prog) "")
  | .version => .error (.stop 0 (versionLine ++ "\n") "")
  | .listAll => .ok { s with opts := { o with listAll := true }, pending := none }
  | .reload => .ok { s with opts := { o with reload := true }, pending := none }
  | .save => .ok { s with opts := { o with save := true }, pending := none }
  | .config | .output | .toTheme =>
    match value with
    | none => .ok { s with pending := some k }
    | some v => .ok (s.give k v)

private def longArg (s : Scan) (cs : List Char) : Step :=
  let (nameChars, tailChars) := cs.span (fun c => c != '=')
  let name := String.ofList nameChars
  match keys.find? (fun k => k.name == name) with
  | none => .error (unexpected s.prog s.seen ("--" ++ name) (suggestion name))
  | some k =>
    let val := match tailChars with
      | [] => none
      | _ :: rest => some (String.ofList (rest.dropWhile (· == '=')))
    recognize s k val

private def shortArgs (s : Scan) : List Char → Step
  | [] => .ok s
  | c :: rest =>
    match shortKey c with
    | none => .error (unexpected s.prog s.seen ("-" ++ String.singleton c))
    | some k =>
      if k.takesValue then
        let val := match rest with
          | [] => none
          | '=' :: tailChars => some (String.ofList (tailChars.dropWhile (· == '=')))
          | _ => some (String.ofList rest)
        recognize s k val
      else
        match recognize s k none with
        | .error r => .error r
        | .ok next => shortArgs next rest

private def positional (s : Scan) (arg : String) : Step :=
  if s.opts.theme.isSome then .error (unexpected s.prog s.seen arg)
  else .ok { s with opts := { s.opts with theme := some arg } }

private def token (s : Scan) (arg : String) : Step :=
  if s.positionalOnly then positional s arg
  else
    match arg.toList with
    | ['-', '-'] => .ok { s with positionalOnly := true }
    | '-' :: '-' :: cs => longArg s (cs.dropWhile (· == '-'))
    | '-' :: c :: cs => shortArgs s (c :: cs)
    | _ =>
      match s.pending with
      | some k => .ok (s.give k arg)
      | none => positional s arg

private def missing (s : Scan) : Key → Bool
  | .config => s.opts.config.isNone
  | .output => s.opts.output.isNone
  | _ => false

private def missingError (s : Scan) (k : Key) : ParseResult :=
  failure s.prog (.toTheme :: s.seen) ("The argument '" ++ k.label ++ "' requires a value but none was supplied")

private def finish (s : Scan) : ParseResult := Id.run do
  -- Immediate parse errors and explicit help/version have already returned.
  -- Validation (unlike scanning) has the implicit to-theme default in usage.
  if let some k := s.pending then
    if missing s k then return missingError s k
  for k in s.seen do
    if missing s k then return missingError s k
    if s.repeated.contains k then
      return failure s.prog (.toTheme :: s.seen) ("The argument '" ++ k.label ++
        "' was provided more than once, but cannot be used multiple times")
  let o := s.opts
  if s.seen.contains .toTheme && o.toTheme.isNone then return .run { o with toTheme := some "" }
  return .run o

private def scan (s : Scan) : List String → ParseResult
  | [] => finish s
  | arg :: args =>
    match token s arg with
    | .ok next => scan next args
    | .error result => result

/-- Parse the tokens following argv[0]; application actions are left to the caller. -/
def parseNamed (name : String) (args : List String) : ParseResult := scan {prog := name} args

def parse (args : List String) : ParseResult := parseNamed "executable" args

end I3Style.Cli
