import Bob.Types
namespace Bob.Cli

open Bob.Types

inductive Input where
  | stdin
  | file (path : String)
  | literal (text : String)
  deriving Repr, BEq, Inhabited

structure Batch where
  input : String
  outdir : String
  deriving Repr, BEq, Inhabited

inductive Action where
  | terminal (status : UInt32) (stdout stderr : String)
  | convert (opts : Options) (input : Input) (output : Option String)
  | batch (opts : Options) (build : Batch)
  deriving Repr, Inhabited

private def rootHelp : String :=
  "svgbob 0.7.6\nSvgBobRus is an ascii to svg converter\n\nUSAGE:\n    executable [FLAGS] [OPTIONS] [input] [SUBCOMMAND]\n\nFLAGS:\n    -h, --help       Prints help information\n    -s               parse an inline string\n    -V, --version    Prints version information\n\nOPTIONS:\n        --background <background>        backdrop background will be filled with this color (default: 'white')\n        --fill-color <fill-color>        solid shapes will be filled with this color (default: 'black')\n        --font-family <font-family>      text will be rendered with this font (default: 'arial')\n        --font-size <font-size>          text will be rendered with this font size (default: 14)\n    -o, --output <output>                where to write svg output [default: STDOUT]\n        --scale <scale>                  scale the entire svg (dimensions, font size, stroke width) by this factor\n                                         (default: 1)\n        --stroke-color <stroke-color>    stroke color for all lines (default: 'black')\n        --stroke-width <stroke-width>    stroke width for all lines (default: 2)\n\nARGS:\n    <input>    svgbob text file or inline string to parse [default: STDIN]\n\nSUBCOMMANDS:\n    build    Batch convert files to svg.\n    help     Prints this message or the help of the given subcommand(s)\n"

private def buildHelp : String :=
  "executable-build 0.0.1\nBatch convert files to svg.\n\nUSAGE:\n    executable build [OPTIONS]\n\nFLAGS:\n    -h, --help       Prints help information\n    -V, --version    Prints version information\n\nOPTIONS:\n    -i, --input <input>      set input file pattern like: *.bob or dir/*.bob\n    -o, --outdir <outdir>    set dir of svg files\n"

private def helpHelp : String :=
  "executable-help \nPrints this message or the help of the given subcommand(s)\n\nUSAGE:\n    executable help [subcommand]...\n\nARGS:\n    <subcommand>...    The subcommand whose help message to display\n"

private def inlinePanic : String :=
  "\nthread 'main' (7) panicked at crates/svgbob_cli/src/main.rs:84:38:\ncalled `Option::unwrap()` on a `None` value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private def emptyPatternPanic : String :=
  "\nthread 'main' (7) panicked at crates/svgbob_cli/src/main.rs:195:29:\ncalled `Option::unwrap()` on a `None` value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private def showHelp (build : Bool) : Action :=
  .terminal 0 (if build then buildHelp else rootHelp) ""

private def version (build : Bool) : Action :=
  .terminal 0 (if build then "executable-build 0.0.1\n" else "svgbob 0.7.6\n") ""

private def painted (color : Bool) (sgr value : String) : String :=
  if color then "\x1b[" ++ sgr ++ "m" ++ value ++ "\x1b[0m" else value

private def helpTail (color : Bool) : String :=
  "\n\nFor more information try " ++ painted color "32" "--help" ++ "\n"

private def helpCommand (color : Bool) : List String → Action
  | [] => showHelp false
  | cmd :: more =>
    let err := fun arg => Action.terminal 1 "" (painted color "1;31" "error:" ++
      " The subcommand '" ++ painted color "33" arg ++ "' wasn't recognized\n\n" ++
      painted color "33" "USAGE:" ++ "\n\texecutable help <subcommands>..." ++ helpTail color)
    if cmd != "build" && cmd != "help" then err cmd
    else match more with
      | [] => .terminal 0 (if cmd == "build" then buildHelp else helpHelp) ""
      | x :: _ => err x

-- Used both to limit the option vocabulary and to order the "smart usage"
-- forms. "inline" is the ID of the -s switch, not a long switch.
private def keys (build : Bool) : List String :=
  if build then ["help", "input", "outdir", "version"]
  else ["background", "fill-color", "font-family", "font-size", "help", "inline",
        "output", "scale", "stroke-color", "stroke-width", "version"]

private def spelling : String → String
  | "inline" => "-s"
  | "help" => "--help"
  | "version" => "--version"
  | k => "--" ++ k ++ " <" ++ k ++ ">"

private def usage (build : Bool) (seen : List String) : String :=
  let used := (keys build).filter seen.contains
  if used.isEmpty then
    if build then "executable build [OPTIONS]"
    else "executable [FLAGS] [OPTIONS] [input] [SUBCOMMAND]"
  else
    (if build then "executable build " else "executable ") ++
      String.intercalate " " (used.map spelling)

private def diagnostic (color : Bool) (body : String) (build : Bool) (seen : List String) : Action :=
  .terminal 1 "" (painted color "1;31" "error:" ++ " " ++ body ++ "\n\nUSAGE:\n    " ++
    usage build seen ++ helpTail color)

private def unexpected (color : Bool) (arg : String) (build : Bool) (seen : List String)
    (hint : String := "") : Action :=
  diagnostic color ("Found argument '" ++ painted color "33" arg ++ "' which wasn't expected, or isn't valid in this context" ++ hint)
    build seen

-- Match characters once each in a sliding window. Reversals of successive
-- matched indices count as transpositions in the suggestion score.
private def matchesIn (window : Nat) (i prev m t : Nat) (remaining : List (Char × Nat)) :
    List Char → Nat × Nat
  | [] => (m, t)
  | c :: cs =>
    if remaining.isEmpty then (m, t)
    else
      match remaining.find? (fun (ch, j) => c == ch && j ≤ i + window && i ≤ j + window) with
      | none => matchesIn window (i+1) prev m t remaining cs
      | some p => matchesIn window (i+1) p.2 (m+1) (if p.2 < prev then t+1 else t)
          (remaining.erase p) cs

private def commonStart : List Char → List Char → Nat
  | a :: as, b :: bs => if a == b then commonStart as bs + 1 else 0
  | _, _ => 0

private def similarity (as : List Char) (n : Nat) (b : String) : Float :=
  let bs := b.toList
  let (m, t) := matchesIn (max n bs.length / 2 - 1) 0 0 0 0 bs.zipIdx as
  if m == 0 then 0 else
    let j : Float := (Float.ofNat m / Float.ofNat n + Float.ofNat m / Float.ofNat bs.length +
      Float.ofNat (m - t) / Float.ofNat m) / 3
    j + 0.1 * Float.ofNat (commonStart as bs) * (1 - j)

private def suggest (arg : String) (choices : List String) : Option String :=
  let as := arg.toList
  let n := as.length
  let best := choices.foldl (fun (best : Float × Option String) b =>
    let score := similarity as n b
    if score > 0.8 && score ≥ best.1 then (score, some b) else best) (0.8, none)
  best.2

-- The long-option hint itself stays green even on a pipe.
private def green (v : String) : String := painted true "32" v

private def badLong (color : Bool) (key : String) (build : Bool) (seen tail : List String) : Action :=
  let arg := "--" ++ key
  let names := (keys build).filter (· != "inline")
  if let some k := suggest key names then
    unexpected color arg build (k :: seen) ("\n\tDid you mean " ++ green "--" ++ green k ++ "?")
  else if !build && tail.contains "build" then
    if let some k := suggest key ["input", "outdir"] then
      unexpected color arg build seen ("\n\tDid you mean to put '" ++ green "--" ++ green k ++
        "' after the subcommand '" ++ green "build" ++ "'?")
    else unexpected color arg build seen
  else unexpected color arg build seen

private def badCommand (color : Bool) (arg suggestion : String) (seen : List String) : Action :=
  diagnostic color ("The subcommand '" ++ painted color "33" arg ++ "' wasn't recognized\n\tDid you mean '" ++
    painted color "32" suggestion ++ "'?\n\nIf you believe you received this message in error, try re-running with 'executable " ++
    painted color "32" "--" ++ " " ++ arg ++ "'") false seen

private structure Scan where
  -- Occurrences and values are kept separately: a switch can be encountered
  -- but not receive a value before a later switch or --help.
  seen : List String := []
  values : List (String × String) := []
  waiting : Option String := none
  input : Option String := none
  escaped : Bool := false
  color : Bool := false

private def Scan.get (s : Scan) (key : String) : Option String :=
  (s.values.find? (fun p => p.1 == key)).map Prod.snd

private def Scan.startOpt (s : Scan) (key : String) (value : Option String) : Scan :=
  let s := { s with seen := key :: s.seen }
  match value with
  | none => { s with waiting := some key }
  | some v => { s with waiting := none, values := (key, v) :: s.values }

private def Scan.requirements (s : Scan) (build : Bool) : Option Action := Id.run do
  let err := fun k suffix => diagnostic s.color ("The argument '" ++ painted s.color "33" (spelling k) ++ "'" ++ suffix) build s.seen
  let missing := fun k => err k " requires a value but none was supplied"
  if let some k := s.waiting then
    if (s.get k).isNone then return some (missing k)
  -- With several independently invalid arguments the reference can report any
  -- of them (its order varies between invocations). Use a stable key order.
  for k in keys build do
    if s.seen.contains k then
      if k != "inline" && (s.get k).isNone then return some (missing k)
      if (s.seen.filter (· == k)).length > 1 then
        return some (err k " was provided more than once, but cannot be used multiple times")
  return none

private def rawOptions (s : Scan) : Options :=
  let d : Options := {}
  { background := (s.get "background").getD d.background
    fillColor := (s.get "fill-color").getD d.fillColor
    strokeColor := (s.get "stroke-color").getD d.strokeColor
    fontFamily := (s.get "font-family").getD d.fontFamily
    fontSize := (s.get "font-size").getD d.fontSize
    scale := (s.get "scale").getD d.scale
    strokeWidth := (s.get "stroke-width").getD d.strokeWidth }

private def finishScan (parent : Option Scan) (s : Scan) : Action := Id.run do
  if let some e := s.requirements parent.isSome then return e
  if let some root := parent then
    if let some e := root.requirements false then return e
    -- An omitted pattern and an explicitly empty path aren't equivalent.
    if s.get "input" == some "" then return .terminal 101 "" emptyPatternPanic
    return .batch {} ⟨(s.get "input").getD "", (s.get "outdir").getD ""⟩
  let input := match s.seen.contains "inline", s.input with
    | false, none => some Input.stdin
    | false, some x => some (.file x)
    | true, some x => some (.literal x)
    | true, none => none
  if let some i := input then return .convert (rawOptions s) i (s.get "output")
  return .terminal 101 "" inlinePanic

private def stripEquals (cs : List Char) : String :=
  String.ofList (cs.dropWhile (· == '='))

private def parseShort (build : Bool) (s : Scan) : List Char → Except Action Scan
  | [] => .ok s
  | 'h' :: _ => .error (showHelp build)
  | 'V' :: _ => .error (version build)
  | c :: cs =>
    if c == 's' && !build then
      parseShort build { s with seen := "inline" :: s.seen, waiting := none } cs
    else if c == 'o' || (build && c == 'i') then
      let key := if c == 'i' then "input" else if build then "outdir" else "output"
      .ok (s.startOpt key (if cs.isEmpty then none else some (stripEquals cs)))
    else .error (unexpected s.color ("-" ++ String.singleton c) build s.seen)

private def parseLong (build : Bool) (s : Scan) (chars : List Char)
    (tail : List String) : Except Action Scan :=
  let cs := chars.dropWhile (· == '-')
  let name := String.ofList (cs.takeWhile (· != '='))
  if name == "help" then .error (showHelp build)
  else if name == "version" then .error (version build)
  else if name == "inline" || !(keys build).contains name then
    .error (badLong s.color name build s.seen tail)
  else
    let value := cs.dropWhile (· != '=')
    .ok (s.startOpt name (if value.isEmpty then none else some (stripEquals value)))

private def scan (parent : Option Scan) (s : Scan) : List String → Action
  | [] => finishScan parent s
  | arg :: rest =>
    let build := parent.isSome
    if !s.escaped && arg == "--" then
      scan parent { s with escaped := true } rest
    else if !s.escaped && arg != "-" && arg.startsWith "-" then
      let cs := arg.toList
      let next := if arg.startsWith "--" then parseLong build s cs rest else parseShort build s (cs.drop 1)
      match next with
      | .error e => e
      | .ok s' => scan parent s' rest
    else if !s.escaped && s.waiting.isSome then
      let k := s.waiting.getD ""
      scan parent { s with waiting := none, values := (k, arg) :: s.values } rest
    else if !build && !s.escaped && arg == "help" then helpCommand s.color rest
    else if !build && !s.escaped && arg == "build" then scan (some s) { color := s.color } rest
    else if build then unexpected s.color arg true s.seen
    else match suggest arg ["build", "help"] with
      | some cmd => badCommand s.color arg cmd s.seen
      | none => if s.input.isSome then unexpected s.color arg false s.seen
                else scan parent { s with input := some arg } rest

/-- Syntactic parse, optionally with the diagnostic colors used for a terminal
    (colored stderr; not TERM=dumb). Does not change stdout help text. -/
def parseDeferredWithColor (color : Bool) (args : List String) : Action :=
  scan none { color } args

/-- Parse argv (excluding the program name), but delay numeric conversion.
    Useful for drivers: a failure to read input precedes any numeric error. -/
def parseDeferred (args : List String) : Action := parseDeferredWithColor false args

private def digits (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if !c.isDigit then .error "invalid digit found in string"
    else
      let v := acc * 10 + (c.toNat - '0'.toNat)
      if v > 18446744073709551615 then .error "number too large to fit in target type"
      else digits v cs

private def parseSize (value : String) : Except String Nat :=
  match value.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => digits 0 cs
  | cs => digits 0 cs

private def stripSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def validFloat (value : String) : Bool := Id.run do
  let cs := stripSign value.toList
  if ["nan", "inf", "infinity"].contains (String.ofList cs).toLower then return true
  let headDigits := cs.takeWhile Char.isDigit
  let afterInt := cs.dropWhile Char.isDigit
  let (hasDigit, rest) := match afterInt with
    | '.' :: ds => (!headDigits.isEmpty || (ds.head?.map Char.isDigit).getD false, ds.dropWhile Char.isDigit)
    | ds => (!headDigits.isEmpty, ds)
  if !hasDigit then return false
  match rest with
  | [] => return true
  | 'E' :: es | 'e' :: es =>
    let exp := stripSign es
    return !exp.isEmpty && exp.all Char.isDigit
  | _ => return false

private def checkFloat (key value : String) : Except String Unit :=
  if validFloat value then .ok ()
  else .error ("Illegal value for argument " ++ key ++ ": " ++
    (if value.isEmpty then "cannot parse float from empty string" else "invalid float literal") ++ "\n")

/-- Validate the renderer options after the input has been loaded. Floating
    literals stay verbatim; the integer font size is returned in decimal. -/
def validateOptions (opts : Options) : Except String Options := do
  let size ← (parseSize opts.fontSize).mapError (fun msg => "Illegal value for argument font-size: " ++ msg ++ "\n")
  checkFloat "stroke-width" opts.strokeWidth
  checkFloat "scale" opts.scale
  return { opts with fontSize := toString size }

/-- Pure CLI interface when input I/O ordering is not needed. -/
def parse (args : List String) : Action :=
  match parseDeferred args with
  | .convert opts i o => match validateOptions opts with
    | .ok valid => .convert valid i o
    | .error err => .terminal 1 "" err
  | action => action

end Bob.Cli
