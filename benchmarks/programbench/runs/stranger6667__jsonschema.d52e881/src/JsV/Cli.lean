import JsV.Types
namespace JsV.Cli

structure Options where
  schema : String := ""
  instances : List String := []
  draft : Option Nat := none
  assertFormat : Option Bool := none
  output : String := "text"
  errorsOnly : Bool := false
  connectTimeout : Option String := none
  timeout : Option String := none
  insecure : Bool := false
  cacert : Option String := none
  deriving Inhabited, Repr

structure CliExit where
  code : UInt32
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

private inductive Key where
  | instancePath | draft | assertFormat | noAssertFormat | output | version
  | errorsOnly | connectTimeout | timeout | insecure | cacert | help
  deriving BEq

private structure Spelling where
  long : String
  short : Option Char
  metavar : String
  description : String
  choices : List String := []

private def spelling : Key → Spelling
  | .instancePath => ⟨"instance", some 'i', "<INSTANCES>",
      "A path to a JSON instance (i.e. filename.json) to validate (may be specified multiple times)", []⟩
  | .draft => ⟨"draft", some 'd', "<DRAFT>", "Enforce a specific JSON Schema draft",
      ["4", "6", "7", "2019", "2020"]⟩
  | .assertFormat => ⟨"assert-format", none, "", "Turn ON format validation", []⟩
  | .noAssertFormat => ⟨"no-assert-format", none, "", "Turn OFF format validation", []⟩
  | .output => ⟨"output", none, "<OUTPUT>",
      "Select output style: text (default), flag, list, hierarchical [default: text]",
      ["text", "flag", "list", "hierarchical"]⟩
  | .version => ⟨"version", some 'v', "", "Show program's version number and exit", []⟩
  | .errorsOnly => ⟨"errors-only", none, "", "Only show validation errors", []⟩
  | .connectTimeout => ⟨"connect-timeout", none, "<SECONDS>",
      "Timeout for establishing connections (in seconds)", []⟩
  | .timeout => ⟨"timeout", none, "<SECONDS>", "Total timeout for HTTP requests (in seconds)", []⟩
  | .insecure => ⟨"insecure", some 'k', "", "Skip TLS certificate verification (dangerous!)", []⟩
  | .cacert => ⟨"cacert", none, "<FILE>", "Path to a custom CA certificate file (PEM format)", []⟩
  | .help => ⟨"help", some 'h', "", "Print help", []⟩

private def keys : List Key :=
  [.instancePath, .draft, .assertFormat, .noAssertFormat, .output, .version,
   .errorsOnly, .connectTimeout, .timeout, .insecure, .cacert, .help]

private def display (k : Key) : String :=
  let s := spelling k
  "--" ++ s.long ++ (if s.metavar.isEmpty then "" else " " ++ s.metavar)

private def choiceHint (k : Key) (sep : String) : String :=
  match (spelling k).choices with
  | [] => ""
  | vs => sep ++ "[possible values: " ++ String.intercalate ", " vs ++ "]"

private def helpLabel (k : Key) : String :=
  (match (spelling k).short with
   | none => "      "
   | some c => "  -" ++ String.singleton c ++ ", ") ++ display k

private def genericUsage := "Usage: executable [OPTIONS] [SCHEMA]"

private def helpText : String :=
  let col := keys.foldl (fun n k => max n (helpLabel k).length) 0 + 2
  let lines := keys.map fun k =>
    let label := helpLabel k
    label ++ String.ofList (List.replicate (col - label.length) ' ') ++
      (spelling k).description ++ choiceHint k " " ++ "\n"
  genericUsage ++ "\n\nArguments:\n  [SCHEMA]  The JSON Schema to validate with (i.e. schema.json)\n\nOptions:\n" ++
    String.join lines

private def successfulExit (s : String) : CliExit := { code := 0, stdout := s }

private def diagnostic (s : String) : CliExit :=
  { code := 2, stderr := "error: " ++ s ++ "\n\nFor more information, try '--help'.\n" }

private def missingValue (k : Key) : CliExit :=
  diagnostic ("a value is required for '" ++ display k ++ "' but none was supplied" ++ choiceHint k "\n  ")

-- Match nearby equal characters, then penalize changes of order (Jaro similarity).
-- The score is scaled by 10000, avoiding a platform floating-point dependency.
private def similarity (a b : String) : Nat := Id.run do
  let d := max a.length b.length / 2 - 1
  let mut free := b.toList.zipIdx
  let mut hits : List (Char × Nat) := []
  for (c, i) in a.toList.zipIdx do
    if let some p := free.find? (fun (v,j) => v == c && i ≤ j+d && j ≤ i+d) then
      free := free.erase p
      hits := p :: hits
  let m := hits.length
  if m == 0 then return 0
  let inOrder := hits.mergeSort (fun x y => x.2 ≤ y.2)
  let swapped := (hits.reverse.zip inOrder).countP (fun (x,y) => x.1 != y.1)
  return (10000*m / a.length + 10000*m / b.length + 10000*(2*m-swapped) / (2*m)) / 3

private def similar? {α : Type} (v : String) (xs : List α) (label : α → String) : Option α :=
  let best := xs.foldl (fun (p : Nat × Option α) x =>
    let score := similarity v (label x)
    if score > p.1 then (score, some x) else p) (6998, none)
  best.2

private def invalidChoice (k : Key) (v : String) : CliExit :=
  let tip := match similar? v (spelling k).choices.reverse id with
    | none => ""
    | some good => "\n\n  tip: a similar value exists: '" ++ good ++ "'"
  diagnostic ("invalid value '" ++ v ++ "' for '" ++ display k ++ "'" ++ choiceHint k "\n  " ++ tip)

private def unexpected (arg : String) (asValue : Bool) (suggestion : Option Key := none) : CliExit :=
  let start := "unexpected argument '" ++ arg ++ "' found"
  match suggestion with
  | some k =>
    diagnostic (start ++ "\n\n  tip: a similar argument exists: '--" ++ (spelling k).long ++
      "'\n\nUsage: executable " ++ display k ++ " [SCHEMA]")
  | none =>
    let tip := if asValue then "\n\n  tip: to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'" else ""
    diagnostic (start ++ tip ++ "\n\n" ++ genericUsage)

private def dropSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

-- Validate a floating-point argument without rounding the supplied duration.
private def validSeconds (v : String) : Bool :=
  let cs := dropSign v.toList
  if ["inf", "infinity", "nan"].contains (String.ofList cs).toLower then true else
    let whole := cs.takeWhile Char.isDigit
    let after := cs.dropWhile Char.isDigit
    let (frac, rest) := match after with
      | '.' :: more => (more.takeWhile Char.isDigit, more.dropWhile Char.isDigit)
      | r => ([], r)
    (!whole.isEmpty || !frac.isEmpty) && match rest with
      | [] => true
      | 'e' :: more | 'E' :: more =>
        let exp := dropSign more
        !exp.isEmpty && exp.all Char.isDigit
      | _ => false

-- Compare a syntactically valid decimal duration against the binary64
-- and Duration conversion cutoffs without constructing huge powers of ten.
private def above (v lim : String) : Bool := Id.run do
  let parts := (String.ofList (dropSign v.toList)).toLower.splitOn "e"
  let exp := (((parts[1]?.getD "0").dropPrefix "+").toString.toInt?).getD 0
  let mant := (parts.headD "").splitOn "."
  let ds := (String.join mant).toList.dropWhile (· == '0')
  if ds.isEmpty then return false
  let n := exp + Int.ofNat ds.length - Int.ofNat (mant[1]?.getD "").length
  if n != Int.ofNat lim.length then return n > Int.ofNat lim.length
  return String.ofList ((ds.take lim.length) ++ List.replicate (lim.length - ds.length) '0') ≥ lim

private def overflow (s : String) := above s (toString (2^1024 - 2^970 : Nat))
def tooLong (s : String) := above s (toString (2^64 - 1024 : Nat))

def panicText (whereAt msg : String) : String :=
  "\nthread 'main' (7) panicked at " ++ whereAt ++ ":\n" ++ msg ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

private structure Scan where
  -- Instances are accumulated in reverse and put into argv order at the end.
  opts : Options := {}
  hasSchema : Bool := false
  positionalOnly : Bool := false
  awaiting : Option Key := none
  usedRev : List Key := []

private def recordKey (s : Scan) (k : Key) : List Key :=
  let used := match k with
    | .assertFormat => s.usedRev.erase .noAssertFormat
    | .noAssertFormat => s.usedRev.erase .assertFormat
    | _ => s.usedRev
  if used.contains k then used else k :: used

private def putOption (s : Scan) (k : Key) (v : String) : Except CliExit Scan := do
  if k == .help then throw (successfulExit helpText)
  if k != .instancePath && s.usedRev.contains k then
    throw (diagnostic ("the argument '" ++ display k ++ "' cannot be used multiple times\n\n" ++ genericUsage))
  if v.isEmpty && [.instancePath,.cacert,.draft,.output].contains k then throw (missingValue k)
  let choices := (spelling k).choices
  if !choices.isEmpty && !choices.contains v then throw (invalidChoice k v)
  if (k == .timeout || k == .connectTimeout) && !validSeconds v then
    throw (diagnostic ("invalid value '" ++ v ++ "' for '" ++ display k ++ "': '" ++ v ++ "' is not a valid number"))
  if (k == .timeout || k == .connectTimeout) &&
      ((v.toLower.contains "inf" || v.toLower.contains "nan" || overflow v) || (v.startsWith "-" &&
        ((v.toLower.splitOn "e").headD "").toList.any (fun c => c.isDigit && c != '0'))) then
    throw (diagnostic ("invalid value '" ++ v ++ "' for '" ++ display k ++ "': must be a non-negative finite number"))
  let o := s.opts
  let o' := match k with
    | .instancePath => { o with instances := v :: o.instances }
    | .draft => { o with draft := v.toNat? }
    | .assertFormat => { o with assertFormat := some true }
    | .noAssertFormat => { o with assertFormat := some false }
    | .output => { o with output := v }
    | .errorsOnly => { o with errorsOnly := true }
    | .connectTimeout => { o with connectTimeout := some v }
    | .timeout => { o with timeout := some v }
    | .insecure => { o with insecure := true }
    | .cacert => { o with cacert := some v }
    | .version | .help => o
  return { s with opts := o', awaiting := none, usedRev := recordKey s k }

private def longArg (s : Scan) (cs : List Char) : Except CliExit Scan :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match keys.find? (fun k => (spelling k).long == name) with
  | none =>
    let cand := similar? name keys (fun k => (spelling k).long)
    let e := unexpected ("--" ++ name) true cand
    match cand with
    | some k =>
      let use := if s.usedRev.contains k then s.usedRev.reverse else s.usedRev.reverse ++ [k]
      let opts := String.intercalate " " (use.map display)
      let usage := "Usage: executable " ++ opts ++ (if s.hasSchema then " <SCHEMA>" else " [SCHEMA]")
      .error {e with stderr := e.stderr.replace ("Usage: executable " ++ display k ++ " [SCHEMA]") usage}
    | none =>
      if s.usedRev.isEmpty && !s.hasSchema then .error e else
      let opts := String.intercalate " " (["Usage: executable"] ++ s.usedRev.reverse.map display ++
        [if s.hasSchema then "<SCHEMA>" else "[SCHEMA]"])
      .error {e with stderr := e.stderr.replace genericUsage opts}
  | some k =>
    match cs.dropWhile (· != '=') with
    | [] => if (spelling k).metavar.isEmpty then putOption s k ""
            else .ok { s with awaiting := some k }
    | _ :: vs =>
      let v := String.ofList vs
      if (spelling k).metavar.isEmpty then
        .error (diagnostic ("unexpected value '" ++ v ++ "' for '" ++ display k ++
          "' found; no more were expected\n\nUsage: executable " ++ display k ++ " [SCHEMA]"))
      else putOption s k v

private def shortArgs (s : Scan) : List Char → Except CliExit Scan
  | [] => .ok s
  | c :: cs =>
    match keys.find? (fun k => (spelling k).short == some c) with
    | none => .error (unexpected ("-" ++ String.singleton c) true)
    | some k =>
      if (spelling k).metavar.isEmpty then do
        let s' ← putOption s k ""
        shortArgs s' cs
      else match cs with
        | [] => .ok { s with awaiting := some k }
        | '=' :: vs => putOption s k (String.ofList vs)
        | _ => putOption s k (String.ofList cs)

private def positional (s : Scan) (arg : String) : Except CliExit Scan :=
  if s.hasSchema then .error (unexpected arg false)
  else if arg.isEmpty then .error (diagnostic "a value is required for '[SCHEMA]' but none was supplied")
  else .ok { s with hasSchema := true, opts := { s.opts with schema := arg } }

private def step (s : Scan) (arg : String) : Except CliExit Scan :=
  match s.awaiting with
  | some k =>
    if arg.startsWith "--" && arg != "--" && !(keys.any (fun x => (spelling x).long == (((arg.drop 2).toString.splitOn "=").headD ""))) then longArg s ((arg.drop 2).toString.toList)
    else if let '-'::ch::_ := arg.toList then
      if ch != '-' && !(keys.any (fun x => (spelling x).short == some ch)) then .error (unexpected ("-" ++ String.singleton ch) true)
      else .error (missingValue k)
    else putOption s k arg
  | none =>
    if s.positionalOnly then positional s arg else
      match arg.toList with
      | ['-', '-'] => .ok { s with positionalOnly := true }
      | '-' :: '-' :: cs => longArg s cs
      | '-' :: c :: cs => shortArgs s (c :: cs)
      | _ => positional s arg

private def finish (s : Scan) : Except CliExit Options :=
  match s.awaiting with
  | some k => .error (missingValue k)
  | none =>
    if s.usedRev.contains .version then .error (successfulExit "Version: 0.41.0\n")
    else if !s.hasSchema then
      let usage := String.intercalate " " (["Usage: executable"] ++ s.usedRev.reverse.map display ++ ["<SCHEMA>"])
      .error (diagnostic ("the following required arguments were not provided:\n  <SCHEMA>\n\n" ++ usage))
    else if s.opts.timeout.any tooLong || s.opts.connectTimeout.any tooLong then
      .error {code := 101, stderr := panicText "/rustc/ded5c06cf21d2b93bffd5d884aa6e96934ee4234/library/core/src/time.rs:966:23" "cannot convert float seconds to Duration: value is either too big or NaN"}
    else .ok { s.opts with instances := s.opts.instances.reverse }

-- argv starts after the executable name. Only the caller opens the schema or instances.
def parseArgs (args : List String) : Except CliExit Options := do
  finish (← args.foldlM step {})

private def csi (s : String) := String.singleton (Char.ofNat 27) ++ "[" ++ s ++ "m"
private def styled (mode s : String) := csi mode ++ s ++ csi "0"
private def heading (s : String) := csi "1" ++ styled "4" s

private def styledArg (w : String) :=
  if w == "executable" then styled "1" w else
  if w.startsWith "-" then
    if w.endsWith "," then styled "1" ((w.dropEnd 1).toString) ++ "," else styled "1" w
  else w
private def quotedStyles (s : String) (style : Nat → String) : String :=
  String.intercalate "'" (((s.splitOn "'").zipIdx).map fun (w,i) =>
    let m := style i
    if i%2 == 1 && !m.isEmpty then styled m w else w)
private def styledLine (s : String) :=
  if s.startsWith "error:" then
    (quotedStyles s (fun i => if i == 1 then "33" else if i == 3 then "1" else "")).replace "error:" (csi "1" ++ styled "31" "error:")
  else if s.startsWith "  tip:" then
    (quotedStyles s (fun i => if s.contains "to pass" && i == 1 then "33" else "32")).replace "tip:" (styled "32" "tip:")
  else if s.startsWith "  [possible values: " then
    let opts := (((s.drop 20).toString.dropEnd 1).toString.splitOn ", ")
    "  [possible values: " ++ String.intercalate ", " (opts.map (styled "32")) ++ "]"
  else if s.startsWith "Usage: " then
    heading "Usage:" ++ " " ++ String.intercalate " " ((((s.drop 7).toString).splitOn " ").map styledArg)
  else if s == "Options:" || s == "Arguments:" then heading s
  else if s == "  <SCHEMA>" then "  " ++ styled "32" "<SCHEMA>"
  else if s.startsWith "  " then String.intercalate " " ((s.splitOn " ").map styledArg)
  else if s.startsWith "For more information" then s.replace "--help" (styled "1" "--help")
  else s
def colorize (s : String) := String.intercalate "\n" ((s.splitOn "\n").map styledLine)

end JsV.Cli
