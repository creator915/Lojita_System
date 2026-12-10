import Minimap.Types
import Minimap.Display
namespace Minimap.Cli

open Minimap.Types Minimap.Display

private inductive Page where
  | root | completion | help
  deriving BEq

private def usage : Page → String
  | .root => "Usage: executable [OPTIONS] [FILE] [COMMAND]"
  | .completion => "Usage: executable completion <SHELL>"
  | .help => "Usage: executable help [COMMAND]..."

private def helpText : Page → String
  | .root =>
    "A high performance code minimap generator\n\n" ++ usage .root ++ "\n\n" ++
    "Commands:\n  completion\n          Generate shell completion file\n" ++
    "  help\n          Print this message or the help of the given subcommand(s)\n\n" ++
    "Arguments:\n  [FILE]\n          File to read\n\n" ++
    "Options:\n  -H, --horizontal-scale <HSCALE>\n          Specify horizontal scale factor [default: 1.0]\n" ++
    "  -V, --vertical-scale <VSCALE>\n          Specify vertical scale factor [default: 1.0]\n" ++
    "      --padding <PADDING>\n          Specify padding width\n" ++
    "      --encoding <ENCODING>\n          Specify input encoding [default: utf8-lossy] [possible values: utf8-lossy, utf8]\n" ++
    "      --version\n          Print version\n  -h, --help\n          Print help\n"
  | .completion =>
    "Generate shell completion file\n\n" ++ usage .completion ++ "\n\n" ++
    "Arguments:\n  <SHELL>\n          Target shell name [possible values: bash, elvish, fish, powershell, zsh]\n\n" ++
    "Options:\n  -h, --help\n          Print help\n"
  | .help =>
    "Print this message or the help of the given subcommand(s)\n\n" ++ usage .help ++ "\n\n" ++
    "Arguments:\n  [COMMAND]...\n          Print help for the subcommand(s)\n"

private def diagnostic (s : String) : String :=
  "error: " ++ s ++ "\n\nFor more information, try '--help'.\n"

private inductive Field where
  | horizontal | vertical | padding | encoding
  deriving BEq

private def fieldName : Field → String
  | .horizontal => "--horizontal-scale <HSCALE>"
  | .vertical => "--vertical-scale <VSCALE>"
  | .padding => "--padding <PADDING>"
  | .encoding => "--encoding <ENCODING>"

private def longField : String → Option Field
  | "horizontal-scale" => some .horizontal
  | "vertical-scale" => some .vertical
  | "padding" => some .padding
  | "encoding" => some .encoding
  | _ => none

private def encodings := ["utf8-lossy", "utf8"]
private def shells := ["bash", "elvish", "fish", "powershell", "zsh"]

-- Jaro similarity for typo hints. Pair equal scalars within the match radius;
-- read the matches in each string's order to count transpositions.
private def pairMatches (cand : List (Char × Nat)) (radius i : Nat)
    (used : List (Char × Nat)) : List Char → List (Char × Nat)
  | [] => used.reverse
  | c :: cs =>
    let hit := cand.find? fun p => p.1 == c && p.2 <= i + radius &&
      i <= p.2 + radius && !used.contains p
    pairMatches cand radius (i + 1) (match hit with | some p => p :: used | none => used) cs

private def similarity (query : List Char) (n : Nat) (other : String) : Float :=
  let cs := other.toList
  let k := cs.length
  -- Strict inequality: the 1:10 case can round *above* the cutoff.
  if 10 * min n k < max n k then 0.0
  else
    let chars := cs.zipIdx
    let hits := pairMatches chars (max n k / 2 - 1) 0 [] query
    let m := hits.length
    if m == 0 then 0.0
    else
      let inOrder := chars.filter (fun p => hits.contains p)
      let mismatches := ((hits.zip inOrder).filter (fun p => p.1.1 != p.2.1)).length
      let mf := m.toUInt64.toFloat
      let transposed := (mismatches / 2).toUInt64.toFloat
      (mf / n.toUInt64.toFloat + mf / k.toUInt64.toFloat +
        (mf - transposed) / mf) / 3.0

private def suggest (word : String) (choices : List String) : Option String :=
  let cs := word.toList
  let n := cs.length
  let best := choices.foldl (fun (acc : Float × Option String) candidate =>
    let score := similarity cs n candidate
    if score > 0.7 && score >= acc.1 then (score, some candidate) else acc)
    (0.7, none)
  best.2

private def possible (xs : List String) : String :=
  if xs.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " xs ++ "]"

private def missing (label : String) (values : List String := []) : String :=
  diagnostic ("a value is required for '" ++ label ++ "' but none was supplied" ++ possible values)

private def missingField (f : Field) : String :=
  missing (fieldName f) (if f == .encoding then encodings else [])

private def badChoice (label raw : String) (values : List String) : String :=
  if raw.isEmpty then missing label values
  else
    let msg := "invalid value '" ++ visible raw ++ "' for '" ++ label ++ "'" ++ possible values
    diagnostic (match suggest raw values with
      | none => msg
      | some close => msg ++ "\n\n  tip: a similar value exists: '" ++ close ++ "'")

private def badNumber (f : Field) (raw why : String) : String :=
  diagnostic ("invalid value '" ++ visible raw ++ "' for '" ++ fieldName f ++ "': " ++ why)

private def duplicate (f : Field) : String :=
  diagnostic ("the argument '" ++ fieldName f ++ "' cannot be used multiple times\n\n" ++ usage .root)

private def unexpected (s : String) := "unexpected argument '" ++ visible s ++ "' found"

private def unexpectedWord (p : Page) (s : String) : String :=
  diagnostic (unexpected s ++ "\n\n" ++ usage p)

private def subcommands := ["completion", "help"]

private def extraRootWord (literal : Bool) (s : String) : String :=
  if literal && subcommands.contains s then
    diagnostic (unexpected s ++ "\n\n  tip: subcommand '" ++ s ++
      "' exists; to use it, remove the '--' before it\n\n" ++ usage .root)
  else
    let cs := s.toList
    let n := cs.length
    let scored := subcommands.map (fun name => (name, similarity cs n name))
    let sorted := (scored.filter (fun p => p.2 > 0.7)).mergeSort (fun a b => a.2 <= b.2)
    let names := sorted.map (fun p => "'" ++ p.1 ++ "'")
    match names with
    | [] => unexpectedWord .root s
    | xs =>
      let hint := (if xs.length == 1 then "a similar subcommand exists: "
                   else "some similar subcommands exist: ") ++ String.intercalate ", " xs
      diagnostic ("unrecognized subcommand '" ++ visible s ++ "'\n\n  tip: " ++ hint ++ "\n\n" ++ usage .root)

private def unknownFlag (s ctx : String) : String :=
  diagnostic (unexpected s ++ "\n\n  tip: to pass '" ++ visible s ++ "' as a value, use '-- " ++ visible s ++ "'\n\n" ++ ctx)

private def groupArg :=
  "<FILE|--horizontal-scale <HSCALE>|--vertical-scale <VSCALE>|--padding <PADDING>|--encoding <ENCODING>|--version>"

-- The FILE/options group replaces its individual members in compact usage;
-- help is independent of this group.
private def contextUsage (p : Page) (group : Bool) (focus : Option String) : String :=
  match p with
  | .root =>
    if group then "Usage: executable " ++ (if focus == some "help" then "--help " else "") ++ groupArg
    else match focus with
      | some name => "Usage: executable --" ++ name ++ " [FILE]"
      | none => usage .root
  | .completion =>
    if focus == some "help" then "Usage: executable completion --help <SHELL>" else usage .completion
  | .help => usage .help

private def unknownLong (p : Page) (group : Bool) (s : String) : String :=
  let choices := if p == .root then
      ["horizontal-scale", "vertical-scale", "padding", "encoding", "version", "help"]
    else ["help"]
  match suggest s choices with
  | none => unknownFlag ("--" ++ s) (contextUsage p group none)
  | some name =>
    let ctx := contextUsage p (group || name != "help") (some name)
    diagnostic (unexpected ("--" ++ s) ++ "\n\n  tip: a similar argument exists: '--" ++ name ++ "'\n\n" ++ ctx)

private def extraValue (p : Page) (group : Bool) (name value : String) : Action :=
  .error (diagnostic ("unexpected value '" ++ visible value ++ "' for '--" ++ name ++
    "' found; no more were expected\n\n" ++ contextUsage p group (some name)))

private def helpError (p : Page) (arg : String) : Action :=
  let msg := "unrecognized subcommand '" ++ visible arg ++ "'\n\n" ++ usage p
  .error (if p == .help then "error: " ++ msg ++ "\n" else diagnostic msg)

-- Bounded decimal accumulation keeps both the result and errors independent
-- of the platform's word size. A plus is legal only at the start.
private def digits (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if c < '0' || c > '9' then .error "invalid digit found in string"
    else
      let next := 10 * acc + (c.toNat - '0'.toNat)
      if next > 18446744073709551615 then .error "number too large to fit in target type"
      else digits next cs

private def paddingValue (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => digits 0 cs
  | cs => digits 0 cs

private def assign (parseScale : String → Option Float) (cfg : Config)
    (f : Field) (raw : String) : Except String Config :=
  match f with
  | .horizontal | .vertical =>
    match parseScale raw with
    | some x => .ok (if f == .horizontal then { cfg with hScale := x } else { cfg with vScale := x })
    | none => .error (badNumber f raw (if raw.isEmpty then "cannot parse float from empty string" else "invalid float literal"))
  | .padding =>
    match paddingValue raw with
    | .ok n => .ok { cfg with padding := n }
    | .error why => .error (badNumber f raw why)
  | .encoding =>
    match raw.toLower with
    | "utf8" => .ok { cfg with strictUtf8 := true }
    | "utf8-lossy" => .ok { cfg with strictUtf8 := false }
    | _ => .error (badChoice (fieldName f) raw encodings)

private inductive Token where
  | word | delimiter
  | long (name : String) (value : Option String)
  | short (key : Char) (tail : List Char)

private def lex (literal : Bool) (s : String) : Token :=
  if literal then .word else
    match s.toList with
    | ['-', '-'] => .delimiter
    | '-' :: '-' :: cs =>
      let (k, tail) := cs.span (· != '=')
      .long (String.ofList k) (match tail with | [] => none | _ :: v => some (String.ofList v))
    | '-' :: c :: cs => .short c cs
    | _ => .word

private def attached : List Char → Option String
  | [] => none
  | '=' :: cs => some (String.ofList cs)
  | cs => some (String.ofList cs)

-- A separate value, including FILE, remains raw until the next accepted
-- argument or end of input. Attached option values commit in their own step.
private inductive Pending where
  | idle
  | field (k : Field) (raw : Option String)
  | file (name : String)

private structure Root where
  cfg : Config := {}
  seen : List Field := []
  pending : Pending := .idle
  literal : Bool := false

private def committed (r : Root) := r.cfg.file.isSome || !r.seen.isEmpty

private def pendingValue : Pending → Bool
  | .file _ | .field _ (some _) => true
  | _ => false

private def fileTaken (r : Root) := r.cfg.file.isSome || (match r.pending with
  | .file _ => true | _ => false)

private def commit (parseScale : String → Option Float) (r : Root) : Except String Root :=
  match r.pending with
  | .idle => .ok r
  | .file "" => .error (missing "[FILE]")
  | .file s => .ok { r with cfg := { r.cfg with file := some s }, pending := .idle }
  | .field k none => .error (missingField k)
  | .field k (some raw) =>
    if r.seen.contains k then .error (duplicate k)
    else do
      let cfg ← assign parseScale r.cfg k raw
      return { r with cfg := cfg, seen := k :: r.seen, pending := .idle }

private inductive State where
  | root (r : Root)
  | completion (parent : Root) (shell : Option String) (literal : Bool)
  | topic (p : Page)

private inductive Step where
  | next (st : State)
  | stop (a : Action)

private def afterCommit {α : Type} (result : Except String α) (next : α → Step) : Step :=
  match result with
  | .error msg => .stop (.error msg)
  | .ok x => next x

private def startField (parseScale : String → Option Float) (r : Root) (k : Field)
    (val : Option String) : Step :=
  afterCommit (commit parseScale r) fun prior =>
    let r' := { prior with pending := .field k val }
    if val.isSome then afterCommit (commit parseScale r') (fun st => .next (.root st))
    else .next (.root r')

private def rootSwitch (parseScale : String → Option Float) (r : Root)
    (name body : String) : Option String → Step
  | none => afterCommit (commit parseScale r) (fun _ => .stop (.output body))
  | some v => .stop (extraValue .root (committed r) name v)

private def rootWord (parseScale : String → Option Float) (r : Root) (s : String) : Step :=
  match r.pending with
  | .field k none =>
    if !r.literal then .next (.root { r with pending := .field k (some s) })
    else if fileTaken r then .stop (.error (extraRootWord true s))
    else .stop (.error (missingField k))
  | _ =>
    if !r.literal && s == "completion" then .next (.completion r none false)
    else if !r.literal && s == "help" then .next (.topic .root)
    else if fileTaken r then .stop (.error (extraRootWord r.literal s))
    else afterCommit (commit parseScale r) (fun prior =>
      .next (.root { prior with pending := .file s }))

private def rootStep (parseScale : String → Option Float) (r : Root) (s : String) : Step :=
  match lex r.literal s with
  | .word => rootWord parseScale r s
  | .delimiter => .next (.root { r with literal := true })
  | .long "help" val => rootSwitch parseScale r "help" (helpText .root) val
  | .long "version" val => rootSwitch parseScale r "version" "code-minimap 0.6.8\n" val
  | .long name val =>
    match longField name with
    | some k => startField parseScale r k val
    | none => .stop (.error (unknownLong .root (committed r || pendingValue r.pending) name))
  | .short 'h' _ => rootSwitch parseScale r "help" (helpText .root) none
  | .short 'H' tail => startField parseScale r .horizontal (attached tail)
  | .short 'V' tail => startField parseScale r .vertical (attached tail)
  | .short c _ => .stop (.error (unknownFlag ("-" ++ String.singleton c) (usage .root)))

private def checkShell (shell : Option String) : Except String Unit :=
  match shell with
  | none => .ok ()
  | some s => if shells.contains s then .ok () else .error (badChoice "<SHELL>" s shells)

private def completionStep (parent : Root) (shell : Option String) (literal : Bool) (s : String) : Step :=
  match lex literal s with
  | .delimiter => .next (.completion parent shell true)
  | .word =>
    if shell.isSome then .stop (.error (unexpectedWord .completion s))
    else .next (.completion parent (some s) literal)
  | .short 'h' _ | .long "help" none =>
    afterCommit (checkShell shell) (fun _ => .stop (.output (helpText .completion)))
  | .long "help" (some v) => .stop (extraValue .completion false "help" v)
  | .long name _ => .stop (.error (unknownLong .completion false name))
  | .short c _ => .stop (.error (unknownFlag ("-" ++ String.singleton c) (usage .completion)))

private def step (parseScale : String → Option Float) (st : State) (s : String) : Step :=
  match st with
  | .root r => rootStep parseScale r s
  | .completion parent shell literal => completionStep parent shell literal s
  | .topic .root =>
    match s with
    | "help" => .next (.topic .help)
    | "completion" => .next (.topic .completion)
    | _ => .stop (helpError .root s)
  | .topic p => .stop (helpError p s)

private def finish (parseScale : String → Option Float) : State → Action
  | .root r =>
    match commit parseScale r with
    | .ok st => .render st.cfg
    | .error msg => .error msg
  | .completion parent (some shell) _ =>
    match checkShell (some shell) with
    | .error msg => .error msg
    | .ok _ =>
      match commit parseScale parent with
      | .error msg => .error msg
      | .ok _ => .completion shell
  | .completion _ none _ => .error (diagnostic
      ("the following required arguments were not provided:\n  <SHELL>\n\n" ++ usage .completion))
  | .topic p => .output (helpText p)

private def run (parseScale : String → Option Float) (st : State) : List String → Action
  | [] => finish parseScale st
  | s :: rest =>
    match step parseScale st s with
    | .stop a => a
    | .next st' => run parseScale st' rest

/-- Parse the argument vector after the executable name. No IO or shell expansion. -/
def parse (parseScale : String → Option Float) (args : List String) : Minimap.Types.Action :=
  run parseScale (.root {}) args

end Minimap.Cli
