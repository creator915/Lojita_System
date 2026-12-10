import Sd.Types
namespace Sd.Cli

open Sd.Types

private def shortHelp : String := String.intercalate "\n" [
  "sd v1.0.0",
  "An intuitive find & replace CLI",
  "",
  "Usage: executable [OPTIONS] <FIND> <REPLACE_WITH> [FILES]...",
  "",
  "Arguments:",
  "  <FIND>          The regexp or string (if using `-F`) to search for",
  "  <REPLACE_WITH>  What to replace each match with. Unless in string mode, you may use captured",
  "                  values like $1, $2, etc",
  "  [FILES]...      The path to file(s). This is optional - sd can also read from STDIN",
  "",
  "Options:",
  "  -p, --preview                   Display changes in a human reviewable format (the specifics of the",
  "                                  format are likely to change in the future)",
  "  -F, --fixed-strings             Treat FIND and REPLACE_WITH args as literal strings",
  "  -n, --max-replacements <LIMIT>  Limit the number of replacements that can occur per file. 0",
  "                                  indicates unlimited replacements [default: 0]",
  "  -f, --flags <FLAGS>             Regex flags. May be combined (like `-f mc`).",
  "  -h, --help                      Print help (see more with '--help')",
  "  -V, --version                   Print version",
  ""]

private def longHelp : String := String.intercalate "\n" [
  "sd v1.0.0",
  "An intuitive find & replace CLI",
  "",
  "Usage: executable [OPTIONS] <FIND> <REPLACE_WITH> [FILES]...",
  "",
  "Arguments:",
  "  <FIND>",
  "          The regexp or string (if using `-F`) to search for",
  "",
  "  <REPLACE_WITH>",
  "          What to replace each match with. Unless in string mode, you may use captured values like",
  "          $1, $2, etc",
  "",
  "  [FILES]...",
  "          The path to file(s). This is optional - sd can also read from STDIN.",
  "          ",
  "          Note: sd modifies files in-place by default. See documentation for examples.",
  "",
  "Options:",
  "  -p, --preview",
  "          Display changes in a human reviewable format (the specifics of the format are likely to",
  "          change in the future)",
  "",
  "  -F, --fixed-strings",
  "          Treat FIND and REPLACE_WITH args as literal strings",
  "",
  "  -n, --max-replacements <LIMIT>",
  "          Limit the number of replacements that can occur per file. 0 indicates unlimited",
  "          replacements",
  "          ",
  "          [default: 0]",
  "",
  "  -f, --flags <FLAGS>",
  "          Regex flags. May be combined (like `-f mc`).",
  "          ",
  "          c - case-sensitive",
  "          ",
  "          e - disable multi-line matching",
  "          ",
  "          i - case-insensitive",
  "          ",
  "          m - multi-line matching",
  "          ",
  "          s - make `.` match newlines",
  "          ",
  "          w - match full words only",
  "",
  "  -h, --help",
  "          Print help (see a summary with '-h')",
  "",
  "  -V, --version",
  "          Print version",
  ""]


private inductive Param where
  | flags | limit
  deriving BEq

private inductive Key where
  | preview | fixed | val (p : Param) | help | version
  deriving BEq

private def keys : List Key :=
  [.preview, .fixed, .val .limit, .val .flags, .help, .version]

private def longName : Key → String
  | .preview => "preview"
  | .fixed => "fixed-strings"
  | .val .limit => "max-replacements"
  | .val .flags => "flags"
  | .help => "help"
  | .version => "version"

private def label (k : Key) : String :=
  "--" ++ longName k ++ (match k with
    | .val .limit => " <LIMIT>"
    | .val .flags => " <FLAGS>"
    | _ => "")

private def shortKey : Char → Option Key
  | 'p' => some .preview
  | 'F' => some .fixed
  | 'n' => some (.val .limit)
  | 'f' => some (.val .flags)
  | 'h' => some .help
  | 'V' => some .version
  | _ => none

private def posUsage : String :=
  " <FIND> <REPLACE_WITH> [FILES]..."

private def fullUsage : String :=
  "Usage: executable [OPTIONS]" ++ posUsage

private def usedUsage (used : List Key) : String :=
  "Usage: executable" ++ String.join (used.map fun k => " " ++ label k) ++ posUsage

private def groupUsage : String :=
  "Usage: executable <--preview|--fixed-strings|--max-replacements <LIMIT>|--flags <FLAGS>|FIND|REPLACE_WITH|FILES>"

private def failWith (msg : String) : ParseCLI :=
  .exit 2 "" ("error: " ++ msg ++ "\n\nFor more information, try '--help'.\n")

private def repeated (k : Key) : ParseCLI :=
  failWith ("the argument '" ++ label k ++ "' cannot be used multiple times\n\n" ++ fullUsage)

private def noValue (p : Param) : ParseCLI :=
  failWith ("a value is required for '" ++ label (.val p) ++ "' but none was supplied")

private def hintUsage (k : Key) (had : Bool) : String :=
  if had then
    if k == .help || k == .version then
      groupUsage.replace "Usage: executable " ("Usage: executable " ++ label k ++ " ")
    else groupUsage
  else usedUsage [k]

private def extraValue (k : Key) (raw : String) (had : Bool) : ParseCLI :=
  failWith ("unexpected value '" ++ raw ++ "' for '" ++ label k ++
    "' found; no more were expected\n\n" ++ hintUsage k had)

-- Windowed matches for long-option typo suggestions. Indices in the (short)
-- candidate spelling are consumed at most once, even for repeated letters.
private def matchChars (candidates : List (Char × Nat)) (radius : Nat) :
    List Char → Nat → List Nat → List Char → List Nat × List Char
  | [], _, used, matched => (used, matched.reverse)
  | c :: cs, i, used, matched =>
    let other := candidates.find? fun (x, j) =>
      x == c && decide (i ≤ j + radius) && decide (j ≤ i + radius) && !(used.contains j)
    match other with
    | none => matchChars candidates radius cs (i + 1) used matched
    | some (_, j) => matchChars candidates radius cs (i + 1) (j :: used) (c :: matched)

-- Jaro-Winkler score as a numerator/denominator, to avoid rounding the cutoff.
private def similarity (a b : List Char) : Nat × Nat :=
  let al := a.length
  let bl := b.length
  let candidates := b.zipIdx
  let radius := max al bl / 2 - 1
  let (used, source) := matchChars candidates radius a 0 [] []
  let m := source.length
  if m == 0 then (0, 1)
  else
    let target := (candidates.filter fun (_, j) => used.contains j).map Prod.fst
    let swaps := ((source.zip target).filter fun (x, y) => x != y).length / 2
    let d := 3 * al * bl * m
    let n := m*m*(al + bl) + al*bl*(m - swaps)
    if 10*n > 7*d then
      let shared := (((a.take 4).zip b).takeWhile fun (x, y) => x == y).length
      (10*n + shared*(d-n), 10*d)
    else (n, d)

private def suggestion (name : String) : Option Key :=
  let a := name.toList
  let consider (best : Option Key × Nat × Nat) (k : Key) :=
    let (n, d) := similarity a (longName k).toList
    if n * 10 > 7 * d && n * best.2.2 >= best.2.1 * d then (some k, n, d) else best
  (keys.foldl consider (none, 7, 10)).1

private def unexpected (arg : String) (similar : Option Key) (had : Bool := false) : ParseCLI :=
  let head := "unexpected argument '" ++ arg ++ "' found\n\n  tip: "
  match similar with
  | none =>
    failWith (head ++ "to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'\n\n" ++ (if had then groupUsage else fullUsage))
  | some k =>
    failWith (head ++ "a similar argument exists: '--" ++ longName k ++ "'\n\n" ++ hintUsage k (had || (k != .version && k != .help)))

private def badDigit := "invalid digit found in string"

-- Bound at each digit rather than building an arbitrary-size integer first.
private def digits (acc : Nat) : List Char → Except String Nat
  | [] => .ok acc
  | c :: cs =>
    if c < '0' || '9' < c then .error badDigit
    else
      let n := 10 * acc + (c.toNat - '0'.toNat)
      if n > 18446744073709551615 then .error "number too large to fit in target type"
      else digits n cs

private def readLimit (s : String) : Except String Nat :=
  match s.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error badDigit
  | '+' :: ds => digits 0 ds
  | ds => digits 0 ds

private inductive Slot where
  | find | replace | files

private structure Scan where
  opts : Options := {}
  slot : Slot := .find
  -- Occurrences are not inferred from values: 0 and "" can be supplied.
  usedRev : List Key := []
  waiting : Option Param := none
  committed : Bool := false
  delayed : Option ParseCLI := none

private def Scan.hasAny (s : Scan) : Bool :=
  !s.usedRev.isEmpty || match s.slot with | .find => false | _ => true

-- A terminal exit, including help/version, short-circuits the scan.
private abbrev Step := Except ParseCLI Scan

private def positional (s : Scan) (a : String) : Scan :=
  let s := {s with committed := s.hasAny}
  match s.slot with
  | .find => {s with opts := {s.opts with find := a}, slot := .replace}
  | .replace => {s with opts := {s.opts with replacement := a}, slot := .files}
  | .files => {s with opts := {s.opts with files := a :: s.opts.files}, delayed :=
      if a.isEmpty then some (failWith "a value is required for '[FILES]...' but none was supplied")
      else s.delayed}

private def complete (s : Scan) : ParseCLI :=
  if let some e := s.delayed then e else
  match s.waiting with
  | some p => noValue p
  | none =>
    match s.slot with
    | .files => .run {s.opts with files := s.opts.files.reverse}
    | slot =>
      let missing := match slot with
        | .find => "  <FIND>\n  <REPLACE_WITH>"
        | _ => "  <REPLACE_WITH>"
      failWith ("the following required arguments were not provided:\n" ++ missing ++
        "\n\n" ++ usedUsage s.usedRev.reverse)

private def setValue (s : Scan) (p : Param) (raw : String) : Step :=
  let k := Key.val p
  let s' := {s with waiting := none, committed := s.waiting.isNone || s.hasAny, usedRev := k :: s.usedRev}
  let bad (e : ParseCLI) : Step := if s.waiting.isSome then .ok {s' with delayed := some e} else .error e
  if s.usedRev.contains k then bad (repeated k)
  else match p with
    | .flags => .ok {s' with opts := {s.opts with flags := raw}}
    | .limit =>
      match readLimit raw with
      | .ok n => .ok {s' with opts := {s.opts with limit := n}}
      | .error why => bad (failWith ("invalid value '" ++ raw ++ "' for '" ++ label k ++ "': " ++ why))

private def startKey (s : Scan) (k : Key) (attached : Option String) (longForm : Bool) : Step :=
  if let some v := attached.filter (fun _ => match k with | .val _ => false | _ => true) then
    .error (extraValue k v s.committed)
  else if let some e := s.delayed then .error e else
  match s.waiting with
  | some p => .error (noValue p)
  | none =>
    match k with
    | .val p =>
      match attached with
      | some v => setValue s p v
      | none => .ok {s with committed := s.hasAny, waiting := some p}
    | _ =>
      if let some v := attached then .error (extraValue k v s.committed)
      else if s.usedRev.contains k then .error (repeated k)
      else
        let s' := {s with committed := true, usedRev := k :: s.usedRev}
        match k with
        | .preview => .ok {s' with opts := {s.opts with preview := true}}
        | .fixed => .ok {s' with opts := {s.opts with fixed := true}}
        | .help => .error (.exit 0 (if longForm then longHelp else shortHelp) "")
        | .version => .error (.exit 0 "sd 1.0.0\n" "")
        | .val p => .error (noValue p)

private def scanShort (s : Scan) : List Char → Step
  | [] => .ok s
  | c :: cs =>
    match shortKey c with
    | none => .error (unexpected ("-" ++ String.singleton c) none)
    | some (.val p) =>
      let attached := match cs with
        | [] => none
        | '=' :: tail => some (String.ofList tail)
        | tail => some (String.ofList tail)
      startKey s (.val p) attached false
    | some k => do
      let s' ← startKey s k none false
      scanShort s' cs

private def scanLong (s : Scan) (cs : List Char) : Step :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match keys.find? (fun k => longName k == name) with
  | none => .error (unexpected ("--" ++ name) (suggestion name) s.hasAny)
  | some k =>
    let attached := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: tail => some (String.ofList tail)
    startKey s k attached true

private def plain (s : Scan) (a : String) : Step :=
  if s.delayed.isSome && s.opts.files.isEmpty then .error (s.delayed.getD (failWith "invalid value")) else
  match s.waiting with
  | some p => setValue s p a
  | none => .ok (positional s a)

private def consume (s : Scan) (a : String) : Step :=
  if a.startsWith "-" then
    match a.toList with
    | '-' :: '-' :: cs => scanLong s cs
    | '-' :: c :: cs => scanShort s (c :: cs)
    | _ => plain s a
  else plain s a

private def scanArgs (s : Scan) : List String → ParseCLI
  | [] => complete s
  | a :: more =>
    if a == "--" then
      match s.waiting with
      | some p => noValue p
      | none => complete (more.foldl positional s)
    else
      match consume s a with
      | .error out => out
      | .ok s' => scanArgs s' more

/-- Parse argv following the executable name. Flags remain uninterpreted here:
    regex-mode validation belongs to the consumer of the parsed options. -/
def parse (args : List String) : Sd.Types.ParseCLI := scanArgs {} args

end Sd.Cli
