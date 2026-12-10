import CsView.Types
namespace CsView.Cli

open CsView.Types

private def helpText : String := String.intercalate "\n" [
  "A high performance csv viewer with cjk/emoji support.",
  "",
  "Usage: executable [OPTIONS] [FILE]",
  "",
  "Arguments:",
  "  [FILE]",
  "          File to view",
  "",
  "Options:",
  "  -H, --no-headers",
  "          Specify that the input has no header row",
  "  -n, --number",
  "          Prepend a column of line numbers to the table",
  "  -t, --tsv",
  "          Use '\\t' as delimiter for tsv",
  "  -d, --delimiter <DELIMITER>",
  "          Specify the field delimiter [default: ,]",
  "  -s, --style <STYLE>",
  "          Specify the border style [default: sharp] [possible values: none, ascii, ascii2, sharp,",
  "          rounded, reinforced, markdown, grid]",
  "  -p, --padding <PADDING>",
  "          Specify padding for table cell [default: 1]",
  "  -i, --indent <INDENT>",
  "          Specify global indent for table [default: 0]",
  "      --sniff <LIMIT>",
  "          Limit column widths sniffing to the specified number of rows. Specify \"0\" to cancel limit",
  "          [default: 1000]",
  "      --header-align <HEADER_ALIGN>",
  "          Specify the alignment of the table header [default: center] [possible values: left,",
  "          center, right]",
  "      --body-align <BODY_ALIGN>",
  "          Specify the alignment of the table body [default: left] [possible values: left, center,",
  "          right]",
  "  -P, --disable-pager",
  "          Disable pager",
  "  -h, --help",
  "          Print help",
  "  -V, --version",
  "          Print version",
  ""]

private inductive Flag where
  | noHeaders | number | tsv | disablePager | help | version
  deriving BEq

private inductive Setting where
  | delimiter | style | padding | indent | sniff | headerAlign | bodyAlign
  deriving BEq

private inductive Opt where
  | flag (f : Flag)
  | arg (k : Setting)
  deriving BEq

private def userOpts : List Opt :=
  [.flag .noHeaders, .flag .number, .flag .tsv, .arg .delimiter, .arg .style,
   .arg .padding, .arg .indent, .arg .sniff, .arg .headerAlign, .arg .bodyAlign,
   .flag .disablePager]

private def allOpts : List Opt := userOpts ++ [.flag .help, .flag .version]

private def longName : Opt → String
  | .flag .noHeaders    => "no-headers"
  | .flag .number       => "number"
  | .flag .tsv          => "tsv"
  | .flag .disablePager => "disable-pager"
  | .flag .help         => "help"
  | .flag .version      => "version"
  | .arg .delimiter     => "delimiter"
  | .arg .style         => "style"
  | .arg .padding       => "padding"
  | .arg .indent        => "indent"
  | .arg .sniff         => "sniff"
  | .arg .headerAlign   => "header-align"
  | .arg .bodyAlign     => "body-align"

-- Hidden aliases participate in lookup and suggestions, not in labels or help.
private def longEntries : List (String × Opt) := allOpts.flatMap fun o =>
  if o == .flag .number then [(longName o, o), ("seq", o)] else [(longName o, o)]

private def placeholder : Setting → String
  | .delimiter   => "DELIMITER"
  | .style       => "STYLE"
  | .padding     => "PADDING"
  | .indent      => "INDENT"
  | .sniff       => "LIMIT"
  | .headerAlign => "HEADER_ALIGN"
  | .bodyAlign   => "BODY_ALIGN"

private def label (o : Opt) : String :=
  "--" ++ longName o ++ (match o with
    | .flag _ => ""
    | .arg k  => " <" ++ placeholder k ++ ">")

private def shortOpt : Char → Option Opt
  | 'H' => some (.flag .noHeaders)
  | 'n' => some (.flag .number)
  | 't' => some (.flag .tsv)
  | 'P' => some (.flag .disablePager)
  | 'h' => some (.flag .help)
  | 'V' => some (.flag .version)
  | 'd' => some (.arg .delimiter)
  | 's' => some (.arg .style)
  | 'p' => some (.arg .padding)
  | 'i' => some (.arg .indent)
  | _   => none

private def styles : List (String × Style) :=
  [("none", .none), ("ascii", .ascii), ("ascii2", .ascii2), ("sharp", .sharp),
   ("rounded", .rounded), ("reinforced", .reinforced), ("markdown", .markdown), ("grid", .grid)]

private def alignments : List (String × Align) :=
  [("left", .left), ("center", .center), ("right", .right)]

private def parseNamed {α : Type} (table : List (String × α)) (s : String) : Option α :=
  let low := s.toLower
  (table.find? (fun p => p.1 == low)).map Prod.snd

private def possible : Setting → List String
  | .style => styles.map Prod.fst
  | .headerAlign | .bodyAlign => alignments.map Prod.fst
  | _ => []

private def optionsUsage := "[OPTIONS] [FILE]"
private def groupUsage := "<" ++ String.intercalate "|" ("FILE" :: userOpts.map label) ++ ">"

private def failWith (msg : String) (usage : Option String := none) : CliResult :=
  let u := match usage with
    | none => ""
    | some keys => "\n\nUsage: executable " ++ keys
  .exit "" ("error: " ++ msg ++ u ++ "\n\nFor more information, try '--help'.\n") 2

private def possibilities (k : Setting) : String :=
  match possible k with
  | [] => ""
  | vs => "\n  [possible values: " ++ String.intercalate ", " vs ++ "]"

private def missing (k : Setting) : CliResult :=
  failWith ("a value is required for '" ++ label (.arg k) ++ "' but none was supplied" ++ possibilities k)

private def invalid (k : Setting) (v why : String) : CliResult :=
  failWith ("invalid value '" ++ v ++ "' for '" ++ label (.arg k) ++ "': " ++ why)

-- Match characters in Jaro's window, using each character of the candidate at most once.
private def markFirst (c : Char) (lo hi pos : Nat) :
    List (Char × Bool) → Option (List (Char × Bool))
  | [] => none
  | (d, used) :: ds =>
    if hi < pos then none
    else if lo ≤ pos && c == d && !used then some ((d, true) :: ds)
    else (markFirst c lo hi (pos + 1) ds).map ((d, used) :: ·)

private def matched (w pos : Nat) (marks : List (Char × Bool)) :
    List Char → List Char × List Char
  | [] => ([], marks.filterMap fun (c, used) => if used then some c else none)
  | c :: cs =>
    match markFirst c (pos - w) (pos + w) 0 marks with
    | none => matched w (pos + 1) marks cs
    | some marks' =>
      let (xs, ys) := matched w (pos + 1) marks' cs
      (c :: xs, ys)

-- The reference compares the three-term Jaro score in binary64. In particular,
-- (1 + 1/10 + 1)/3 rounds just above its 0.7 cutoff. If the lengths differ by
-- more than a factor of ten, even matching every character cannot reach it.
private def score (xs : List Char) (nx : Nat) (name : String) : Float := Id.run do
  let ys := name.toList
  let ny := ys.length
  if 10 * min nx ny < max nx ny then return 0.0
  let (a, b) := matched ((max nx ny) / 2 - 1) 0 (ys.map (·, false)) xs
  let m := a.length
  if m == 0 then return 0.0
  let diffs := (a.zip b).foldl (fun n (x, y) => if x == y then n else n + 1) 0
  let cnt := m.toUInt64.toFloat
  return (cnt / nx.toUInt64.toFloat + cnt / ny.toUInt64.toFloat +
          (m - diffs / 2).toUInt64.toFloat / cnt) / 3.0

private def nearest (raw : String) (choices : List String) : Option String :=
  let xs := raw.toList
  let nx := xs.length
  let best := choices.foldl (init := ((0.7, none) : Float × Option String)) fun acc name =>
    let s := score xs nx name
    if s > acc.1 then (s, some name) else acc
  best.2

private def invalidChoice (k : Setting) (v : String) : CliResult :=
  if v.isEmpty then missing k else
    let tip := match nearest v (possible k) with
      | none => ""
      | some s => "\n\n  tip: a similar value exists: '" ++ s ++ "'"
    failWith ("invalid value '" ++ v ++ "' for '" ++ label (.arg k) ++ "'" ++ possibilities k ++ tip)

private def unexpected (flag : String) (usage := optionsUsage) : CliResult :=
  failWith ("unexpected argument '" ++ flag ++ "' found\n\n  tip: to pass '" ++ flag ++
    "' as a value, use '-- " ++ flag ++ "'") usage

-- Help and version are outside the implicit argument group. Its other members
-- collapse to the single group label in clap's context-sensitive usage lines.
private def smartUsage (name : String) (grouped : Bool) : String :=
  if !grouped then "--" ++ name ++ " [FILE]"
  else if name == "help" || name == "version" then "--" ++ name ++ " " ++ groupUsage
  else groupUsage

private def unknownLong (name : String) (grouped : Bool) : CliResult :=
  match nearest name (longEntries.map Prod.fst) with
  | none => unexpected ("--" ++ name) (if grouped then groupUsage else optionsUsage)
  | some best =>
    let usedGroup := grouped || (best != "help" && best != "version")
    failWith ("unexpected argument '--" ++ name ++ "' found\n\n  tip: a similar argument exists: '--" ++
      best ++ "'") (smartUsage best usedGroup)

private def uintLimit : Nat := 18446744073709551615

private def natDigits (n : Nat) : List Char → Except String Nat
  | [] => .ok n
  | c :: cs =>
    if c < '0' || c > '9' then .error "invalid digit found in string"
    else
      let x := n * 10 + (c.toNat - '0'.toNat)
      if x > uintLimit then .error "number too large to fit in target type"
      else natDigits x cs

private def parseNat (v : String) : Except String Nat :=
  match v.toList with
  | [] => .error "cannot parse integer from empty string"
  | ['+'] => .error "invalid digit found in string"
  | '+' :: cs => natDigits 0 cs
  | cs => natDigits 0 cs

private def parseSetting (cfg : Config) (k : Setting) (v : String) : Except CliResult Config :=
  match k with
  | .delimiter =>
    match v.toList with
    | []  => .error (invalid k v "cannot parse char from empty string")
    | [c] => .ok { cfg with delimiter := UInt8.ofNat c.toNat }
    | _   => .error (invalid k v "too many characters in string")
  | .style =>
    match parseNamed styles v with
    | some s => .ok { cfg with style := s }
    | none => .error (invalidChoice k v)
  | .headerAlign | .bodyAlign =>
    match parseNamed alignments v with
    | some a => .ok (if k == .headerAlign then { cfg with headerAlign := a } else { cfg with bodyAlign := a })
    | none => .error (invalidChoice k v)
  | .padding | .indent | .sniff =>
    match parseNat v with
    | .error why => .error (invalid k v why)
    | .ok n => .ok (if k == .padding then { cfg with padding := n }
      else if k == .indent then { cfg with indent := n } else { cfg with sniff := n })

-- A separated value (including a positional file) is buffered until another
-- recognized argument starts or input ends. An attached value is parsed at once.
private inductive Pending where
  | idle
  | expects (key : Setting)
  | raw (key : Setting) (value : String)
  | file (value : String)

private structure Scan where
  cfg : Config := {}
  seenRev : List Opt := []
  pending : Pending := .idle
  literal : Bool := false

private def hasGroup (st : Scan) : Bool :=
  !st.seenRev.isEmpty || st.cfg.file.isSome

private def unknownGroup (st : Scan) : Bool :=
  hasGroup st || (match st.pending with
    | .file _ | .raw _ _ => true
    | _ => false)

private abbrev Step := Except CliResult Scan

private def duplicate (o : Opt) : CliResult :=
  failWith ("the argument '" ++ label o ++ "' cannot be used multiple times") optionsUsage

private def commit (st : Scan) (k : Setting) (v : String) : Step := do
  let o := Opt.arg k
  if st.seenRev.contains o then throw (duplicate o)
  let cfg ← parseSetting st.cfg k v
  return { st with cfg, pending := .idle, seenRev := o :: st.seenRev }

private def resolvePending (st : Scan) : Step :=
  match st.pending with
  | .idle => .ok st
  | .expects k => .error (missing k)
  | .raw k v => commit st k v
  | .file v =>
    if v.isEmpty then .error (failWith "a value is required for '[FILE]' but none was supplied")
    else .ok { st with cfg := { st.cfg with file := some v }, pending := .idle }

private def applyFlag (st : Scan) (f : Flag) : Step := do
  let o := Opt.flag f
  if st.seenRev.contains o then throw (duplicate o)
  let cfg := st.cfg
  let cfg ← match f with
    | .noHeaders => pure { cfg with noHeaders := true }
    | .number => pure { cfg with number := true }
    | .tsv => pure { cfg with delimiter := 9 }
    | .disablePager => pure { cfg with disablePager := true }
    | .help => throw (.exit helpText "" 0)
    | .version => throw (.exit "csview 1.3.4\n" "" 0)
  return { st with cfg, seenRev := o :: st.seenRev }

private def beginOpt (st : Scan) (o : Opt) (v : Option String) : Step := do
  -- A forbidden attached value is a syntax error before any pending argument
  -- is finalized. Only previously committed matches contribute to this usage.
  if let .flag _ := o then
    if let some value := v then
      throw <| failWith
        ("unexpected value '" ++ value ++ "' for '" ++ label o ++ "' found; no more were expected")
        (smartUsage (longName o) (hasGroup st))
  let st ← resolvePending st
  match o with
  | .flag f => applyFlag st f
  | .arg k =>
    match v with
    | some value => commit st k value
    | none => return { st with pending := .expects k }

-- Short switches can be clustered. A value-taking short consumes the entire suffix,
-- stripping exactly one leading '='. With no suffix its value is a separate token.
private def scanShort (st : Scan) : List Char → Step
  | [] => .ok st
  | c :: cs => do
    match shortOpt c with
    | none => throw (unexpected ("-" ++ String.singleton c))
    | some (.flag f) =>
      let next ← beginOpt st (.flag f) none
      scanShort next cs
    | some (.arg k) =>
      let v := match cs with
        | [] => none
        | '=' :: rest => some (String.ofList rest)
        | _ => some (String.ofList cs)
      beginOpt st (.arg k) v

private def scanLong (st : Scan) (cs : List Char) : Step :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match longEntries.find? (fun p => p.1 == name) with
  | none => .error (unknownLong name (unknownGroup st))
  | some (_, o) =>
    let v := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: rest => some (String.ofList rest)
    beginOpt st o v

private def positional (st : Scan) (token : String) : Step := do
  let extra := failWith ("unexpected argument '" ++ token ++ "' found") optionsUsage
  if st.cfg.file.isSome then throw extra
  if let .file _ := st.pending then throw extra
  let st ← resolvePending st
  return { st with pending := .file token }

private def scanToken (st : Scan) (token : String) : Step :=
  if st.literal then positional st token else
    match token.toList with
    | ['-', '-'] =>
      match st.pending with
      | .expects k => .error (missing k)
      | _ => .ok { st with literal := true }
    | '-' :: '-' :: cs => scanLong st cs
    | '-' :: c :: cs => scanShort st (c :: cs)
    | _ =>
      match st.pending with
      | .expects k => .ok { st with pending := .raw k token }
      | _ => positional st token

private def finalConfig (st : Scan) : CliResult := Id.run do
  let t := Opt.flag .tsv
  let d := Opt.arg .delimiter
  if st.seenRev.contains t && st.seenRev.contains d then
    let keys := st.seenRev.reverse
    let (a, b) := if keys.find? (fun o => o == t || o == d) == some t then (t, d) else (d, t)
    let file := if st.cfg.file.isSome then "<FILE>" else "[FILE]"
    let use := String.intercalate " " ((keys.filter (· != b)).map label ++ [file])
    return failWith ("the argument '" ++ label a ++ "' cannot be used with '" ++ label b ++ "'") use
  return .run st.cfg

private def finish (st : Scan) : CliResult :=
  match resolvePending st with
  | .error err => err
  | .ok done => finalConfig done

private def scan (st : Scan) : List String → CliResult
  | [] => finish st
  | tok :: toks =>
    match scanToken st tok with
    | .ok next => scan next toks
    | .error result => result

/-- Parse command-line arguments, excluding the executable name. No file is opened here. -/
def parse (args : List String) : CliResult := scan {} args

end CsView.Cli
