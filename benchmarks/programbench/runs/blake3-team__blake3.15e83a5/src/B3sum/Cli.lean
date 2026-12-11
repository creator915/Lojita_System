import LojitaCtx.Posix.Types
import B3sum.Types
namespace B3sum.Cli

open B3sum.Types

private def longHelp : String := String.intercalate "\n" [
  "Usage: executable [OPTIONS] [FILE]...",
  "",
  "Arguments:",
  "  [FILE]...",
  "          Files to hash, or checkfiles to check",
  "          ",
  "          When no file is given, or when - is given, read standard input.",
  "",
  "Options:",
  "      --keyed",
  "          Use the keyed mode, reading the 32-byte key from stdin",
  "",
  "      --derive-key <CONTEXT>",
  "          Use the key derivation mode, with the given context string",
  "          ",
  "          Cannot be used with --keyed.",
  "",
  "  -l, --length <LEN>",
  "          The number of output bytes, before hex encoding",
  "          ",
  "          [default: 32]",
  "",
  "      --seek <SEEK>",
  "          The starting output byte offset, before hex encoding",
  "          ",
  "          [default: 0]",
  "",
  "      --num-threads <NUM>",
  "          The maximum number of threads to use",
  "          ",
  "          By default, this is the number of logical cores. If this flag is omitted, or if its value",
  "          is 0, RAYON_NUM_THREADS is also respected.",
  "",
  "      --no-mmap",
  "          Disable memory mapping",
  "          ",
  "          Currently this also disables multithreading.",
  "",
  "      --no-names",
  "          Omit filenames in the output",
  "",
  "      --raw",
  "          Write raw output bytes to stdout, rather than hex",
  "          ",
  "          --no-names is implied. In this case, only a single input is allowed.",
  "",
  "      --tag",
  "          Output BSD-style checksums: BLAKE3 ([FILE]) = [HASH]",
  "",
  "  -c, --check",
  "          Read BLAKE3 sums from the [FILE]s and check them",
  "",
  "      --quiet",
  "          Skip printing OK for each checked file",
  "          ",
  "          Must be used with --check.",
  "",
  "  -h, --help",
  "          Print help (see a summary with '-h')",
  "",
  "  -V, --version",
  "          Print version",
  ""]

private def shortHelp : String := String.intercalate "\n" [
  "Usage: executable [OPTIONS] [FILE]...",
  "",
  "Arguments:",
  "  [FILE]...  Files to hash, or checkfiles to check",
  "",
  "Options:",
  "      --keyed                 Use the keyed mode, reading the 32-byte key from stdin",
  "      --derive-key <CONTEXT>  Use the key derivation mode, with the given context string",
  "  -l, --length <LEN>          The number of output bytes, before hex encoding [default: 32]",
  "      --seek <SEEK>           The starting output byte offset, before hex encoding [default: 0]",
  "      --num-threads <NUM>     The maximum number of threads to use",
  "      --no-mmap               Disable memory mapping",
  "      --no-names              Omit filenames in the output",
  "      --raw                   Write raw output bytes to stdout, rather than hex",
  "      --tag                   Output BSD-style checksums: BLAKE3 ([FILE]) = [HASH]",
  "  -c, --check                 Read BLAKE3 sums from the [FILE]s and check them",
  "      --quiet                 Skip printing OK for each checked file",
  "  -h, --help                  Print help (see more with '--help')",
  "  -V, --version               Print version",
  ""]

private def versionText : String := "b3sum 1.8.4\n"

private inductive Param where
  | context | length | seek | threads
  deriving BEq

private inductive Opt where
  | keyed | value (p : Param) | noMmap | noNames | raw | tag | check | quiet | help | version
  deriving BEq

private def Opt.longName : Opt → String
  | .keyed => "keyed"
  | .value .context => "derive-key"
  | .value .length => "length"
  | .value .seek => "seek"
  | .value .threads => "num-threads"
  | .noMmap => "no-mmap"
  | .noNames => "no-names"
  | .raw => "raw"
  | .tag => "tag"
  | .check => "check"
  | .quiet => "quiet"
  | .help => "help"
  | .version => "version"

private def Opt.label (k : Opt) : String :=
  "--" ++ k.longName ++ (match k with
    | .value .context => " <CONTEXT>"
    | .value .length => " <LEN>"
    | .value .seek => " <SEEK>"
    | .value .threads => " <NUM>"
    | _ => "")

private def options : List Opt :=
  [.keyed, .value .context, .value .length, .value .seek, .value .threads,
   .noMmap, .noNames, .raw, .tag, .check, .quiet, .help, .version]

private def shortOpt : Char → Option Opt
  | 'h' => some .help
  | 'V' => some .version
  | 'c' => some .check
  | 'l' => some (.value .length)
  | _ => none

-- Both lists are stored in reverse argv order. Presence is independent of
-- the Options fields: for example, an explicit --length 32 conflicts with -c.
private structure Parsed where
  opts : Options := {}
  seen : List Opt := []

private def generalUsage : String := "Usage: executable [OPTIONS] [FILE]..."

private def usage (used : List Opt) (hasFile : Bool) (validated : Bool := true) : String :=
  if used.isEmpty && !hasFile then generalUsage
  else String.intercalate " " (["Usage: executable"] ++ used.map Opt.label ++
        [if hasFile || (validated && used.contains .keyed) then "<FILE>..." else "[FILE]..."])

private def parseError (msg : String) : CliResult :=
  .exit 2 "" ("error: " ++ msg ++ "\n\nFor more information, try '--help'.\n")

private def invalidText : CliResult :=
  parseError ("invalid UTF-8 was detected in one or more arguments\n\n" ++ generalUsage)

private def missingValue (p : Param) : CliResult :=
  parseError ("a value is required for '" ++ (Opt.value p).label ++ "' but none was supplied")

private def duplicate (k : Opt) : CliResult :=
  parseError ("the argument '" ++ k.label ++ "' cannot be used multiple times\n\n" ++ generalUsage)

private def withOpt (s : Parsed) (k : Opt) : List Opt :=
  if s.seen.contains k then s.seen.reverse else s.seen.reverse ++ [k]

private def unexpectedValue (s : Parsed) (k : Opt) (v : String) : CliResult :=
  let context :=
    if s.seen.isEmpty && s.opts.files.isEmpty then usage [k] false false
    else
      let group := "<FILE|--keyed|--derive-key <CONTEXT>|--length <LEN>|--seek <SEEK>|--num-threads <NUM>|--no-mmap|--no-names|--raw|--tag|--check|--quiet>"
      "Usage: executable " ++ (if k == .help || k == .version then k.label ++ " " else "") ++ group
  parseError ("unexpected value '" ++ v ++ "' for '" ++ k.label ++ "' found; no more were expected\n\n" ++ context)

private def unexpected (arg usageText : String) : CliResult :=
  parseError ("unexpected argument '" ++ arg ++ "' found\n\n  tip: to pass '" ++ arg ++
    "' as a value, use '-- " ++ arg ++ "'\n\n" ++ usageText)

-- Jaro similarity, expressed as a fraction. The early bound follows from
-- matches ≤ min n m and avoids a matching pass on arbitrarily long words.
private def similarity (a b : List Char) : Nat × Nat := Id.run do
  let n := a.length
  let m := b.length
  if n == 0 || m == 0 || 10 * min n m ≤ max n m then return (0, 1)
  let win := max n m / 2 - 1
  let target := b.zipIdx
  let mut used : List Nat := []
  let mut matched : List Char := []
  for (ch, i) in a.zipIdx do
    if let some (_, j) := target.find? (fun (c, j) =>
        c == ch && i ≤ j + win && j ≤ i + win && !used.contains j) then
      used := j :: used
      matched := ch :: matched
  let k := matched.length
  if k == 0 then return (0, 1)
  let right := target.filterMap (fun (c, j) => if used.contains j then some c else none)
  let different := ((matched.reverse.zip right).filter (fun (c, d) => c != d)).length
  return (k*k*(n+m) + (k - different/2)*n*m, 3*k*n*m)

private def suggestion (name : String) : Option Opt := Id.run do
  let word := name.toList
  let mut best := (7, 10)
  let mut winner := none
  for k in options do
    let score := similarity word k.longName.toList
    if score.1 * best.2 > best.1 * score.2 then
      best := score
      winner := some k
  return winner

private def unexpectedLong (s : Parsed) (name : String) : CliResult :=
  let arg := "--" ++ name
  let hasFile := !s.opts.files.isEmpty
  match suggestion name with
  | none => unexpected arg (usage s.seen.reverse hasFile false)
  | some k =>
    parseError ("unexpected argument '" ++ arg ++ "' found\n\n  tip: a similar argument exists: '--" ++
      k.longName ++ "'\n\n" ++ usage (withOpt s k) hasFile false)

-- Model an unsigned decimal on the 64-bit target; do not accumulate
-- unbounded bignums just to reject an out-of-range value.
private def decimal (v : String) : Except String Nat := do
  let cs := v.toList
  if cs.isEmpty then throw "cannot parse integer from empty string"
  let digits := match cs with | '+' :: rest => rest | _ => cs
  if digits.isEmpty then throw "invalid digit found in string"
  let mut n := 0
  for c in digits do
    if !c.isDigit then throw "invalid digit found in string"
    n := n * 10 + (c.toNat - '0'.toNat)
    if n > 18446744073709551615 then throw "number too large to fit in target type"
  return n

-- Success either consumes an entire option or starts one valued option that
-- is awaiting its separate argv word. An exit stops scanning immediately.
private abbrev Step := Except CliResult (Parsed × Option Param)

private def record (s : Parsed) (k : Opt) (opts : Options) : Step :=
  if s.seen.contains k then .error (duplicate k)
  else .ok (⟨opts, k :: s.seen⟩, none)

private def takeValue (s : Parsed) (p : Param) (v : String) : Step := do
  if s.seen.contains (.value p) then throw (duplicate (.value p))
  let opts ← match p with
    | .context => pure { s.opts with deriveKey := some v }
    | other => do
      let n ← match decimal v with
        | .ok n => pure n
        | .error why => throw (parseError ("invalid value '" ++ v ++ "' for '" ++
            (Opt.value p).label ++ "': " ++ why))
      match other with
      | .length => pure { s.opts with length := n }
      | .seek => pure { s.opts with seek := n }
      | .threads => pure { s.opts with numThreads := n }
      | .context => pure { s.opts with deriveKey := some v }
  return (⟨opts, .value p :: s.seen⟩, none)

private def takeOpt (s : Parsed) (k : Opt) (attached : Option String) (long : Bool) : Step := do
  if let some v := attached then
    match k with
    | .value p => return ← takeValue s p v
    | _ => throw (unexpectedValue s k v)
  match k with
  | .help => throw (.exit 0 (if long then longHelp else shortHelp) "")
  | .version => throw (.exit 0 versionText "")
  | .value p => return (s, some p)
  | .keyed => record s k { s.opts with keyed := true }
  | .noMmap => record s k { s.opts with noMmap := true }
  | .noNames => record s k { s.opts with noNames := true }
  | .raw => record s k { s.opts with raw := true }
  | .tag => record s k { s.opts with tag := true }
  | .check => record s k { s.opts with check := true }
  | .quiet => record s k { s.opts with quiet := true }

private def badShort (c : Char) : CliResult :=
  unexpected ("-" ++ String.singleton c) generalUsage

private def shorts (s : Parsed) (valid : Bool) : List Char → Step
  | [] => .ok (s, none)
  | c :: cs => do
    let some k := shortOpt c | throw (badShort c)
    match k with
    | .value p =>
      match cs with
      | [] => return (s, some p)
      | '=' :: tail => if valid then takeValue s p (String.ofList tail) else throw invalidText
      | _ => if valid then takeValue s p (String.ofList cs) else throw invalidText
    | _ =>
      let (s', _) ← takeOpt s k none false
      shorts s' valid cs

-- Keep the current positional group or separately supplied option value
-- pending. Option recognition and conversion have distinct error paths.
private inductive Pending where
  | clear
  | param (p : Param) (val : Option Operand)
  | paths (rev : List Operand)

private def visible (s : Parsed) : Pending → Parsed
  | .param p (some _) =>
    if s.seen.contains (.value p) then s else { s with seen := .value p :: s.seen }
  | .paths (_ :: _) => { s with opts := { s.opts with files := Operand.fromText "" :: s.opts.files } }
  | _ => s

private def commit (s : Parsed) : Pending → Except CliResult Parsed
  | .clear => .ok s
  | .param p none => .error (missingValue p)
  | .param p (some v) => if v.validText then (takeValue s p v.text).map Prod.fst else .error invalidText
  | .paths xs =>
    if xs.any (fun x => x.raw.isEmpty) then .error (parseError "a value is required for '[FILE]...' but none was supplied")
    else .ok { s with opts := { s.opts with files := xs ++ s.opts.files } }

private def fromStep : Step → Except CliResult (Parsed × Pending)
  | .ok (s, none) => .ok (s, .clear)
  | .ok (s, some p) => .ok (s, .param p none)
  | .error e => .error e

private def takesValue : Opt → Bool
  | .value _ => true
  | _ => false

private def word (s : Parsed) (pend : Pending) (w : Operand) :
    Except CliResult (Parsed × Pending) := do
  match w.text.toList with
  | '-' :: '-' :: cs =>
    let name := String.ofList (cs.takeWhile (· != '='))
    let some k := options.find? (fun o => o.longName == name) | throw (unexpectedLong (visible s pend) name)
    let attached := match cs.dropWhile (· != '=') with
      | [] => none
      | _ :: tail => some (String.ofList tail)
    if let some v := attached then
      if !takesValue k then throw (unexpectedValue s k v)
      if !w.validText then throw invalidText
    fromStep (takeOpt (← commit s pend) k attached true)
  | '-' :: c :: cs =>
    if (shortOpt c).isNone then throw (badShort c)
    fromStep (shorts (← commit s pend) w.validText (c :: cs))
  | _ =>
    match pend with
    | .paths xs => return (s, .paths (w :: xs))
    | .param p none => return (s, .param p (some w))
    | _ => return (← commit s pend, .paths [w])

private def incompatibleWithCheck : Opt → Bool
  | .keyed | .value .context | .value .length | .noNames | .raw | .tag => true
  | _ => false

private def incompatible : Opt → Opt → Bool
  | .check, k | k, .check => incompatibleWithCheck k
  | .keyed, .value .context | .value .context, .keyed => true
  | _, _ => false

private def clash (used : List Opt) (hasFile : Bool) : Option CliResult := do
  let k ← used.find? (fun k => used.any (incompatible k))
  let others := used.filter (incompatible k)
  let detail := match others with
    | [other] => " '" ++ other.label ++ "'"
    | _ => ":\n" ++ String.intercalate "\n" (others.map (fun o => "  " ++ o.label))
  let kept := used.filter (fun o => !incompatible k o)
  return parseError ("the argument '" ++ k.label ++ "' cannot be used with" ++ detail ++
    "\n\n" ++ usage kept hasFile)

private def finish (s : Parsed) : CliResult := Id.run do
  let opts := s.opts
  let used := s.seen.reverse
  let hasFile := !opts.files.isEmpty
  if let some e := clash used hasFile then return e
  let needFile := opts.keyed && !hasFile
  let needCheck := opts.quiet && !opts.check
  -- A conflicting explicit option excuses a missing required --check.
  -- If validation fails, clap describes the outstanding requirements together.
  if needFile || (needCheck && !used.any incompatibleWithCheck) then
    let missing := (if needCheck then "\n  --check" else "") ++
      (if needFile then "\n  <FILE>..." else "")
    let usg := usage (if needCheck then .check :: used else used) hasFile
    return parseError ("the following required arguments were not provided:" ++ missing ++ "\n\n" ++ usg)
  if opts.raw && opts.files.length > 1 then
    return .exit 1 "" "Error: Only one filename can be provided when using --raw\n"
  return .run { opts with files := opts.files.reverse, noNames := opts.noNames || opts.raw }

private def scan (s : Parsed) (pend : Pending) : List Operand → CliResult
  | [] =>
    match commit s pend with
    | .ok final => finish final
    | .error e => e
  | a :: rest =>
    if a.raw == [45,45] then
      match commit s pend with
      | .error e => e
      | .ok s =>
        match commit s (.paths rest.reverse) with
        | .ok t => finish t
        | .error e => e
    else
      match word s pend a with
      | .ok (s', p) => scan s' p rest
      | .error e => e

/-- Parse argv without argv[0]. Files are kept in argument order; an empty
list means that the runner should read standard input. -/
def parse (args : List String) : CliResult := scan {} .clear (args.map Operand.fromText)

/-- POSIX argv without argv[0]. Filenames preserve non-UTF-8 bytes. -/
def parseOs (args : List LojitaCtx.Posix.Bytes) : CliResult := scan {} .clear (args.map Operand.fromRaw)

end B3sum.Cli
