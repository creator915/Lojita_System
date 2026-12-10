import Rip.Types
namespace Rip.Cli

open Rip.Types (Opts)

private inductive Key where
  | install | strict | only | pattern | help | version
  deriving BEq

private def keys : List Key := [.install, .strict, .only, .pattern, .help, .version]

private def Key.name : Key → String
  | .install => "install-pre-commit"
  | .strict => "strict-ignore"
  | .only => "only-matching"
  | .pattern => "additional-pattern"
  | .help => "help"
  | .version => "version"

private def Key.long (k : Key) := "--" ++ k.name

private def Key.label (k : Key) :=
  if k == .pattern then k.long ++ " <ADDITIONAL_PATTERNS>" else k.long

private def Key.desc (verbose : Bool) : Key → String
  | .install => "Install `ripsecrets` as a pre-commit hook automatically in git directory provided"
  | .strict => "If you pass a path as an argument that's ignored by .secretsignore it will be scanned by default. --strict-ignore will override this behavior and not search the paths passed as arguments that are excluded by the .secretsignore file. This is useful when invoking secrets as a pre-commit"
  | .only => "Print only the matched (non-empty) parts of a matching line, with each such part on a separate output line"
  | .pattern => "Additional regex patterns used to find secrets. If there is a matching group in the regex the matched group will be tested for randomness before being reported as a secret"
  | .help => if verbose then "Print help (see a summary with '-h')" else "Print help (see more with '--help')"
  | .version => "Print version"

private def pathsLabel := "[Source files]..."
private def standardUsage := "[OPTIONS] " ++ pathsLabel
private def groupUsage :=
  "<" ++ String.intercalate "|" ([Key.install, .strict, .only, .pattern].map Key.label ++ ["Source files"]) ++ ">"
private def usageLine (syntaxText : String) := "Usage: executable " ++ syntaxText

private def helpText (verbose : Bool) : String :=
  let about := if verbose then
    "ripsecrets searches files and directories recursively for secret API keys.\nIt's primarily designed to be used as a pre-commit to prevent committing\nsecrets into version control."
    else "A command-line tool to prevent committing secret keys into your source code"
  let rows := keys.map fun k =>
    let indent := match k with
      | .help => "  -h, "
      | .version => "  -V, "
      | _ => "      "
    indent ++ k.label ++ "\n          " ++ Key.desc verbose k
  about ++ "\n\n" ++ usageLine standardUsage ++ "\n\nArguments:\n  " ++ pathsLabel ++
    (if verbose then "\n          " else "  ") ++ "Source files. Can be files or directories. Defaults to '.'" ++
    "\n\nOptions:\n" ++ String.intercalate (if verbose then "\n\n" else "\n") rows ++ "\n"

private def versionText := "ripsecrets 0.1.11\n"

-- Suggestions use matching characters within a sliding window. Match each slot
-- in the candidate at most once; comparing their two orders counts transpositions.
private def markMatch (c : Char) (lo hi pos : Nat) : List (Char × Bool) → Option (List (Char × Bool))
  | [] => none
  | p :: ps =>
    if hi < pos then none
    else if lo ≤ pos && !p.2 && p.1 == c then some ((p.1, true) :: ps)
    else (markMatch c lo hi (pos + 1) ps).map (p :: ·)

private def matchChars (radius i : Nat) (slots : List (Char × Bool)) (rev : List Char) :
    List Char → List Char × List Char
  | [] => (rev.reverse, (slots.filter Prod.snd).map Prod.fst)
  | c :: cs =>
    match markMatch c (i-radius) (i+radius) 0 slots with
    | none => matchChars radius (i+1) slots rev cs
    | some slots' => matchChars radius (i+1) slots' (c :: rev) cs

-- Jaro score as a fraction (no floating point needed). The length guard is
-- an upper bound: if a > 10*b then even b in-order matches cannot score 0.7.
private def similarity (word : List Char) (a : Nat) (candidate : String) : Nat × Nat :=
  let letters := candidate.toList
  let b := letters.length
  if a > 10*b then (0,1) else
    let (xs,ys) := matchChars (max a b / 2 - 1) 0 (letters.map (·, false)) [] word
    let m := xs.length
    if m == 0 then (0,1) else
      let t := ((xs.zip ys).filter fun p => p.1 != p.2).length / 2
      (m*m*(a+b) + (m-t)*a*b, 3*m*a*b)

private def suggest (name : String) : Option Key :=
  let cs := name.toList
  let len := cs.length
  let (_, choice) := keys.foldl (init := ((7,10), (none : Option Key))) fun (best, winner) k =>
    let sc := similarity cs len k.name
    if best.1 * sc.2 ≤ sc.1 * best.2 then (sc, some k) else (best, winner)
  choice

private abbrev ExitInfo := UInt32 × String × String

private def failure (msg : String) (usage : Option String := none) : ExitInfo :=
  let mid := match usage with
    | none => ""
    | some u => "\n\n" ++ usageLine u
  (2, "", "error: " ++ msg ++ mid ++ "\n\nFor more information, try '--help'.\n")

private def missingValue := failure ("a value is required for '" ++ Key.pattern.label ++ "' but none was supplied")

private def duplicate (k : Key) :=
  failure ("the argument '" ++ k.long ++ "' cannot be used multiple times") (some standardUsage)

private def contextUsage (hasGroup : Bool) (key : Option Key) (isSuggestion : Bool) : String :=
  match key with
  | none => if hasGroup then groupUsage else standardUsage
  | some k =>
    if k == .help || k == .version then k.long ++ " " ++ (if hasGroup then groupUsage else pathsLabel)
    else if hasGroup || isSuggestion then groupUsage
    else k.label ++ " " ++ pathsLabel

private def unexpectedValue (hasGroup : Bool) (k : Key) (v : String) :=
  failure ("unexpected value '" ++ v ++ "' for '" ++ k.long ++ "' found; no more were expected")
    (some (contextUsage hasGroup (some k) false))

private def unknownArg (arg : String) (key : Option Key) (hasGroup : Bool) :=
  let tip := match key with
    | none => "to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'"
    | some k => "a similar argument exists: '" ++ k.long ++ "'"
  failure ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip)
    (some (contextUsage hasGroup key true))

private def splitLong (rev : List Char) : List Char → String × Option String
  | [] => (String.ofList rev.reverse, none)
  | '=' :: tail => (String.ofList rev.reverse, some (String.ofList tail))
  | c :: tail => splitLong (c :: rev) tail

private structure Scan where
  -- Paths and patterns in reverse argument order for constant-time accumulation.
  opts : Opts := {}
  waiting : Bool := false
  -- An argument has finished before the current run of positionals/separate value.
  -- An unexpected '=value' is diagnosed before closing that run. A misspelled
  -- long option is diagnosed after closing it, hence the two distinct usage forms.
  committed : Bool := false

private def Scan.hasAccepted (s : Scan) :=
  s.committed || !s.opts.paths.isEmpty || !s.opts.patterns.isEmpty

private def Scan.acceptWord (s : Scan) (a : String) : Scan :=
  if s.waiting then
    { s with waiting := false, opts := {s.opts with patterns := a :: s.opts.patterns} }
  else
    { s with committed := s.committed || !s.opts.patterns.isEmpty,
             opts := {s.opts with paths := a :: s.opts.paths} }

private def finish (s : Scan) (trailing : List String) : Except ExitInfo Opts :=
  if s.waiting then .error missingValue else
    .ok {s.opts with paths := s.opts.paths.reverse ++ trailing, patterns := s.opts.patterns.reverse}

private def flagStep (s : Scan) (k : Key) (attached : Option String) (verbose : Bool) : Except ExitInfo Scan :=
  if let some v := attached then
    if k != .pattern then .error (unexpectedValue s.committed k v)
    else if s.waiting then .error missingValue
    else .ok {s with opts := {s.opts with patterns := v :: s.opts.patterns}, committed := true}
  else if s.waiting then .error missingValue
  else
    let o := s.opts
    match k with
    | .help => .error (0, helpText verbose, "")
    | .version => .error (0, versionText, "")
    | .pattern => .ok {s with committed := s.hasAccepted, waiting := true}
    | .install => if o.install then .error (duplicate k) else
        .ok {s with opts := {o with install := true}, committed := true}
    | .strict => if o.strictIgnore then .error (duplicate k) else
        .ok {s with opts := {o with strictIgnore := true}, committed := true}
    | .only => if o.onlyMatching then .error (duplicate k) else
        .ok {s with opts := {o with onlyMatching := true}, committed := true}

private def scanArgs (s : Scan) : List String → Except ExitInfo Opts
  | [] => finish s []
  | arg :: rest =>
    match arg.toList with
    | ['-', '-'] => finish s rest
    | '-' :: '-' :: suffix =>
      let (name, val?) := splitLong [] suffix
      match keys.find? (fun k => k.name == name) with
      | none => .error (unknownArg ("--" ++ name) (suggest name) s.hasAccepted)
      | some k =>
        match flagStep s k val? true with
        | .error e => .error e
        | .ok s' => scanArgs s' rest
    | '-' :: c :: _ =>
      match (if c == 'h' then some Key.help else if c == 'V' then some Key.version else none) with
      | none => .error (unknownArg ("-" ++ String.singleton c) none false)
      | some k =>
        match flagStep s k none false with
        | .error e => .error e
        | .ok s' => scanArgs s' rest
    | _ => scanArgs (s.acceptWord arg) rest

/-- Parse OS arguments (without argv[0]). Early exits give (status, stdout, stderr);
    a successful parse keeps paths and additional patterns in their original order. -/
def parse (args : List String) : Except (UInt32 × String × String) Rip.Types.Opts :=
  scanArgs {} args

end Rip.Cli
