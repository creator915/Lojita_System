import RunKit.Types
namespace RunKit.Cli

open RunKit.Types

private def normalUsage : String := "Usage: executable [OPTIONS] [ARGS]..."

private def helpText : String :=
  "Universal multi-language runner and REPL\n\n" ++ normalUsage ++
  "\n\nArguments:\n" ++
  "  [ARGS]...  Positional arguments (language, code, or file)\n\nOptions:\n" ++
  "  -V, --version      Print version information and exit\n" ++
  "  -l, --lang <LANG>  Explicitly choose the language to execute\n" ++
  "  -f, --file <PATH>  Execute code from the provided file path\n" ++
  "  -c, --code <CODE>  Execute the provided code snippet\n" ++
  "      --no-detect    Disable heuristic language detection\n" ++
  "  -h, --help         Print help\n"

private def versionText : String :=
  "run-kit 0.3.2\n" ++
  "Universal multi-language runner and smart REPL\n" ++
  "author: Esubalew Chekol <esubalewchekol6@gmail.com>\n" ++
  "homepage: https://esubalew.et\n" ++
  "repository: https://github.com/Esubaalew/run\n" ++
  "license: Apache-2.0\n" ++
  "commit: 2b5ade5f (2026-06-11T19:26:04+00:00, dirty: clean)\n" ++
  "built: 2026-06-11T22:27:07.296124048+00:00 [release for x86_64-unknown-linux-gnu]\n" ++
  "rustc: rustc 1.92.0 (ded5c06cf 2025-12-08)\n"

private inductive Key where
  | version | lang | file | code | noDetect | help
  deriving BEq

private def keys : List Key := [.version, .lang, .file, .code, .noDetect, .help]

private def Key.name : Key → String
  | .version => "version"
  | .lang => "lang"
  | .file => "file"
  | .code => "code"
  | .noDetect => "no-detect"
  | .help => "help"

private def Key.metavar : Key → Option String
  | .lang => some "LANG"
  | .file => some "PATH"
  | .code => some "CODE"
  | _ => none

private def Key.display (k : Key) : String :=
  "--" ++ k.name ++ (match k.metavar with | none => "" | some v => " <" ++ v ++ ">")

-- At most one entry per key, in command-line order. A flag has no payload.
private abbrev Seen := List (Key × Option String)

private def hasKey (seen : Seen) (k : Key) : Bool := seen.any (fun p => p.1 == k)

private def valueOf (seen : Seen) (k : Key) : Option String :=
  (seen.find? (fun p => p.1 == k)).bind Prod.snd

private def usage (seen : Seen) (extra : Option Key := none) : String :=
  let used := seen.map Prod.fst
  let used := match extra with
    | none => used
    | some k => if hasKey seen k then used else used ++ [k]
  if used.isEmpty then normalUsage else
    "Usage: executable " ++ String.intercalate " " (used.map Key.display) ++ " [ARGS]..."

private def clapError (body : String) : Action :=
  .message 2 "" ("error: " ++ body ++ "\n\nFor more information, try '--help'.\n")

private def missing (k : Key) : Action :=
  clapError ("a value is required for '" ++ k.display ++ "' but none was supplied")

private def repeated (k : Key) : Action :=
  clapError ("the argument '" ++ k.display ++ "' cannot be used multiple times\n\n" ++ normalUsage)

private def unwantedValue (seen : Seen) (k : Key) (v : String) : Action :=
  let synopsis := if seen.isEmpty then usage [] (some k) else
    "Usage: executable " ++ (if k == .help then "--help " else "") ++
    "<--version|--lang <LANG>|--file <PATH>|--code <CODE>|--no-detect|ARGS>"
  clapError ("unexpected value '" ++ v ++ "' for '" ++ k.display ++
    "' found; no more were expected\n\n" ++ synopsis)

-- Jaro similarity on the bare long-option names. Record matches in input
-- order, greedily taking the first unused candidate letter within the window.
private def matchChars (radius : Nat) : List Char → Nat → List (Char × Nat) →
    List (Char × Nat) → List (Char × Nat)
  | [], _, _, acc => acc.reverse
  | x :: xs, i, pool, acc =>
    match pool.find? (fun p => p.1 == x && i - radius ≤ p.2 && p.2 ≤ i + radius) with
    | none => matchChars radius xs (i+1) pool acc
    | some p => matchChars radius xs (i+1) (pool.filter (fun q => q.2 != p.2)) (p :: acc)

private def jaro (xs ys : List Char) : Nat × Nat :=
  let n := xs.length
  let k := ys.length
  let indexed := ys.zipIdx
  let ps := matchChars ((max n k) / 2 - 1) xs 0 indexed []
  let m := ps.length
  if m == 0 then (0, 1) else
    let ordered := indexed.filter (fun p => ps.any (fun q => q.2 == p.2))
    let t := ((ps.zip ordered).filter (fun (a, b) => a.1 != b.1)).length
    -- (m/n + m/k + (m - t/2)/m)/3, kept rational for comparisons.
    (2*m*m*(n+k) + (2*m-t)*n*k, 6*m*n*k)

private def suggestion (name : String) : Option Key := Id.run do
  let xs := name.toList
  let mut best : Option Key := none
  let mut num := 7
  let mut den := 10
  for k in keys do
    let (n, d) := jaro xs k.name.toList
    if n * den > num * d then
      best := some k
      num := n
      den := d
  return best

private def unexpected (seen : Seen) (s : String) (hint : Option Key) : Action :=
  let similar := match hint with
    | some k => "  tip: a similar argument exists: '--" ++ k.name ++ "'\n"
    | none => ""
  clapError ("unexpected argument '" ++ s ++ "' found\n\n" ++ similar ++
    "  tip: to pass '" ++ s ++ "' as a value, use '-- " ++ s ++ "'\n\n" ++ usage seen hint)

/-- Classify a word only while option parsing is active. '-' is a positional. -/
private inductive Word where
  | value (s : String)
  | stop
  | long (name : String) (attached : Option String)
  | short (first : Char) (rest : List Char)

private def classify (s : String) : Word :=
  -- Ordinary operands can be entire snippets; don't unpack them into chars.
  if !s.startsWith "-" then .value s else
    match s.toList with
    | ['-', '-'] => .stop
    | '-' :: '-' :: cs =>
      let name := cs.takeWhile (· != '=')
      let tail := cs.drop name.length
      match tail with
      | [] => .long (String.ofList name) none
      | _ :: v => .long (String.ofList name) (some (String.ofList v))
    | '-' :: c :: cs => .short c cs
    | _ => .value s

private inductive Next where
  | ready (seen : Seen)
  | need (seen : Seen) (k : Key)

private def record (seen : Seen) (k : Key) (v : Option String) : Except Action Seen :=
  if hasKey seen k then .error (repeated k) else .ok (seen ++ [(k, v)])

private def supply (seen : Seen) (k : Key) (v : String) : Except Action Next :=
  if hasKey seen k then .error (repeated k)
  else if v.isEmpty then .error (missing k) else Next.ready <$> record seen k (some v)

private def readOpt (seen : Seen) (k : Key) (attached : Option String) : Except Action Next :=
  if k.metavar.isSome then
    match attached with
    | none => .ok (.need seen k)
    | some s => supply seen k s
  else
    match attached with
    | some s => .error (unwantedValue seen k s)
    | none =>
      if k == .help then .error (.message 0 helpText "")
      else Next.ready <$> record seen k none

private def readLong (seen : Seen) (name : String) (attached : Option String) : Except Action Next :=
  match keys.find? (fun k => k.name == name) with
  | none => .error (unexpected seen ("--" ++ name) (suggestion name))
  | some k => readOpt seen k attached

private def shortValue : List Char → Option String
  | [] => none
  | '=' :: rest => some (String.ofList rest)
  | cs => some (String.ofList cs)

private def readShort (seen : Seen) : List Char → Except Action Next
  | [] => .ok (.ready seen)
  | 'V' :: cs => do
    let seen' ← record seen .version none
    readShort seen' cs
  | 'h' :: _ => .error (.message 0 helpText "")
  | 'l' :: cs => readOpt seen .lang (shortValue cs)
  | 'f' :: cs => readOpt seen .file (shortValue cs)
  | 'c' :: cs => readOpt seen .code (shortValue cs)
  | c :: _ => .error (unexpected [] (String.ofList ['-', c]) none)

-- A separate value is still pending when the next flag is lexed. An
-- unknown flag or stray '=value' can therefore outrank validation.
private def pendingError (seen : Seen) (k : Key) (value : Option String) (word : Word) :
    Option Action :=
  match word with
  | .long n attached =>
    match keys.find? (fun key => key.name == n) with
    | none =>
      let used := if value.isNone then seen else if hasKey seen k then
          seen.filter (fun p => p.1 != k)
        else seen ++ [(k, value)]
      some (unexpected used ("--" ++ n) (suggestion n))
    | some key => if key.metavar.isNone then attached.map (unwantedValue seen key) else none
  | .short c _ => if ['V','l','c','h','f'].contains c then none
                  else some (unexpected [] (String.ofList ['-', c]) none)
  | _ => none

-- 'help' leaves the scanner immediately; 'version' is just a recorded flag
-- until scanning has succeeded. Never rescan the rest after a positional.
private def scan (st : Next) : List String → Except Action (Seen × List String)
  | [] => match st with
    | .ready seen => .ok (seen, [])
    | .need _ k => .error (missing k)
  | arg :: rest =>
    match st with
    | .need seen k =>
      match classify arg with
      | .value v => do
        if let next :: _ := rest then
          if let some err := pendingError seen k (some v) (classify next) then throw err
        scan (← supply seen k v) rest
      | word => .error ((pendingError seen k none word).getD (missing k))
    | .ready seen =>
      match classify arg with
      | .value _ => .ok (seen, arg :: rest)
      | .stop => .ok (seen, rest)
      | .short c cs => do scan (← readShort seen (c :: cs)) rest
      | .long name attached => do scan (← readLong seen name attached) rest

private def positionalLang (canonical : String → Option String) (args : List String) :
    Option String × List String :=
  match args with
  | arg :: rest =>
    match canonical arg with
    | some lang => (some lang, rest)
    | none => (none, args)
  | [] => (none, [])

private def looksLikeFile (fileExists : String → Bool) (extensionLang : String → Option String)
    (arg : String) : Bool :=
  fileExists arg || arg.contains '/' || arg.contains '\\' || (extensionLang arg).isSome

-- Only a leading marker in the remaining positionals is special. In
-- particular, '-c' in the *middle* of an inline snippet is just text.
private def positionalSource (fileExists : String → Bool) (extensionLang : String → Option String)
    (args : List String) : Except String Source :=
  match args with
  | [] => .ok .stdin
  | arg :: rest =>
    if arg == "-f" || arg == "--file" then
      match rest with
      | [] => .error "--file requires a path argument"
      | [path] => .ok (.file path)
      | _ => .error "Unexpected positional arguments after specifying --file"
    else if arg == "-c" || arg == "--code" then
      if rest.isEmpty then .error "--code/--inline requires a code argument"
      else .ok (.code (String.intercalate " " rest))
    else if rest.isEmpty then
      if arg == "-" then .ok .stdin
      else if looksLikeFile fileExists extensionLang arg then .ok (.file arg)
      else .ok (.code arg)
    else .ok (.code (String.intercalate " " args))

private def sourceOf (seen : Seen) (args : List String) (fileExists : String → Bool)
    (extensionLang : String → Option String) : Except String Source :=
  match valueOf seen .file, valueOf seen .code with
  | some _, some _ => .error "--code/--inline cannot be combined with --file"
  | some path, none =>
    if args.isEmpty then .ok (.file path)
    else .error "Unexpected positional arguments when --file is present"
  | none, some s =>
    if args.isEmpty then .ok (.code s)
    else .error "Unexpected positional arguments after specifying --code"
  | none, none => positionalSource fileExists extensionLang args

def available : String :=
  "bash, c, cpp, crystal, csharp, dart, elixir, go, groovy, haskell, java, javascript, " ++
  "julia, kotlin, lua, nim, perl, php, python, r, ruby, rust, swift, typescript, zig"

private def makeRequest (seen : Seen) (args : List String) (fileExists : String → Bool)
    (canonical extensionLang : String → Option String) : Except String Request := do
  if let some s := valueOf seen .code then
    if (s.dropWhile textSpace).isEmpty then throw "Inline code provided via --code must not be empty"
  let explicit := valueOf seen .lang
  let (posLang, tailArgs) := if explicit.isSome then (none, args) else positionalLang canonical args
  let source ← sourceOf seen tailArgs fileExists extensionLang
  -- Validate an explicit name *after* checking source conflicts. Extensions
  -- classify singleton operands as files; they never set the request language.
  let lang ← match explicit with
    | none => pure posLang
    | some s =>
      match canonical s with
      | some l => pure (some l)
      | none => throw ("Unknown language '" ++ (trimName s).toLower ++ "'. Available languages: " ++ available)
  return { lang, source, noDetect := hasKey seen .noDetect, forceStdin := tailArgs == ["-"] }

/-- Parse arguments excluding argv[0]. Filesystem and language lookups are
supplied by the caller; extensionLang receives the entire candidate path. -/
def parse (args : List String) (fileExists : String → Bool)
    (canonical extensionLang : String → Option String) : Action :=
  match scan (.ready []) args with
  | .error action => action
  | .ok (seen, pos) =>
    if hasKey seen .version then .message 0 versionText ""
    else
      match makeRequest seen pos fileExists canonical extensionLang with
      | .ok req => .run req
      | .error msg => .message 1 "" ("Error: " ++ msg ++ "\n")

private def ansi (style s : String) : String := "\x1b[" ++ style ++ "m" ++ s ++ "\x1b[0m"
private def title (s : String) := ansi "1" ("\x1b[4m" ++ s)
private def bold := ansi "1"

private def usageColor (line : String) :=
  " ".intercalate ((line.splitOn " ").map fun w =>
    if w == "Usage:" then title w
    else if w == "executable" || w.startsWith "--" then bold w else w)

private def helpColor (line : String) : String :=
  if line.startsWith "Usage:" then usageColor line
  else if line == "Arguments:" || line == "Options:" then title line
  else " ".intercalate ((line.splitOn " ").map fun w =>
    if w.startsWith "--" then bold w
    else if w.startsWith "-" && w.endsWith "," then bold (w.dropEnd 1).toString ++ ","
    else w)

private def errorColor (line : String) : String :=
  if line.startsWith "Usage:" then usageColor line
  else if line.startsWith "For more" then line.replace "--help" (bold "--help")
  else
    let hint := line.startsWith "  tip:"
    let mark := if hint then line.replace "tip:" (ansi "32" "tip:")
                else line.replace "error:" (ansi "1" "\x1b[31merror:")
    let suggestion := line.contains "a similar argument"
    "'".intercalate ((mark.splitOn "'").zipIdx.map fun (part, i) =>
      if i % 2 == 0 then part
      else if hint && (suggestion || i > 1) then ansi "32" part
      else if i == 1 then ansi "33" part else bold part)

/-- Styling applies to the option parser, not to version output or runner errors. -/
def style (action : Action) : Action :=
  match action with
  | .message rc out err =>
    if rc == 0 && out == helpText then .message rc ("\n".intercalate ((out.splitOn "\n").map helpColor)) err
    else if rc == 2 then .message rc out ("\n".intercalate ((err.splitOn "\n").map errorColor))
    else action
  | _ => action

end RunKit.Cli
