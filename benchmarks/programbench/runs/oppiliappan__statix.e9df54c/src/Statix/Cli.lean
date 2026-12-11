import Statix.Types
namespace Statix.Cli

open Statix.Types

private inductive Cmd where
  | top | check | dump | explain | fix | help | list | single
  deriving Inhabited, BEq

private def Cmd.name : Cmd → String
  | .top => ""
  | .check => "check"
  | .dump => "dump"
  | .explain => "explain"
  | .fix => "fix"
  | .help => "help"
  | .list => "list"
  | .single => "single"

private def commands : List Cmd := [.check, .dump, .explain, .fix, .help, .list, .single]

private def cmdByName (s : String) : Option Cmd := commands.find? (fun c => c.name == s)

private def helpText : Cmd → String
  | .top => "statix 0.5.8\n\nAkshay <nerdy@peppe.rs>\n\nLints and suggestions for the Nix programming language\n\nUSAGE:\n    executable <SUBCOMMAND>\n\nOPTIONS:\n    -h, --help       Print help information\n    -V, --version    Print version information\n\nSUBCOMMANDS:\n    check      Lints and suggestions for the nix programming language\n    dump       Dump a sample config to stdout\n    explain    Print detailed explanation for a lint warning\n    fix        Find and fix issues raised by statix-check\n    help       Print this message or the help of the given subcommand(s)\n    list       List all available lints\n    single     Fix exactly one issue at provided position\n"
  | .help => "executable-help \n\nPrint this message or the help of the given subcommand(s)\n\nUSAGE:\n    executable help [SUBCOMMAND]...\n\nARGS:\n    <SUBCOMMAND>...    The subcommand whose help message to display\n\nOPTIONS:\n    -h, --help    Print help information\n"
  | .check => "executable-check \n\nLints and suggestions for the nix programming language\n\nUSAGE:\n    executable check [OPTIONS] [--] [TARGET]\n\nARGS:\n    <TARGET>    File or directory to run check on [default: .]\n\nOPTIONS:\n    -c, --config <CONF_PATH>    Path to statix.toml or its parent directory [default: .]\n    -h, --help                  Print help information\n    -i, --ignore <IGNORE>...    Globs of file patterns to skip\n    -o, --format <FORMAT>       Output format. Supported values: stderr, errfmt [default: stderr]\n    -s, --stdin                 Enable \"streaming\" mode, accept file on stdin, output diagnostics on\n                                stdout\n    -u, --unrestricted          Don't respect .gitignore files\n"
  | .fix => "executable-fix \n\nFind and fix issues raised by statix-check\n\nUSAGE:\n    executable fix [OPTIONS] [--] [TARGET]\n\nARGS:\n    <TARGET>    File or directory to run fix on [default: .]\n\nOPTIONS:\n    -c, --config <CONF_PATH>    Path to statix.toml or its parent directory [default: .]\n    -d, --dry-run               Do not fix files in place, display a diff instead\n    -h, --help                  Print help information\n    -i, --ignore <IGNORE>...    Globs of file patterns to skip\n    -s, --stdin                 Enable \"streaming\" mode, accept file on stdin, output diagnostics on\n                                stdout\n    -u, --unrestricted          Don't respect .gitignore files\n"
  | .single => "executable-single \n\nFix exactly one issue at provided position\n\nUSAGE:\n    executable single [OPTIONS] --position <POSITION> [TARGET]\n\nARGS:\n    <TARGET>    File to run single-fix on\n\nOPTIONS:\n    -c, --config <CONF_PATH>     Path to statix.toml or its parent directory [default: .]\n    -d, --dry-run                Do not fix files in place, display a diff instead\n    -h, --help                   Print help information\n    -p, --position <POSITION>    Position to attempt a fix at\n    -s, --stdin                  Enable \"streaming\" mode, accept file on stdin, output diagnostics\n                                 on stdout\n"
  | .explain => "executable-explain \n\nPrint detailed explanation for a lint warning\n\nUSAGE:\n    executable explain <TARGET>\n\nARGS:\n    <TARGET>    Warning code to explain\n\nOPTIONS:\n    -h, --help    Print help information\n"
  | .list => "executable-list \n\nList all available lints\n\nUSAGE:\n    executable list\n\nOPTIONS:\n    -h, --help    Print help information\n"
  | .dump => "executable-dump \n\nDump a sample config to stdout\n\nUSAGE:\n    executable dump\n\nOPTIONS:\n    -h, --help    Print help information\n"

private def explanation : Nat → Option String
  | 1 => some "## What it does\nChecks for expressions of the form `x == true`, `x != true` and\nsuggests using the variable directly.\n\n## Why is this bad?\nUnnecessary code.\n\n## Example\nInstead of checking the value of `x`:\n\n```nix\nif x == true then 0 else 1\n```\n\nUse `x` directly:\n\n```nix\nif x then 0 else 1\n```\n"
  | 2 => some "## What it does\nChecks for `let-in` expressions which create no new bindings.\n\n## Why is this bad?\n`let-in` expressions that create no new bindings are useless.\nThese are probably remnants from debugging or editing expressions.\n\n## Example\n\n```nix\nlet in pkgs.statix\n```\n\nPreserve only the body of the `let-in` expression:\n\n```nix\npkgs.statix\n```\n"
  | 3 => some "## What it does\nChecks for bindings of the form `a = a`.\n\n## Why is this bad?\nIf the aim is to bring attributes from a larger scope into\nthe current scope, prefer an inherit statement.\n\n## Example\n\n```nix\nlet\n  a = 2;\nin\n  { a = a; b = 3; }\n```\n\nTry `inherit` instead:\n\n```nix\nlet\n  a = 2;\nin\n  { inherit a; b = 3; }\n```\n"
  | 4 => some "## What it does\nChecks for bindings of the form `a = someAttr.a`.\n\n## Why is this bad?\nIf the aim is to extract or bring attributes of an attrset into\nscope, prefer an inherit statement.\n\n## Example\n\n```nix\nlet\n  mtl = pkgs.haskellPackages.mtl;\nin\n  null\n```\n\nTry `inherit` instead:\n\n```nix\nlet\n  inherit (pkgs.haskellPackages) mtl;\nin\n  null\n```\n"
  | 5 => some "## What it does\nChecks for legacy-let syntax that was never formalized.\n\n## Why is this bad?\nThis syntax construct is undocumented, refrain from using it.\n\n## Example\n\nLegacy let syntax makes use of an attribute set annotated with\n`let` and expects a `body` attribute.\n```nix\nlet {\n  body = x + y;\n  x = 2;\n  y = 3;\n}\n```\n\nThis is trivially representible via `rec`, which is documented\nand more widely known:\n\n```nix\nrec {\n  body = x + y;\n  x = 2;\n  y = 3;\n}.body\n```\n"
  | 6 => some "## What it does\nChecks for `let-in` expressions whose body is another `let-in`\nexpression.\n\n## Why is this bad?\nUnnecessary code, the `let-in` expressions can be merged.\n\n## Example\n\n```nix\nlet\n  a = 2;\nin\nlet\n  b = 3;\nin\n  a + b\n```\n\nMerge both `let-in` expressions:\n\n```nix\nlet\n  a = 2;\n  b = 3;\nin\n  a + b\n```\n"
  | 7 => some "## What it does\nChecks for eta-reducible functions, i.e.: converts lambda\nexpressions into free standing functions where applicable.\n\n## Why is this bad?\nOftentimes, eta-reduction results in code that is more natural\nto read.\n\n## Example\n\n```nix\nlet\n  double = i: 2 * i;\nin\nmap (x: double x) [ 1 2 3 ]\n```\n\nThe lambda passed to the `map` function is eta-reducible, and the\nresult reads more naturally:\n\n```nix\nlet\n  double = i: 2 * i;\nin\nmap double [ 1 2 3 ]\n```\n"
  | 8 => some "## What it does\nChecks for unnecessary parentheses.\n\n## Why is this bad?\nUnnecessarily parenthesized code is hard to read.\n\n## Example\n\n```nix\nlet\n  double = (x: 2 * x);\n  ls = map (double) [ 1 2 3 ];\nin\n  (2 + 3)\n```\n\nRemove unnecessary parentheses:\n\n```nix\nlet\n  double = x: 2 * x;\n  ls = map double [ 1 2 3 ];\nin\n  2 + 3\n```\n"
  | 10 => some "## What it does\nChecks for an empty variadic pattern: `{...}`, in a function\nargument.\n\n## Why is this bad?\nThe intention with empty patterns is not instantly obvious. Prefer\nan underscore identifier instead, to indicate that the argument\nis being ignored.\n\n## Example\n\n```nix\nclient = { ... }: {\n  services.irmaseal-pkg.enable = true;\n};\n```\n\nReplace the empty variadic pattern with `_` to indicate that you\nintend to ignore the argument:\n\n```nix\nclient = _: {\n  services.irmaseal-pkg.enable = true;\n};\n```\n"
  | 11 => some "## What it does\nChecks for binds of the form `inputs @ { ... }` in function\narguments.\n\n## Why is this bad?\nThe variadic pattern here is redundant, as it does not capture\nanything.\n\n## Example\n\n```nix\ninputs @ { ... }: inputs.nixpkgs\n```\n\nRemove the pattern altogether:\n\n```nix\ninputs: inputs.nixpkgs\n```\n"
  | 12 => some "## What it does\nChecks for URI expressions that are not quoted.\n\n## Why is this bad?\nThe Nix language has a special syntax for URLs even though quoted\nstrings can also be used to represent them. Unlike paths, URLs do\nnot have any special properties in the Nix expression language\nthat would make the difference useful. Moreover, using variable\nexpansion in URLs requires some URLs to be quoted strings anyway.\nSo the most consistent approach is to always use quoted strings to\nrepresent URLs. Additionally, a semicolon immediately after the\nURL can be mistaken for a part of URL by language-agnostic tools\nsuch as terminal emulators.\n\nSee RFC 00045 [1] for more.\n\n[1]: https://github.com/NixOS/rfcs/blob/master/rfcs/0045-deprecate-url-syntax.md\n\n## Example\n\n```nix\ninputs = {\n  gitignore.url = github:hercules-ci/gitignore.nix;\n}\n```\n\nQuote the URI expression:\n\n```nix\ninputs = {\n  gitignore.url = \"github:hercules-ci/gitignore.nix\";\n}\n```\n"
  | 14 => some "## What it does\nChecks for empty inherit statements.\n\n## Why is this bad?\nUseless code, probably the result of a refactor.\n\n## Example\n\n```nix\ninherit;\n```\n\nRemove it altogether.\n"
  | 17 => some "## What it does\nChecks for usage of the `toPath` function.\n\n## Why is this bad?\n`toPath` is deprecated.\n\n## Example\n\n```nix\nbuiltins.toPath \"/path\"\n```\n\nTry these instead:\n\n```nix\n# to convert the string to an absolute path:\n/. + \"/path\"\n# => /abc\n\n# to convert the string to a path relative to the current directory:\n./. + \"/bin\"\n# => /home/np/statix/bin\n```\n"
  | 18 => some "## What it does\nChecks for boolean expressions that can be simplified.\n\n## Why is this bad?\nComplex booleans affect readibility.\n\n## Example\n```nix\nif !(x == y) then 0 else 1\n```\n\nUse `!=` instead:\n\n```nix\nif x != y then 0 else 1\n```\n"
  | 19 => some "## What it does\nChecks for expressions that use the \"has attribute\" operator: `?`,\nwhere the `or` operator would suffice.\n\n## Why is this bad?\nThe `or` operator is more readable.\n\n## Example\n```nix\nif x ? a then x.a else some_default\n```\n\nUse `or` instead:\n\n```nix\nx.a or some_default\n```\n"
  | 20 => some "## What it does\nChecks for keys in attribute sets with repetitive keys, and suggests using\nan attribute set instead.\n\n## Why is this bad?\nAvoiding repetetion helps improve readibility.\n\n## Example\n```nix\n{\n  foo.a = 1;\n  foo.b = 2;\n  foo.c = 3;\n}\n```\n\nDon't repeat.\n```nix\n{\n  foo = {\n    a = 1;\n    b = 2;\n    c = 3;\n  };\n}\n```\n"
  | 23 => some "## What it does\nChecks for concatenations to empty lists\n\n## Why is this bad?\nConcatenation with the empty list is a no-op.\n\n## Example\n```nix\n[] ++ something\n```\n\nRemove the operation:\n\n```nix\nsomething\n```\n"
  | _ => none

private def listText := String.join <| codeNames.map fun (n, k) =>
  "W" ++ (if n < 10 then "0" else "") ++ toString n ++ " " ++ k ++ "\n"

private inductive Key where
  | target | help | version | config | format | ignore | stdin | unrestricted | dryRun | position
  deriving Inhabited, BEq

private def Key.long : Key → String
  | .target => ""
  | .help => "help"
  | .version => "version"
  | .config => "config"
  | .format => "format"
  | .ignore => "ignore"
  | .stdin => "stdin"
  | .unrestricted => "unrestricted"
  | .dryRun => "dry-run"
  | .position => "position"

private def Key.short : Key → Char
  | .help => 'h'
  | .version => 'V'
  | .config => 'c'
  | .format => 'o'
  | .ignore => 'i'
  | .stdin => 's'
  | .unrestricted => 'u'
  | .dryRun => 'd'
  | .position => 'p'
  | .target => ' '

private def Key.hasValue : Key → Bool
  | .config | .format | .ignore | .position | .target => true
  | _ => false

private def Key.label (k : Key) : String :=
  match k with
  | .target => "<TARGET>"
  | .config => "--config <CONF_PATH>"
  | .format => "--format <FORMAT>"
  | .ignore => "--ignore <IGNORE>..."
  | .position => "--position <POSITION>"
  | _ => "--" ++ k.long

private def Cmd.keys : Cmd → List Key
  | .top => [.help, .version]
  | .check => [.config, .format, .help, .ignore, .stdin, .unrestricted]
  | .fix => [.config, .dryRun, .help, .ignore, .stdin, .unrestricted]
  | .single => [.config, .dryRun, .help, .position, .stdin]
  | _ => [.help]

private def Cmd.hasTarget : Cmd → Bool
  | .check | .fix | .single | .explain => true
  | _ => false

private def Cmd.base (c : Cmd) := if c == .top then "executable" else "executable " ++ c.name

private def Cmd.usage (c : Cmd) : String :=
  c.base ++ match c with
  | .check | .fix => " [OPTIONS] [--] [TARGET]"
  | .single => " [OPTIONS] --position <POSITION> [TARGET]"
  | .explain => " <TARGET>"
  | .top => " <SUBCOMMAND>"
  | .help => " [SUBCOMMAND]..."
  | _ => ""

private def Cmd.required (c : Cmd) : List Key :=
  match c with
  | .single => [.position]
  | .explain => [.target]
  | _ => []

-- Keep the first-seen order: the focused usage strings order switches by
-- occurrence and place the positional operand after the switches.
private def focused (cmd : Cmd) (seen : List Key) : String := Id.run do
  let keys := seen.eraseDups.filter (fun k => !cmd.required.contains k)
  if keys.isEmpty then return cmd.usage
  let all := cmd.required ++ keys
  let pieces := (all.filter (fun k => k != .target)) ++ (all.filter (· == .target))
  return cmd.base ++ " " ++ String.intercalate " " (pieces.map Key.label)

private def ok (s : String) : Result := { out := s }
private def cliError (msg : String) : Result :=
  { rc := 2, err := "error: " ++ msg ++ "\n\nFor more information try --help\n" }
private def usageError (msg usage : String) : Result :=
  cliError (msg ++ "\n\nUSAGE:\n    " ++ usage)
private def unexpected (s : String) :=
  "Found argument '" ++ s ++ "' which wasn't expected, or isn't valid in this context"
private def flagTip (s : String) := if s.startsWith "-" then
    "\n\n\tIf you tried to supply `" ++ s ++ "` as a value rather than a flag, use `-- " ++ s ++ "`"
  else ""
private def unknown (cmd : Cmd) (s : String) : Result :=
  usageError (unexpected s ++ flagTip s) cmd.usage

private def unsigned? (s : String) (limit : Nat) : Option Nat := do
  let t := if s.startsWith "+" then (s.drop 1).toString else s
  let n ← t.toNat?
  if n ≤ limit then return n else none

private def position? (s : String) : Option String := do
  let [x, y] := s.splitOn "," | none
  let a ← unsigned? x 18446744073709551615
  let b ← unsigned? y 18446744073709551615
  return toString a ++ "," ++ toString b

private def warnCode? (s : String) : Option Nat :=
  if s.startsWith "W" || s.startsWith "w" then unsigned? (s.drop 1).toString 4294967295
  else if s.isEmpty then none else some 0

private def invalid (k : Key) (why : String) := cliError ("Invalid value for '" ++ k.label ++ "': " ++ why)

private def explain (s : String) : Result :=
  match warnCode? s with
  | none => invalid .target ("unable to parse `" ++ s ++ "` as warning code")
  | some 0 => ok "syntax error\n"
  | some n =>
    match explanation n with
    | some doc => ok doc
    | none => { err := "explain error: lint with code `" ++ toString n ++ "` not found\n" }

-- Rank spelling hints by windowed character matches, compensating for
-- transpositions and a common prefix. Use integer arithmetic throughout.
private def spellingScore (query choice : String) : Nat := Id.run do
  if query == choice then return 1000000
  let q := query.toList
  let c := choice.toList
  let nq := q.length
  let nc := c.length
  let radius := max nq nc / 2 - 1
  let positions := List.range nc
  let mut used : List Nat := []
  let mut matched : List Char := []
  let mut i := 0
  for x in q do
    if let some j := positions.find? (fun j =>
        i ≤ j + radius && j ≤ i + radius && !used.contains j && c[j]? == some x) then
      used := j :: used
      matched := x :: matched
    i := i + 1
  let m := used.length
  if m == 0 then return 0
  let cMatched := (positions.filter used.contains).filterMap (fun j => c[j]?)
  let differences := ((matched.reverse.zip cMatched).filter (fun p => p.1 != p.2)).length
  let num := m*m*(nq+nc) + (m - differences/2)*nq*nc
  let den := 3*nq*nc*m
  let p := (((q.take 4).zip (c.take 4)).takeWhile (fun z => z.1 == z.2)).length
  let boost := if 10*num > 7*den then p*(den-num) else 0
  return ((10*num+boost)*1000000)/(10*den)

private def ranked {α : Type} (s : String) (choices : List α) (name : α → String) : List α :=
  let scores := choices.map (fun a => (spellingScore s (name a), a))
  let best := (scores.filter (fun p => p.1 > 800000)).mergeSort (fun a b => a.1 ≤ b.1)
  best.map Prod.snd

private def topOperand (s : String) : Result := Id.run do
  if (cmdByName s).isSome then
    return usageError (unexpected s ++ "\n\n\tIf you tried to supply `" ++ s ++
      "` as a subcommand, remove the '--' before it.") Cmd.top.usage
  let alternatives := (ranked s commands Cmd.name).map (fun c => "'" ++ c.name ++ "'")
  let some last := alternatives.getLast? | return unknown .top s
  let pretty := if alternatives.length == 1 then last else
    String.intercalate ", " alternatives.dropLast ++ " or " ++ last
  return usageError ("The subcommand '" ++ s ++ "' wasn't recognized\n\n\tDid you mean " ++ pretty ++
    "?\n\nIf you believe you received this message in error, try re-running with 'executable -- " ++ s ++
    "'") Cmd.top.usage

private def similarKey (cmd : Cmd) (s : String) : Option Key := (ranked s cmd.keys Key.long).getLast?

private def laterSuggestion (s : String) (args : List String) : Option (Cmd × Key) :=
  args.findSome? fun a => do
    let c ← cmdByName a
    let k ← similarKey c s
    return (c, k)

private def unknownLong (cmd : Cmd) (seen : List Key) (s : String) (rest : List String) : Result :=
  let flag := "--" ++ s
  let (tip, ks) := match similarKey cmd s with
    | some k => ("\n\n\tDid you mean '--" ++ k.long ++ "'?", seen ++ [k])
    | none => match if cmd == .top then laterSuggestion s rest else none with
      | some (c, k) => ("\n\n\tDid you mean to put '--" ++ k.long ++ "' after the subcommand '" ++
          c.name ++ "'?", seen)
      | none => ("", seen)
  usageError (unexpected flag ++ tip ++ flagTip flag) (focused cmd ks)

-- A missing value does not immediately end scanning: help and lexical
-- errors on subsequent words take precedence over most validation errors.
private structure Matched where
  key : Key
  count : Nat := 0
  revVals : List String := []

private structure Scan where
  fields : List Matched := []
  pending : Option Key := none
  trailing : Bool := false

private def updateField (k : Key) (f : Matched → Matched) : List Matched → List Matched
  | [] => [f {key := k}]
  | m :: ms => if m.key == k then f m :: ms else m :: updateField k f ms

private def Scan.keys (s : Scan) := s.fields.map Matched.key

private def Scan.add (s : Scan) (k : Key) (attached : Option String) : Scan :=
  let fields := updateField k (fun m => ⟨k, m.count + 1, attached.toList ++ m.revVals⟩) s.fields
  { s with fields, pending := if k.hasValue && attached.isNone then some k else none }

private def Scan.values (s : Scan) (k : Key) : List String :=
  match s.fields.find? (fun m => m.key == k) with
  | some m => m.revVals.reverse
  | none => []

private def processKey (cmd : Cmd) (s : Scan) (k : Key) (v : Option String) : Result ⊕ Scan :=
  if !k.hasValue && v.isSome then
    let msg := "The value '=" ++ v.getD "" ++ "' was provided to '" ++ k.label ++
      "' but it wasn't expecting any more values"
    .inl (cliError (msg ++ "\n\n" ++ focused cmd s.keys))
  else match k with
    | .help => .inl (ok (helpText cmd))
    | .version => .inl (ok "statix 0.5.8\n")
    | _ => .inr (s.add k v)

private def shortOptions (cmd : Cmd) (s : Scan) : List Char → Result ⊕ Scan
  | [] => .inr s
  | x :: xs =>
    match cmd.keys.find? (fun k => k.short == x) with
    | none => .inl (unknown cmd ("-" ++ String.singleton x))
    | some k =>
      if k.hasValue then
        let v := match xs with
          | [] => none
          | '=' :: cs => some (String.ofList cs)
          | cs => some (String.ofList cs)
        processKey cmd s k v
      else match processKey cmd s k none with
        | .inl r => .inl r
        | .inr s' => shortOptions cmd s' xs

private def longOption (cmd : Cmd) (s : Scan) (word : String) (rest : List String) : Result ⊕ Scan :=
  let raw := word.drop 2
  let name := (raw.takeWhile (fun c => c != '=')).toString
  let tail := raw.drop name.length
  let v := if tail.isEmpty then none else some ((tail.drop 1).toString)
  match cmd.keys.find? (fun k => k.long == name) with
  | none => .inl (unknownLong cmd s.keys name rest)
  | some k => processKey cmd s k v

private def operand (cmd : Cmd) (s : Scan) (word : String) : Result ⊕ Scan :=
  if cmd == .top then .inl (topOperand word)
  else if cmd.hasTarget && !s.keys.contains .target then .inr (s.add .target (some word))
  else .inl (unknown cmd word)

private def next (cmd : Cmd) (s : Scan) (word : String) (rest : List String) : Result ⊕ Scan :=
  if s.trailing then operand cmd s word
  else if word == "--" then .inr {s with trailing := true}
  else if word.startsWith "--" then longOption cmd s word rest
  else if word != "-" && word.startsWith "-" then shortOptions cmd s (word.toList.drop 1)
  else match s.pending with
    | none => operand cmd s word
    | some k =>
      .inr { s with fields := updateField k (fun m => { m with revVals := word :: m.revVals }) s.fields,
                    pending := if k == .ignore then some k else none }

private def needsValue (cmd : Cmd) (k : Key) : Result :=
  usageError ("The argument '" ++ k.label ++ "' requires a value but none was supplied") cmd.usage

private def badValue (m : Matched) (v : String) : Option Result := do
  let why ← match m.key with
    | .position => if (position? v).isNone then some ("unable to parse `" ++ v ++ "` as line and column") else none
    | .format =>
      match v.toLower with
      | "errfmt" | "stderr" => none
      | "json" => some "statix was not compiled with the `json` feature flag"
      | _ => some "unknown output format, try: json, errfmt"
    | _ => none
  return invalid m.key why

private def validateField (cmd : Cmd) (m : Matched) : Option Result := Id.run do
  if m.key.hasValue && m.revVals.isEmpty then return some (needsValue cmd m.key)
  if let some bad := m.revVals.reverse.findSome? (badValue m) then return some bad
  if m.count > 1 then
    return some <| usageError ("The argument '" ++ m.key.label ++
      "' was provided more than once, but cannot be used multiple times") cmd.usage
  return none

private def finish (cmd : Cmd) (s : Scan) : Result ⊕ Opts := Id.run do
  if cmd == .top then return .inl {rc := 2, err := helpText .top}
  if let some k := cmd.required.find? (fun k => !s.keys.contains k) then
    return .inl <| usageError ("The following required arguments were not provided:\n    " ++ k.label)
      (focused cmd (s.keys.filter (· != .config)))
  if let some k := s.pending then
    if (s.values k).isEmpty then return .inl (needsValue cmd k)
  if let some bad := s.fields.findSome? (validateField cmd) then return .inl bad
  let get := fun k d => (s.values k).headD d
  match cmd with
  | .dump => return .inl (ok "disabled = []\nignore = ['.direnv']\n\n")
  | .list => return .inl (ok listText)
  | .explain => return .inl (explain (get .target ""))
  | _ =>
    return .inr {
      cmd := cmd.name
      target := get .target (if cmd == .single then "" else ".")
      stream := s.keys.contains .stdin
      dry := s.keys.contains .dryRun
      unrestricted := s.keys.contains .unrestricted
      format := (get .format "stderr").toLower
      config := get .config "."
      ignore := s.values .ignore
      pos := (position? (get .position "")).getD ""
    }

private def scan (cmd : Cmd) (s : Scan) : List String → Result ⊕ Opts
  | [] => finish cmd s
  | a :: args =>
    match next cmd s a args with
    | .inl r => .inl r
    | .inr s' => scan cmd s' args

private def helpPath (args : List String) : Result :=
  let bad := fun a => usageError (" The subcommand '" ++ a ++ "' wasn't recognized") "executable <subcommands>"
  match args with
  | [] => ok (helpText .top)
  | a :: rest =>
    match cmdByName a with
    | none => bad a
    | some c => match rest with
      | [] => ok (helpText c)
      | b :: _ => bad b

/-- Parse arguments after argv[0]. Responses on the left are complete;
    only the three target-processing commands are passed to the caller. -/
def parse (args : List String) : Result ⊕ Opts :=
  match args with
  | [] => finish .top {}
  | a :: rest =>
    match cmdByName a with
    | some .help => .inl (helpPath rest)
    | some c => scan c {} rest
    | none => scan .top {} args

end Statix.Cli
