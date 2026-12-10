import Clog.Types
namespace Clog.Cli

open Clog.Types

private inductive Action where
  | value (metaVar : String) (choices : List String) (put : Opts → String → Opts)
  | flag (setFlag : Opts → Opts)
  | help
  | version

private structure Arg where
  name : String
  short : Option Char
  action : Action
  doc : List String

-- Declaration order is observable in the help, in the list of alternatives in
-- usage errors, and in the lists of possible values.
private def grammar : List Arg := [
  ⟨"repository", some 'r', .value "URL" [] (fun o v => { o with repository := some v }),
    ["Repository used for generating commit and issue links (without the .git,",
     "e.g. https://github.com/thoughtram/clog)"]⟩,
  ⟨"from", some 'f', .value "COMMIT" [] (fun o v => { o with fromRef := some v }), ["e.g. 12a8546"]⟩,
  ⟨"format", some 'T', .value "STR" ["markdown", "json"] (fun o v => { o with format := some v }),
    ["The output format, defaults to markdown [default: markdown] [possible",
     "values: markdown, json]"]⟩,
  ⟨"major", some 'M', .flag (fun o => { o with major := true }),
    ["Increment major version by one (Sets minor and patch to 0)"]⟩,
  ⟨"git-dir", some 'g', .value "PATH" [] (fun o v => { o with gitDir := some v }),
    ["Local .git directory (defaults to \"$(pwd)/.git\")"]⟩,
  ⟨"work-tree", some 'w', .value "PATH" [] (fun o v => { o with workTree := some v }),
    ["Local working tree of the git project (defaults to \"$(pwd)\")"]⟩,
  ⟨"minor", some 'm', .flag (fun o => { o with minor := true }),
    ["Increment minor version by one (Sets patch to 0)"]⟩,
  ⟨"patch", some 'p', .flag (fun o => { o with patch := true }), ["Increment patch version by one"]⟩,
  ⟨"subtitle", some 's', .value "STR" [] (fun o v => { o with subtitle := some v }), []⟩,
  ⟨"to", some 't', .value "COMMIT" [] (fun o v => { o with toRef := some v }),
    ["e.g. 8057684 [default: HEAD]"]⟩,
  ⟨"outfile", some 'o', .value "PATH" [] (fun o v => { o with outfile := some v }),
    ["Where to write the changelog (Defaults to stdout when omitted)"]⟩,
  ⟨"config", some 'c', .value "COMMIT" [] (fun o v => { o with config := some v }),
    ["The Clog Configuration TOML file to use [default: .clog.toml]"]⟩,
  ⟨"infile", some 'i', .value "PATH" [] (fun o v => { o with infile := some v }),
    ["A changelog to append to, but *NOT* write to (Useful in conjunction with", "--outfile)"]⟩,
  ⟨"setversion", none, .value "VER" [] (fun o v => { o with setversion := some v }), ["e.g. 1.0.1"]⟩,
  ⟨"from-latest-tag", some 'F', .flag (fun o => { o with latestTag := true }),
    ["use latest tag as start (instead of --from)"]⟩,
  ⟨"link-style", some 'l', .value "STR" ["github", "gitlab", "stash", "cgit"]
    (fun o v => { o with linkStyle := some v }),
    ["The style of repository link to generate [default: github] [possible",
     "values: github, gitlab, stash, cgit]"]⟩,
  ⟨"changelog", some 'C', .value "PATH" [] (fun o v => { o with changelog := some v }),
    ["A previous changelog to prepend new changes to (this is like using the",
     "same file for both --infile and --outfile and should not be used in",
     "conjunction with either)"]⟩,
  ⟨"help", some 'h', .help, ["Print help"]⟩,
  ⟨"version", some 'V', .version, ["Print version"]⟩
]

private def Arg.label (a : Arg) : String :=
  "--" ++ a.name ++ match a.action with
    | .value m _ _ => " <" ++ m ++ ">"
    | _ => ""

private def Arg.ordinary (a : Arg) : Bool :=
  match a.action with
  | .help | .version => false
  | _ => true

private def usage := "Usage: executable "
private def normalUsage := usage ++ "[OPTIONS]"
private def containsArg (xs : List Arg) (a : Arg) : Bool :=
  xs.any (fun b => b.name == a.name)

-- The observed long-option diagnostics compress members into these groups.
-- A focus (e.g. --help) not represented by an active group keeps its own label.
private def usageGroups : List (List Arg) :=
  [grammar.filter Arg.ordinary, grammar.filter (fun a => a.name == "setversion")]

private def contextUsage (seen : List Arg) (focus : Option Arg) : String :=
  let active := usageGroups.filter (fun g => seen.any (containsArg g))
  let label := match focus with
    | some a => if active.any (fun g => containsArg g a) then [] else [a.label]
    | none => []
  let parts := label ++ active.map (fun g => "<" ++ String.intercalate "|" (g.map Arg.label) ++ ">")
  if parts.isEmpty then normalUsage else usage ++ String.intercalate " " parts

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def helpRow (a : Arg) : String :=
  let lhs := (match a.short with
    | none => "      "
    | some c => "  -" ++ String.singleton c ++ ", ") ++ a.label
  lhs ++ spaces (26 - lhs.length) ++ String.intercalate ("\n" ++ spaces 26) a.doc

private def helpText : String :=
  "a conventional changelog for the rest of us\n\n" ++ normalUsage ++ "\n\nOptions:\n" ++
  String.intercalate "\n" (grammar.map helpRow) ++ "\n\n\n" ++
  "If your .git directory is a child of your project directory (most common, such as /myproject/.git)\n" ++
  "AND not in the current working directory (i.e you need to use --work-tree or --git-dir) you only\n" ++
  "need to specify either the --work-tree (i.e. /myproject) OR --git-dir (i.e. /myproject/.git), you\n" ++
  "don't need to use both.\n\n" ++
  "If using the --config to specify a clog configuration TOML file NOT in the current working directory\n" ++
  "(meaning you need to use --work-tree or --git-dir) AND the TOML file is inside your project\n" ++
  "directory (i.e. /myproject/.clog.toml) you do not need to use --work-tree or --git-dir.\n"

private def failure (msg : String) : Response :=
  { code := 2, stderr := "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n" }

-- Jaro similarity for suggestions, comparing fractions without rounding.
-- Match each input character to the first unused in-window candidate character.
private def matched (target : List (Char × Nat)) (window : Nat) :
    List Char → Nat → List Nat → List Char → List Nat × List Char
  | [], _, taken, rev => (taken, rev.reverse)
  | x :: xs, i, taken, rev =>
    match target.find? (fun (y, j) =>
      x == y && i ≤ j + window && j ≤ i + window && !(taken.contains j)) with
    | none => matched target window xs (i + 1) taken rev
    | some (_, j) => matched target window xs (i + 1) (j :: taken) (x :: rev)

private def similarity (xs : List Char) (a : Nat) (word : String) : Nat × Nat :=
  let ys := word.toList
  let b := ys.length
  let size := max a b
  -- Even perfect alignment of the shorter string falls below the threshold here.
  if 10 * min a b < size then (0, 1) else
    let indexed := ys.zipIdx
    let (indices, left) := matched indexed (size / 2 - 1) xs 0 [] []
    let m := indices.length
    if m == 0 then (0, 1) else
      let right := (indexed.filter (fun p => indices.contains p.2)).map Prod.fst
      let different := ((left.zip right).filter (fun (x, y) => x != y)).length
      (2 * m * m * (a + b) + (2 * m - different) * a * b, 6 * m * a * b)

private def suggest {α : Type} (name : α → String) (input : String) (choices : List α) : Option α :=
  let xs := input.toList
  let n := xs.length
  let init : (Nat × Nat) × Option α := ((7, 10), none)
  -- Include the cutoff itself; among equally good candidates the last wins.
  (choices.foldl (fun best choice =>
    let s := similarity xs n (name choice)
    if s.1 * best.1.2 ≥ best.1.1 * s.2 then (s, some choice) else best) init).2

private def unexpected (token : String) (synopsis : String := normalUsage) (hint : Option Arg := none) : Response :=
  let tip := match hint with
    | none => ""
    | some a => "\n\n  tip: a similar argument exists: '--" ++ a.name ++ "'"
  failure ("unexpected argument '" ++ token ++ "' found" ++ tip ++ "\n\n" ++ synopsis)

private def possible (choices : List String) : String :=
  if choices.isEmpty then ""
  else "\n  [possible values: " ++ String.intercalate ", " choices ++ "]"

private def missing (a : Arg) : Response :=
  let msg := "a value is required for '" ++ a.label ++ "' but none was supplied"
  failure (msg ++ match a.action with | .value _ cs _ => possible cs | _ => "")

private def invalid (a : Arg) (v : String) (choices : List String) : Response :=
  let hint := match suggest id v choices with
    | none => ""
    | some s => "\n\n  tip: a similar value exists: '" ++ s ++ "'"
  failure ("invalid value '" ++ v ++ "' for '" ++ a.label ++ "'" ++ possible choices ++ hint)

private def excess (seen : List Arg) (a : Arg) (v : String) : Response :=
  failure ("unexpected value '" ++ v ++ "' for '" ++ a.label ++
    "' found; no more were expected\n\n" ++ contextUsage seen (some a))

private structure Pending where
  arg : Arg
  raw : Option String

private structure Scan where
  opts : Opts := {}
  usedRev : List Arg := []
  pending : Option Pending := none

private def ensureFresh (s : Scan) (a : Arg) : Except Response Unit :=
  if containsArg s.usedRev a then
    .error (failure ("the argument '" ++ a.label ++ "' cannot be used multiple times\n\n" ++ normalUsage))
  else .ok ()

private def stored (s : Scan) (a : Arg) (opts : Opts) : Scan :=
  { opts, usedRev := a :: s.usedRev, pending := none }

private def commit (s : Scan) (a : Arg) (raw : Option String) : Except Response Scan := do
  match a.action with
  | .value _ choices put =>
    let some v := raw | .error (missing a)
    ensureFresh s a
    if choices.isEmpty || choices.contains v then return stored s a (put s.opts v)
    else if v.isEmpty then .error (missing a)
    else .error (invalid a v choices)
  | .flag setFlag =>
    ensureFresh s a
    return stored s a (setFlag s.opts)
  | .help => .error { stdout := helpText }
  | .version => .error { stdout := "clog 0.10.0\n" }

private def flush (s : Scan) : Except Response Scan :=
  match s.pending with
  | none => .ok s
  | some p => commit s p.arg p.raw

-- Flags and attached values commit immediately. A separate value stays raw
-- until the next recognized option or EOF. A malformed token can therefore
-- take precedence over validation (including duplicates) of that value.
private def receive (s : Scan) (a : Arg) (v : Option String) : Except Response Scan := do
  match a.action, v with
  | .value .., none =>
    let ready ← flush s
    return { ready with pending := some ⟨a, none⟩ }
  | .value .., some val => commit (← flush s) a (some val)
  | _, some val => .error (excess s.usedRev a val)
  | _, none => commit (← flush s) a none

private def longArg (s : Scan) (body : List Char) : Except Response Scan :=
  let name := String.ofList (body.takeWhile (· != '='))
  let attached := match body.dropWhile (· != '=') with
    | [] => none
    | _ :: rest => some (String.ofList rest)
  match grammar.find? (fun a => a.name == name) with
  | some a => receive s a attached
  | none =>
    -- Unknown longs see even an unvalidated separate value, but not a bare
    -- option that is still awaiting its value. Unknown shorts use normalUsage.
    let seen := match s.pending with
      | some ⟨a, some _⟩ => a :: s.usedRev
      | _ => s.usedRev
    let hint := suggest Arg.name name grammar
    .error (unexpected ("--" ++ name) (contextUsage (hint.toList ++ seen) hint) hint)

private def shortArgs (s : Scan) : List Char → Except Response Scan
  | [] => .ok s
  | c :: cs => do
    let some a := grammar.find? (fun a => a.short == some c)
      | .error (unexpected ("-" ++ String.singleton c))
    match a.action with
    | .value .. =>
      receive s a (match cs with
        | [] => none
        | '=' :: tail => some (String.ofList tail)
        | _ => some (String.ofList cs))
    | _ => shortArgs (← receive s a none) cs

private def conflicts (a b : Arg) : Bool :=
  let incompatible (x y : String) :=
    (x == "from-latest-tag" && y == "from") ||
    (x == "changelog" && (y == "outfile" || y == "infile"))
  incompatible a.name b.name || incompatible b.name a.name

-- Defer pairwise conflicts until all tokens have been read. This keeps earlier
-- syntax errors intact and lets one diagnostic name *all* opponents of its lhs.
private def finish (s : Scan) : Except Response Opts := do
  let s ← flush s
  let used := s.usedRev.reverse
  match used.find? (fun a => used.any (conflicts a)) with
  | none => .ok s.opts
  | some a =>
    let against := (used.filter (conflicts a)).map Arg.label
    let rhs := match against with
      | [one] => " '" ++ one ++ "'"
      | many => ":\n  " ++ String.intercalate "\n  " many
    let keep := (used.filter (fun b => !(conflicts a b))).map Arg.label
    .error (failure ("the argument '" ++ a.label ++ "' cannot be used with" ++ rhs ++
      "\n\n" ++ usage ++ String.intercalate " " keep))

private def scan (s : Scan) : List String → Except Response Opts
  | [] => finish s
  | arg :: args => do
    match arg.toList with
    | ['-', '-'] =>
      match args with
      | [] => finish s
      | x :: _ => .error (unexpected x)
    | '-' :: '-' :: cs => scan (← longArg s cs) args
    | '-' :: c :: cs => scan (← shortArgs s (c :: cs)) args
    | _ =>
      match s.pending with
      | some ⟨a, none⟩ => scan { s with pending := some ⟨a, some arg⟩ } args
      | _ => .error (unexpected arg)

/-- Parse argv without argv[0]. Unspecified overrides remain absent so callers
can resolve configuration and defaults. Early exits (including successful help
and version) carry a complete response; parsing itself performs no I/O. -/
def parse (args : List String) : Except Response Opts := scan {} args

end Clog.Cli
