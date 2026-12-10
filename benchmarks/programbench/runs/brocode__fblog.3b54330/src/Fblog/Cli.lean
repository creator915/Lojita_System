import Fblog.Types
import Fblog.Completion
namespace Fblog.Cli

open Fblog.Types

structure Parsed where
  opts : Opts
  input : String := "-"
  config : Option String := none
  overlay : Opts → Opts := id

/-- Apply just the options explicitly supplied on the command line, including
    their implications, to the caller's configuration. -/
def merge (base : Opts) (p : Parsed) : Opts :=
  p.overlay base

private abbrev Result (α : Type) := Except (UInt32 × String × String) α

private inductive Key where
  | additional | configFile | messageKey | printLua | timeKey | levelKey
  | mapLevel | dumpAll | excluded | withPrefix | filter | noImplicit
  | mainFmt | additionalFmt | substitute | contextKey | placeholderFormat
  | help | version | completion
  deriving BEq

-- Both one and many take one string per occurrence. Only many may recur.
private inductive Arity where
  | flag | one | many
  deriving BEq

private structure Decl where
  key : Key
  name : String
  short : Option Char
  arity : Arity
  doc : String

private def decls : List Decl := [
  ⟨.additional, "additional-value", some 'a', .many,
    "adds additional values"⟩,
  ⟨.configFile, "config-file", none, .one,
    "configuration file to load"⟩,
  ⟨.completion, "generate-completions", none, .one, ""⟩,
  ⟨.messageKey, "message-key", some 'm', .many,
    "Adds an additional key to detect the message in the log entry. The first matching key will be assigned to `fblog_message`."⟩,
  ⟨.printLua, "print-lua", none, .flag,
    "Prints lua init expressions. Used for fblog debugging."⟩,
  ⟨.timeKey, "time-key", some 't', .many,
    "Adds an additional key to detect the time in the log entry. The first matching key will be assigned to `fblog_timestamp`."⟩,
  ⟨.levelKey, "level-key", some 'l', .many,
    "Adds an additional key to detect the level in the log entry. The first matching key will be assigned to `fblog_level`."⟩,
  ⟨.mapLevel, "map-level", none, .many,
    "Rewrite the log level from one value to another."⟩,
  ⟨.dumpAll, "dump-all", some 'd', .flag,
    "dumps all values"⟩,
  ⟨.excluded, "excluded-value", some 'x', .many,
    "Excludes values (--dump-all is enabled implicitly)"⟩,
  ⟨.withPrefix, "with-prefix", some 'p', .flag,
    "consider all text before opening curly brace as prefix"⟩,
  ⟨.filter, "filter", some 'f', .one,
    "lua expression to filter log entries. `message ~= nil and string.find(message, \"text.*\") ~= nil`"⟩,
  ⟨.noImplicit, "no-implicit-filter-return-statement", none, .flag,
    "if you pass a filter expression 'return' is automatically prepended. Pass this switch to disable the implicit return."⟩,
  ⟨.mainFmt, "main-line-format", none, .one,
    "Formats the main fblog output. All log values can be used. fblog provides sanitized variables starting with `fblog_`."⟩,
  ⟨.additionalFmt, "additional-value-format", none, .one,
    "Formats the additional value fblog output."⟩,
  ⟨.substitute, "substitute", some 's', .flag,
    "Enable substitution of placeholders in the log messages with their corresponding values from the context."⟩,
  ⟨.contextKey, "context-key", some 'c', .one,
    "Use this key as the source of substitutions for the message. Value can either be an array ({1}) or an object ({key})."⟩,
  ⟨.placeholderFormat, "placeholder-format", some 'F', .one,
    "The format that should be used for substituting values in the message, where the key is the literal word `key`. Example: [[key]] or ${key}."⟩,
  ⟨.help, "help", some 'h', .flag,
    "Print help"⟩,
  ⟨.version, "version", some 'V', .flag,
    "Print version"⟩]

private def Decl.label (d : Decl) : String :=
  let long := "--" ++ d.name
  if d.arity == .flag then long
  else long ++ " <" ++ (if d.key == .mapLevel then "from=to" else d.name) ++ ">"

def helpText : String :=
  "json log viewer\n\nUsage: executable [OPTIONS] [INPUT]\n\nArguments:\n" ++
  "  [INPUT]  Sets the input file to use, otherwise assumes stdin [default: -]\n\nOptions:\n" ++
  String.join ((decls.filter (·.key != .completion)).map fun d =>
    let indent := match d.short with
      | none => "      "
      | some c => "  -" ++ String.singleton c ++ ", "
    indent ++ d.label ++ "\n          " ++ d.doc ++ "\n")

def versionText : String := "fblog 4.17.0\n"

private structure ScanState where
  input : Option String := none
  config : Option String := none
  usedRev : List Decl := []
  complete : Option String := none
  edits : List (Opts → Opts) := []

private def ScanState.edit (s : ScanState) (f : Opts → Opts) : ScanState :=
  { s with edits := f :: s.edits }

private def ScanState.finish (s : ScanState) : Parsed :=
  -- Newest-first edits plus cons for list-valued options yield keys in argv
  -- order before the base list. Scalar writes are unique and flags only set.
  let overlay := fun (base : Opts) =>
    let combined := s.edits.foldl (fun opts f => f opts) {base with additional := [], levelMap := []}
    { combined with additional := base.additional ++ combined.additional, levelMap := combined.levelMap.reverse ++ base.levelMap }
  { opts := overlay {}, overlay := overlay, input := s.input.getD "-", config := s.config }

private def containsDecl (ds : List Decl) (d : Decl) : Bool :=
  ds.any fun u => u.key == d.key

private def remember (ds : List Decl) (d : Decl) : List Decl :=
  if containsDecl ds d then ds else d :: ds

private def usage (usedRev : List Decl) : String :=
  let usedRev := usedRev.filter (·.key != .completion)
  let opts := if usedRev.isEmpty then "[OPTIONS]"
              else String.intercalate " " (usedRev.reverse.map Decl.label)
  "\n\nUsage: executable " ++ opts ++ " [INPUT]"

private def smartUsage (usedRev : List Decl) (input : Option String) : String :=
  if input.isNone then usage usedRev
  else "\n\nUsage: executable " ++ String.join ((usedRev.filter (·.key != .completion)).reverse.map fun d => d.label ++ " ") ++ "<INPUT>"

private def bad {α : Type} (msg : String) : Result α :=
  .error (2, "", "error: " ++ msg ++ "\n\nFor more information, try '--help'.\n")

private def missing {α : Type} (d : Decl) : Result α :=
  let possible := if d.key == .completion then "\n  [possible values: bash, elvish, fish, powershell, zsh]" else ""
  bad ("a value is required for '" ++ d.label ++ "' but none was supplied" ++ possible)

-- Jaro similarity for clap-style long name and enum-value suggestions.
private def similarity (xs : List Char) (a : Nat) (ys : List Char) : Float :=
  let b := ys.length
  if a == 0 || b == 0  then 0
  else
    let radius := max a b / 2 - 1
    let allY := ys.zipIdx
    let (revHits, unused) := xs.zipIdx.foldl (init := (([] : List Char), allY)) fun
      (hits, free) (x, i) =>
        match free.find? (fun (y, j) => x == y && i <= j + radius && j <= i + radius) with
        | none => (hits, free)
        | some hit => (x :: hits, free.erase hit)
    let m := revHits.length
    if m == 0 then 0
    else
      let yHits := (allY.filter (fun p => !unused.contains p)).map Prod.fst
      let transpositions := (revHits.reverse.zip yHits).countP (fun (x,y) => x != y) / 2
      let f := fun (n : Nat) => (UInt64.ofNat n).toFloat
      (f m / f a + f m / f b + f (m-transpositions) / f m) / 3

private def suggestion (name : String) : Option Decl :=
  let xs := name.toList
  let a := xs.length
  let start : Option Decl × Float := (none, 0.7)
  (decls.foldl (init := start) fun best d =>
    let q := similarity xs a d.name.toList
    if best.2 < q || (best.1.isSome && best.2 == q) then (some d, q) else best).1

private def unknown {α : Type} (s : ScanState) (arg : String) (hint : Option Decl) : Result α :=
  let (tip, used) := match hint with
    | some d => ("a similar argument exists: '--" ++ d.name ++ "'", remember s.usedRev d)
    | none => ("to pass '" ++ arg ++ "' as a value, use '-- " ++ arg ++ "'", s.usedRev)
  bad ("unexpected argument '" ++ arg ++ "' found\n\n  tip: " ++ tip ++ (if arg.startsWith "--" then smartUsage used s.input else usage []))

private def splitEq (v : String) : String × Option String :=
  let (name, rest) := v.toList.span (fun c => c != '=')
  (String.ofList name, match rest with
    | [] => none
    | _ :: cs => some (String.ofList cs))

private def accept (s : ScanState) (d : Decl) (v : String) : Result ScanState :=
  if d.arity != .many && containsDecl s.usedRev d then
    bad ("the argument '" ++ d.label ++ "' cannot be used multiple times" ++
         usage [])
  else
    let s := { s with usedRev := remember s.usedRev d }
    match d.key with
    | .help => .error (0, helpText, "")
    | .version => .error (0, versionText, "")
    | .completion =>
      if v.isEmpty then missing d else
      if Fblog.Completion.scripts.any (fun (k,_) => k == v) then .ok {s with complete := some v}
      else
        let best := Fblog.Completion.scripts.foldl (init := ((none : Option String), (0.7 : Float))) fun best (nm,_) =>
          let score := similarity v.toList v.length nm.toList
          if score > best.2 || (best.1.isSome && score == best.2) then (some nm,score) else best
        let hint := (best.1.map fun nm => "\n\n  tip: a similar value exists: '" ++ nm ++ "'").getD ""
        bad ("invalid value '" ++ v ++ "' for '" ++ d.label ++ "'\n  [possible values: bash, elvish, fish, powershell, zsh]" ++ hint)
    | .configFile => .ok { s with config := some v }
    | .mapLevel =>
      match splitEq v with
      | (k, some value) => .ok (s.edit fun o => { o with levelMap := (k, value) :: o.levelMap })
      | _ => bad ("invalid value '" ++ v ++ "' for '" ++ d.label ++ "': missing '='")
    | .additional => .ok (s.edit fun o => { o with additional := v :: o.additional })
    | .messageKey => .ok (s.edit fun o => { o with messageKeys := v :: o.messageKeys })
    | .timeKey => .ok (s.edit fun o => { o with timeKeys := v :: o.timeKeys })
    | .levelKey => .ok (s.edit fun o => { o with levelKeys := v :: o.levelKeys })
    | .printLua => .ok (s.edit fun o => { o with printLua := true })
    | .dumpAll => .ok (s.edit fun o => { o with dumpAll := true })
    | .excluded => .ok (s.edit fun o => { o with excluded := v :: o.excluded, dumpAll := true })
    | .withPrefix => .ok (s.edit fun o => { o with withPrefix := true })
    | .filter => .ok (s.edit fun o => { o with filter := some v })
    | .noImplicit => .ok (s.edit fun o => { o with noImplicit := true })
    | .mainFmt => .ok (s.edit fun o => { o with mainFmt := v })
    | .additionalFmt => .ok (s.edit fun o => { o with additionalFmt := v })
    | .substitute => .ok (s.edit fun o => { o with substitute := true })
    | .contextKey => .ok (s.edit fun o => { o with contextKey := some v, substitute := true })
    | .placeholderFormat =>
      .ok (s.edit fun o => { o with placeholderFormat := some v, substitute := true })

private inductive Mode where
  | normal
  | literal
  | need (d : Decl)

private abbrev Next := Result (ScanState × Mode)

private def acceptNext (s : ScanState) (d : Decl) (v : String) : Next :=
  (accept s d v).map fun s' => (s', .normal)

private def positional (s : ScanState) (mode : Mode) (v : String) : Next :=
  if s.input.isSome then bad ("unexpected argument '" ++ v ++ "' found" ++ usage [])
  else .ok ({ s with input := some v }, mode)

private def longOpt (s : ScanState) (body : String) : Next :=
  let (name, value) := splitEq body
  match decls.find? (fun d => d.name == name) with
  | none => unknown s ("--" ++ name) (suggestion name)
  | some d =>
    match value with
    | some v =>
      if d.arity == .flag then
        bad ("unexpected value '" ++ v ++ "' for '" ++ d.label ++
             "' found; no more were expected" ++ usage [d])
      else acceptNext s d v
    | none => if d.arity == .flag then acceptNext s d "" else .ok (s, .need d)

private def shortOpts (s : ScanState) : List Char → Next
  | [] => .ok (s, .normal)
  | c :: cs =>
    match decls.find? (fun d => d.short == some c) with
    | none => unknown s ("-" ++ String.singleton c) none
    | some d =>
      if d.arity == .flag then do
        let s' ← accept s d ""
        shortOpts s' cs
      else
        match cs with
        | [] => .ok (s, .need d)
        | '=' :: rest => acceptNext s d (String.ofList rest)
        | _ => acceptNext s d (String.ofList cs)

private def step (s : ScanState) (mode : Mode) (arg : String) : Next :=
  match mode with
  | .need d =>
    match arg.toList with
    | '-' :: '-' :: c :: cs =>
      let name := (splitEq (String.ofList (c :: cs))).1
      if decls.any (·.name == name) then missing d else unknown s ("--" ++ name) (suggestion name)
    | '-' :: c :: _ =>
      if c == '-' || decls.any (·.short == some c) then missing d
      else unknown s ("-" ++ String.singleton c) none
    | _ => acceptNext s d arg
  | .literal => positional s .literal arg
  | .normal =>
    match arg.toList with
    | ['-', '-'] => .ok (s, .literal)
    | '-' :: '-' :: cs => longOpt s (String.ofList cs)
    | '-' :: c :: cs => shortOpts s (c :: cs)
    | _ => positional s .normal arg

private def conflict (s : ScanState) : Option String :=
  match s.usedRev.reverse.filter (fun d => d.key == .additional || d.key == .excluded) with
  | earlier :: later :: _ =>
    some ("the argument '" ++ earlier.label ++ "' cannot be used with '" ++ later.label ++ "'" ++
      smartUsage (s.usedRev.filter fun d => d.key != later.key) s.input)
  | _ => none

private def completionExit (s : ScanState) : Option (UInt32 × String × String) := do
  let k ← s.complete
  let (_,script) ← Fblog.Completion.scripts.find? (·.1 == k)
  return (0,script,"Generating completion file for " ++ k ++ "...\n")

private def scan (s : ScanState) (mode : Mode) : List String → Result Parsed
  | [] =>
    match mode with
    | .need d => missing d
    | _ => if let some msg := conflict s then bad msg else
        if let some result := completionExit s then .error result else .ok s.finish
  | a :: as => do
    let (s', mode') ← step s mode a
    scan s' mode' as

/-- Parse argv without argv[0]. An early exit (including help/version) carries
    exactly the exit status, stdout, and stderr to use at the program boundary. -/
def parse (args : List String) : Except (UInt32 × String × String) Parsed :=
  scan {} .normal args

private theorem scan_merge_defaults (args : List String) (s : ScanState) (mode : Mode)
    (p : Parsed) (h : scan s mode args = .ok p) : merge ({} : Opts) p = p.opts := by
  induction args generalizing s mode with
  | nil =>
    cases mode <;> cases hc : conflict s <;> cases he : completionExit s <;> simp [scan, hc, he, missing, bad] at h <;> subst p <;> rfl
  | cons a rest ih =>
    cases hs : step s mode a with
    | error e =>
      simp [scan, hs, Bind.bind, Except.bind] at h
    | ok next =>
      rcases next with ⟨s', mode'⟩
      exact ih s' mode' (by simpa [scan, hs, Bind.bind, Except.bind] using h)

/-- The ready-to-use options are the same overlay that configuration loading
    applies, in this case applied to the built-in defaults. -/
theorem merge_defaults {args : List String} {p : Parsed} (h : parse args = .ok p) :
    merge ({} : Opts) p = p.opts :=
  scan_merge_defaults args {} .normal p h

end Fblog.Cli
