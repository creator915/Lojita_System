import Fine.Types
import Fine.Help
namespace Fine.Cli

open Fine.Types

-- Syntax only. Numbers, exit-code lists, parameter ranges, policies, etc.
-- are interpreted by the planner, not by the argv parser.
private structure Opt where
  key : String
  short : Option Char
  params : List String
  repeated : Bool
  hyphens : Bool
  choices : List String

private def opt (key : String) (short : Option Char := none) (params : List String := [])
    (repeated : Bool := false) (hyphens : Bool := false) (choices : List String := []) : Opt :=
  ⟨key, short, params, repeated, hyphens, choices⟩

private def grammar : List Opt := [
  opt "warmup" (some 'w') ["NUM"],
  opt "min-runs" (some 'm') ["NUM"],
  opt "max-runs" (some 'M') ["NUM"],
  opt "runs" (some 'r') ["NUM"],
  opt "setup" (some 's') ["CMD"],
  opt "prepare" (some 'p') ["CMD"] (repeated := true),
  opt "conclude" (some 'C') ["CMD"] (repeated := true),
  opt "cleanup" (some 'c') ["CMD"],
  opt "parameter-scan" (some 'P') ["VAR", "MIN", "MAX"] (hyphens := true),
  opt "parameter-step-size" (some 'D') ["DELTA"],
  opt "parameter-list" (some 'L') ["VAR", "VALUES"] (repeated := true) (hyphens := true),
  opt "reference" none ["CMD"],
  opt "reference-name" none ["CMD"],
  opt "shell" (some 'S') ["SHELL"],
  opt "no-shell" (some 'N'),
  opt "ignore-failure" (some 'i'),
  opt "style" none ["TYPE"] (choices := ["auto", "basic", "full", "nocolor", "color", "none"]),
  opt "sort" none ["METHOD"] (choices := ["auto", "command", "mean-time"]),
  opt "time-unit" (some 'u') ["UNIT"] (choices := ["microsecond", "millisecond", "second"]),
  opt "export-asciidoc" none ["FILE"],
  opt "export-csv" none ["FILE"],
  opt "export-json" none ["FILE"],
  opt "export-markdown" none ["FILE"],
  opt "export-orgmode" none ["FILE"],
  opt "show-output",
  opt "output" none ["WHERE"] (repeated := true),
  opt "input" none ["WHERE"],
  opt "command-name" (some 'n') ["NAME"] (repeated := true),
  opt "help" (some 'h'),
  opt "version" (some 'V')
]

private def byLong (s : String) : Option Opt :=
  grammar.find? fun o => o.key == s && o.key != "no-shell"

private def byShort (c : Char) : Option Opt :=
  grammar.find? fun o => o.short == some c

private def Opt.label (o : Opt) : String :=
  if o.key == "no-shell" then "-N"
  else if o.key == "ignore-failure" then "--ignore-failure[=<MODE>]"
  else String.intercalate " " (("--" ++ o.key) :: o.params.map (fun p => "<" ++ p ++ ">"))

-- Keep occurrences separate (in particular, each -L has its own pair).
-- Reverse accumulators make adding a command or an option group constant time.
private structure Seen where
  commands : List String := []
  groups : List (Opt × List String) := []

-- Only distinct options participate in usage and conflict checks. Their
-- order is that of first occurrence, irrespective of how many -L/-p/-n
-- groups were supplied.
private def Seen.opts (s : Seen) : List Opt :=
  let rev := s.groups.reverse.foldl (fun (seen : List Opt) (o, _) =>
    if seen.any (fun a => a.key == o.key) then seen else o :: seen) []
  rev.reverse

private def Seen.has (s : Seen) (key : String) : Bool :=
  s.groups.any fun p => p.1.key == key

private def commandDoc := "<command>..."
private def genericUsage := "Usage: executable [OPTIONS] " ++ commandDoc

private def dependencies : List (String × String) :=
  [("parameter-step-size", "parameter-scan"), ("reference-name", "reference")]

private def missingFor (opts : List Opt) : List Opt :=
  let keys := opts.map Opt.key
  keys.eraseDups.filterMap fun k => do
    let dep ← dependencies.lookup k
    if !keys.contains dep then byLong dep else none

private def usage (opts : List Opt) : String :=
  let labels := ((missingFor opts ++ opts).map Opt.label).eraseDups
  "Usage: executable " ++ String.intercalate " " (labels ++ [commandDoc])

private def err (reason : String) : CliExit :=
  {code := 2, stderr := "error: " ++ reason ++ "\n\nFor more information, try '--help'.\n"}

-- Rank possible corrections by Jaro similarity. Match inside an index window,
-- then compare the two orders of the matched characters. Exact fractions avoid
-- machine-float differences at the suggestion threshold and in tie breaks.
private def similarity (xs ys : List Char) : Nat × Nat := Id.run do
  let n := xs.length
  let m := ys.length
  if n == 0 || m == 0 || n >= 10*m || m >= 10*n then return (0, 1)
  let radius := max n m / 2 - 1
  let pool := ys.zipIdx
  let (free, rev) := xs.zipIdx.foldl (fun (st : List (Char × Nat) × List Char) (x, i) =>
    match st.1.find? (fun (y, j) => x == y && i <= j+radius && j <= i+radius) with
    | none => st
    | some p => (st.1.erase p, x :: st.2)) (pool, [])
  let a := rev.length
  if a == 0 then return (0, 1)
  let other := (pool.filter (fun p => !free.contains p)).map Prod.fst
  let diff := (rev.reverse.zip other).countP fun (x, y) => x != y
  return (a*a*(n+m) + (a - diff/2)*n*m, 3*n*m*a)

private def suggest (s : String) (candidates : List String) : Option String :=
  let xs := s.toList
  let (_, _, best) := candidates.foldl (fun (st : Nat × Nat × Option String) cand =>
    let (p, q) := similarity xs cand.toList
    if 10*p > 7*q && p*st.2.1 >= st.1*q then (p, q, some cand) else st) (0, 1, none)
  best

private def unknown (s : Seen) (flag : String) (longKey : Option String := none) : CliExit := Id.run do
  let head := "unexpected argument '" ++ flag ++ "' found\n\n  tip: "
  if let some k := longKey then
    let candidates := (grammar.filter (fun o => o.key != "no-shell")).map Opt.key
    if let some cand := (suggest k candidates).bind byLong then
      return err (head ++ "a similar argument exists: '--" ++ cand.key ++ "'\n\n" ++
        usage (s.opts ++ [cand]))
  let help := if longKey.isNone || (s.commands.isEmpty && s.groups.isEmpty) then genericUsage else
    "Usage: executable " ++ String.intercalate " " (((s.opts.map Opt.label).eraseDups) ++ [commandDoc])
  return err (head ++ "to pass '" ++ flag ++ "' as a value, use '-- " ++ flag ++ "'\n\n" ++ help)

private def possible (o : Opt) : String :=
  if o.choices.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " o.choices ++ "]"

private def missingValue (doc : String) : String :=
  "a value is required for '" ++ doc ++ "' but none was supplied"

private def wrongCount (o : Opt) (supplied : Nat) : CliExit :=
  if supplied == 0 then err (missingValue o.label ++ possible o)
  else err (toString o.params.length ++ " values required for '" ++ o.label ++ "' but " ++
    toString supplied ++ (if supplied == 1 then " was" else " were") ++ " provided\n\n" ++ genericUsage)

private def invalidValue (o : Opt) (v : String) : CliExit :=
  if v.isEmpty then err (missingValue o.label ++ possible o)
  else
    let tip := match suggest v o.choices with
      | none => ""
      | some hint => "\n\n  tip: a similar value exists: '" ++ hint ++ "'"
    err ("invalid value '" ++ v ++ "' for '" ++ o.label ++ "'" ++ possible o ++ tip)

private def putGroup (s : Seen) (o : Opt) (vs : List String) : Except CliExit Seen := do
  if !o.repeated && s.has o.key then
    throw (err ("the argument '" ++ o.label ++ "' cannot be used multiple times\n\n" ++ genericUsage))
  if !o.choices.isEmpty then
    if let some bad := vs.find? (fun v => !o.choices.contains v) then
      throw (invalidValue o bad)
  return {s with groups := (o, vs) :: s.groups}

private def switches (s : Seen) (o : Opt) (isLong : Bool) : Except CliExit Seen :=
  if o.key == "help" then .error {code := 0, stdout := Fine.Help.help isLong}
  else if o.key == "version" then .error {code := 0, stdout := "hyperfine 1.20.0\n"}
  else putGroup s o []

private inductive Mode where
  | normal
  | literal
  | need (option : Opt) (left : Nat) (rev : List String)

private abbrev State := Seen × Mode

private def accept (s : Seen) (o : Opt) (left : Nat) (rev : List String) (v : String) :
    Except CliExit State :=
  if left <= 1 then do return (← putGroup s o (v :: rev).reverse, .normal)
  else .ok (s, .need o (left-1) (v :: rev))

private def start (s : Seen) (o : Opt) (value : Option String) (isLong : Bool) : Except CliExit State := do
  if o.key == "ignore-failure" then
    return (← putGroup s o [value.getD "all-non-zero"], .normal)
  if o.params.isEmpty then
    if let some v := value then
      throw (err ("unexpected value '" ++ v ++ "' for '" ++ o.label ++
        "' found; no more were expected\n\n" ++ usage (s.opts ++ [o])))
    return (← switches s o isLong, .normal)
  match value with
  | none => return (s, .need o o.params.length [])
  | some v => if o.params.length > 1 then throw (wrongCount o 1) else accept s o o.params.length [] v

private def shortName (c : Char) : String := "-" ++ String.singleton c

private def attached : List Char → Option String
  | [] => none
  | '=' :: cs => some (String.ofList cs)
  | cs => some (String.ofList cs)

-- A short bundle is read left-to-right. A value-taking option owns its
-- remaining suffix. With -i only '=' introduces an attached value.
private def shorts (before cur : Seen) : List Char → Except CliExit State
  | [] => .ok (cur, .normal)
  | c :: cs => do
    let some o := byShort c | throw (unknown before (shortName c))
    if o.key == "ignore-failure" then
      match cs with
      | '=' :: vs => start cur o (some (String.ofList vs)) false
      | _ => shorts before (← putGroup cur o ["all-non-zero"]) cs
    else if o.params.isEmpty then shorts before (← switches cur o false) cs
    else start cur o (attached cs) false

private inductive Token where
  | endFlags
  | long (key : String) (value : Option String)
  | short (first : Char) (rest : List Char)
  | word

private def token (s : String) : Token :=
  match s.toList with
  | ['-', '-'] => .endFlags
  | '-' :: '-' :: cs =>
    .long (String.ofList (cs.takeWhile (· != '='))) (attached (cs.dropWhile (· != '=')))
  | '-' :: c :: cs => .short c cs
  | _ => .word

private def positional (s : Seen) (mode : Mode) (v : String) : Except CliExit State :=
  if v.isEmpty then .error (err (missingValue commandDoc))
  else .ok ({s with commands := v :: s.commands}, mode)

private def step (st : State) (arg : String) : Except CliExit State :=
  let (s, mode) := st
  match mode with
  | .literal => positional s .literal arg
  | .normal =>
    match token arg with
    | .endFlags => .ok (s, .literal)
    | .word => positional s .normal arg
    | .short c cs => shorts s s (c :: cs)
    | .long k v =>
      match byLong k with
      | none => .error (unknown s ("--" ++ k) k)
      | some o => start s o v true
  | .need o left rev =>
    let takeIt := accept s o left rev arg
    if o.hyphens then takeIt
    else
      let missing := wrongCount o rev.length
      match token arg with
      | .word => takeIt
      | .endFlags => .error missing
      | .long k _ =>
        .error (if (byLong k).isNone then unknown s ("--" ++ k) k else missing)
      | .short c _ =>
        .error (if (byShort c).isNone then unknown s (shortName c) else missing)

private def conflictPairs : List (String × String) := [
  ("runs", "min-runs"), ("runs", "max-runs"),
  ("no-shell", "shell"), ("parameter-list", "parameter-scan"), ("parameter-list", "parameter-step-size"),
  ("show-output", "style"), ("show-output", "output")
]

private def conflicts (x y : String) : Bool :=
  conflictPairs.contains (x, y) || conflictPairs.contains (y, x)

private def conflictError (opts : List Opt) : Option CliExit := do
  let o ← opts.find? fun a => opts.any fun b => conflicts a.key b.key
  let bad := (opts.filter (fun b => conflicts o.key b.key)).map Opt.label |>.eraseDups
  let body := match bad with
    | [b] => " with '" ++ b ++ "'"
    | bs => " with:\n  " ++ String.intercalate "\n  " bs
  return err ("the argument '" ++ o.label ++ "' cannot be used" ++ body ++ "\n\n" ++
    usage (opts.filter fun b => !conflicts o.key b.key))

private def finish (s : Seen) : Except CliExit Raw := do
  let opts := s.opts
  if let some e := conflictError opts then throw e
  let missing := (missingFor opts).map Opt.label ++ (if s.commands.isEmpty then [commandDoc] else [])
  if !missing.isEmpty then
    throw (err ("the following required arguments were not provided:\n  " ++
      String.intercalate "\n  " missing ++ "\n\n" ++ usage opts))
  return {commands := s.commands.reverse, options := s.groups.reverse.map (fun (o, vs) => (o.key, vs))}

-- The input excludes argv[0]. Informational exits and parser diagnostics
-- carry both their exit code and stream routing in CliExit.
def parse (args : List String) : Except CliExit Raw := do
  let (s, mode) ← args.foldlM step (({} : Seen), .normal)
  match mode with
  | .need o _ rev => throw (wrongCount o rev.length)
  | _ => finish s

end Fine.Cli
