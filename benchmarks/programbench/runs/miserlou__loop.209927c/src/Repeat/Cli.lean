import Repeat.Types
namespace Repeat.Cli

open Repeat.Types

private abbrev Validator := String → String → Option String

private def versionLine := "loop 0.6.1"

private def synopsis := "[FLAGS] [OPTIONS] [input]..."

private def helpText (prog : String) : String :=
  String.intercalate "\n"
    [ versionLine
    , "Rich Jones <miserlou@gmail.com>"
    , "UNIX's missing `loop` command"
    , ""
    , "USAGE:"
    , "    " ++ prog ++ " " ++ synopsis
    , ""
    , "FLAGS:"
    , "    -D, --error-duration    Exit with timeout error code on duration"
    , "    -h, --help              Prints help information"
    , "    -l, --only-last         Only print the output of the last execution of the command"
    , "    -i, --stdin             Read from standard input"
    , "        --summary           Provide a summary"
    , "    -C, --until-changes     Keep going until the output changes"
    , "    -f, --until-fail        Keep going until the command exit status is non-zero"
    , "    -S, --until-same        Keep going until the output changes"
    , "    -s, --until-success     Keep going until the command exit status is zero"
    , "    -V, --version           Prints version information"
    , ""
    , "OPTIONS:"
    , "    -b, --count-by <count_by>                Amount to increment the counter by [default: 1]"
    , "    -e, --every <every>                      How often to iterate. ex., 5s, 1h1m1s1ms1us [default: 1us]"
    , "        --for <ffor>                         A comma-separated list of values, placed into 4ITEM. ex., red,green,blue"
    , "    -d, --for-duration <for_duration>        Keep going until the duration has elapsed (example 1m30s)"
    , "    -n, --num <num>                          Number of iterations to execute"
    , "    -o, --offset <offset>                    Amount to offset the initial counter by [default: 0]"
    , "    -c, --until-contains <until_contains>    Keep going until the output contains this string"
    , "    -r, --until-error <until_error>          Keep going until the command exit status is the value given"
    , "    -m, --until-match <until_match>          Keep going until the output matches this regular expression"
    , "    -t, --until-time <until_time>            Keep going until a future time, ex. \"2018-04-20 04:20:00\" (Times in UTC.)"
    , ""
    , "ARGS:"
    , "    <input>...    The command to be looped"
    , "" ]

-- One table controls lookup, canonical names supplied to the caller, updates
-- of the options record, and the order and spelling of diagnostic arguments.
private inductive Flag where
  | errorDuration | onlyLast | fromStdin | summary | changes | onFail | same | onSuccess

private def Flag.set (o : Options) : Flag → Options
  | .errorDuration => { o with errorDuration := true }
  | .onlyLast => { o with onlyLast := true }
  | .fromStdin => { o with fromStdin := true }
  | .summary => { o with summary := true }
  | .changes => { o with changes := true }
  | .onFail => { o with onFail := true }
  | .same => { o with same := true }
  | .onSuccess => { o with onSuccess := true }

private inductive Field where
  | countBy | every | forList | duration | num | offset | containsText | errorCode | matchText | untilTime

private def Field.set (o : Options) (v : String) : Field → Options
  | .countBy => { o with countBy := v }
  | .every => { o with every := v }
  | .forList => { o with forList := some v }
  | .duration => { o with duration := some v }
  | .num => { o with num := some v }
  | .offset => { o with offset := v }
  | .containsText => { o with containsText := some v }
  | .errorCode => { o with errorCode := some v }
  | .matchText => { o with matchText := some v }
  | .untilTime => { o with untilTime := some v }

private def Field.fallback : Field → Option String
  | .countBy => some "1"
  | .offset => some "0"
  | .every => some "1us"
  | _ => none

private inductive Action where
  | flag (field : Flag)
  | value (metavar : String) (field : Field)
  | help
  | version

private structure Switch where
  name : String
  short : Option Char
  action : Action

private def switches : List Switch :=
  [ ⟨"count-by", some 'b', .value "count_by" .countBy⟩
  , ⟨"error-duration", some 'D', .flag .errorDuration⟩
  , ⟨"every", some 'e', .value "every" .every⟩
  , ⟨"for", none, .value "ffor" .forList⟩
  , ⟨"for-duration", some 'd', .value "for_duration" .duration⟩
  , ⟨"help", some 'h', .help⟩
  , ⟨"num", some 'n', .value "num" .num⟩
  , ⟨"offset", some 'o', .value "offset" .offset⟩
  , ⟨"only-last", some 'l', .flag .onlyLast⟩
  , ⟨"stdin", some 'i', .flag .fromStdin⟩
  , ⟨"summary", none, .flag .summary⟩
  , ⟨"until-changes", some 'C', .flag .changes⟩
  , ⟨"until-contains", some 'c', .value "until_contains" .containsText⟩
  , ⟨"until-error", some 'r', .value "until_error" .errorCode⟩
  , ⟨"until-fail", some 'f', .flag .onFail⟩
  , ⟨"until-match", some 'm', .value "until_match" .matchText⟩
  , ⟨"until-same", some 'S', .flag .same⟩
  , ⟨"until-success", some 's', .flag .onSuccess⟩
  , ⟨"until-time", some 't', .value "until_time" .untilTime⟩
  , ⟨"version", some 'V', .version⟩ ]

private def Switch.label (k : Switch) : String :=
  match k.action with
  | .value var _ => "--" ++ k.name ++ " <" ++ var ++ ">"
  | _ => "--" ++ k.name

private def Switch.isOption (k : Switch) : Bool :=
  match k.action with
  | .value .. => true
  | _ => false

private def usage (prog : String) (names : List String) : String :=
  let selected := (switches.filter fun k => names.contains k.name).map Switch.label
  let tailText := if selected.isEmpty then synopsis else String.intercalate " " selected
  prog ++ " " ++ tailText

private def diagnostic (prog : String) (names : List String) (msg : String) : Parsed :=
  .done 1 "" ("error: " ++ msg ++ "\n\nUSAGE:\n    " ++ usage prog names ++
    "\n\nFor more information try --help\n")

-- Rank long-name suggestions by ordered character matches in a sliding
-- window, with a bonus for a shared prefix (Jaro-Winkler). Scores are kept
-- as ratios, so the comparison does not require floating-point arithmetic.
private abbrev Marked := List (Char × Bool)

private def markFirst (c : Char) (lo hi : Nat) : Marked → Option Marked
  | [] => none
  | (d, used) :: rest =>
    if hi == 0 then none
    else if lo == 0 && !used && c == d then some ((d, true) :: rest)
    else (markFirst c (lo - 1) (hi - 1) rest).map (fun ds => (d, used) :: ds)

private def matchChars (radius i : Nat) (marked : Marked) (rev : List Char) :
    List Char → List Char × Marked
  | [] => (rev.reverse, marked)
  | c :: cs =>
    match markFirst c (i - radius) (i + radius + 1) marked with
    | some marked' => matchChars radius (i + 1) marked' (c :: rev) cs
    | none => matchChars radius (i + 1) marked rev cs

private def differences : List Char → List Char → Nat
  | c :: cs, d :: ds => (if c == d then 0 else 1) + differences cs ds
  | _, _ => 0

private def prefixLen : Nat → List Char → List Char → Nat
  | n + 1, c :: cs, d :: ds => if c == d then prefixLen n cs ds + 1 else 0
  | _, _, _ => 0

private def similarity (a b : List Char) : Nat × Nat :=
  let la := a.length
  let lb := b.length
  let radius := max la lb / 2 - 1
  let (aMatches, marked) := matchChars radius 0 (b.map fun c => (c, false)) [] a
  let m := aMatches.length
  if m == 0 then (0, 1)
  else
    let bMatches := marked.filterMap (fun (c, used) => if used then some c else none)
    let misses := differences aMatches bMatches
    let den := 6 * m * la * lb
    let num := 2 * m * m * (la + lb) + (2 * m - misses) * la * lb
    if 10 * num > 7 * den then
      (10 * num + prefixLen 4 a b * (den - num), 10 * den)
    else (num, den)

private def suggestion (name : String) : Option Switch := Id.run do
  let chars := name.toList
  let mut best := (4, 5)
  let mut result := none
  let candidates := switches.filter Switch.isOption ++ switches.filter (!·.isOption)
  for k in candidates do
    let (n, d) := similarity chars k.name.toList
    if n * 5 > 4 * d && n * best.2 ≥ best.1 * d then
      best := (n, d)
      result := some k
  return result

private structure Seen where
  key : Switch
  value : Option String

private structure Scan where
  revSeen : List Seen := []
  revInput : List String := []

private def Scan.push (s : Scan) (k : Switch) (v : Option String) : Scan :=
  { s with revSeen := ⟨k, v⟩ :: s.revSeen }

private def unexpected (prog word : String) (s : Scan) (hint : Option Switch) : Parsed :=
  let seen := s.revSeen.map (·.key.name)
  let msg := "Found argument '" ++ word ++ "' which wasn't expected, or isn't valid in this context"
  match hint with
  | none => diagnostic prog seen msg
  | some k =>
    let esc := String.singleton (Char.ofNat 27)
    let hintText := "\n\tDid you mean " ++ esc ++ "[32m--" ++ esc ++ "[0m" ++ esc ++
      "[32m" ++ k.name ++ esc ++ "[0m?"
    diagnostic prog (k.name :: seen) (msg ++ hintText)

private def readLong (prog : String) (s : Scan) (cs : List Char) : Except Parsed Scan :=
  let name := String.ofList (cs.takeWhile (· != '='))
  match switches.find? (fun k => k.name == name) with
  | none => .error (unexpected prog ("--" ++ name) s (suggestion name))
  | some k =>
    match k.action with
    | .help => .error (.done 0 (helpText prog) "")
    | .version => .error (.done 0 (versionLine ++ "\n") "")
    | .flag _ => .ok (s.push k none)
    | .value .. =>
      match cs.dropWhile (· != '=') with
      | [] => .ok (s.push k none)
      | _ :: tail => .ok (s.push k (some (String.ofList (tail.dropWhile (· == '=')))))

private def readShort (prog : String) (s : Scan) : List Char → Except Parsed Scan
  | [] => .ok s
  | c :: cs =>
    match switches.find? (fun k => k.short == some c) with
    | none => .error (unexpected prog ("-" ++ String.singleton c) s none)
    | some k =>
      match k.action with
      | .help => .error (.done 0 (helpText prog) "")
      | .version => .error (.done 0 (versionLine ++ "\n") "")
      | .flag _ => readShort prog (s.push k none) cs
      | .value .. =>
        match cs with
        | [] => .ok (s.push k none)
        | '=' :: tail => .ok (s.push k (some (String.ofList (tail.dropWhile (· == '=')))))
        | _ => .ok (s.push k (some (String.ofList cs)))

private def readPlain (s : Scan) (arg : String) : Scan :=
  match s.revSeen with
  | ⟨k, none⟩ :: rest =>
    if k.isOption then { s with revSeen := ⟨k, some arg⟩ :: rest }
    else { s with revInput := arg :: s.revInput }
  | _ => { s with revInput := arg :: s.revInput }

private def withDefaults (seen : List Seen) : List Seen :=
  seen ++ switches.filterMap fun k =>
    match k.action with
    | .value _ f =>
      if seen.any (fun a => a.key.name == k.name) then none
      else f.fallback.map (fun v => ⟨k, some v⟩)
    | _ => none

private def finish (prog : String) (validate : Validator) (s : Scan) (trailing : List String) :
    Parsed := Id.run do
  let all := withDefaults s.revSeen.reverse
  let names := all.map (·.key.name)
  let mut opts : Options := { input := s.revInput.reverse ++ trailing }
  for a in all do
    if let .value _ f := a.key.action then
      let present := all.any (fun b => b.key.name == a.key.name && b.value.isSome)
      if !present && f.fallback.isNone then
        return diagnostic prog names ("The argument '" ++ a.key.label ++
            "' requires a value but none was supplied")
      if let some v := a.value then
        if let some why := validate a.key.name v then
          return .done 1 "" ("error: Invalid value for '" ++ a.key.label ++ "': " ++ why ++ "\n")
  let mut processed : List String := []
  for a in all do
    let k := a.key
    if processed.contains k.name then
      return diagnostic prog names ("The argument '" ++ k.label ++
        "' was provided more than once, but cannot be used multiple times")
    processed := k.name :: processed
    match k.action with
    | .value _ f =>
      let v := a.value.getD (f.fallback.getD "")
      opts := Field.set opts v f
    | .flag f => opts := Flag.set opts f
    | .help => return .done 0 (helpText prog) ""
    | .version => return .done 0 (versionLine ++ "\n") ""
  return .run opts

private def scanArgs (prog : String) (validate : Validator) (s : Scan) : List String → Parsed
  | [] => finish prog validate s []
  | arg :: rest =>
    if arg == "--" then finish prog validate s rest
    else
      let step := match arg.toList with
        | '-' :: '-' :: tail => readLong prog s (tail.dropWhile (· == '-'))
        | '-' :: c :: tail => readShort prog s (c :: tail)
        | _ => .ok (readPlain s arg)
      match step with
      | .error result => result
      | .ok s' => scanArgs prog validate s' rest

/-- Parse argument tokens (not including argv[0]). Informational flags and
unknown names are handled while scanning; value checks are deferred until all
tokens are classified. `--` leaves the remaining tokens untouched as input. -/
def parse (prog : String) (validate : String → String → Option String) (args : List String) :
    Parsed :=
  let base := ((prog.splitOn "/").filter (· != "")).getLast?.getD "loop"
  scanArgs base validate {} args

end Repeat.Cli
