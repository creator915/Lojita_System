import LojitaCtx.Posix.Types
namespace Eye.Cli

-- The invocation name (used by Usage) is independent of the package banner.
private def commandName := "executable"
private def versionBanner := "parqeye 0.0.2\n"
private def about := "Command line tool to visualize parquet files"
private def pathDescription := "Path to the parquet file"
private def pathLabel := "<PATH>"

private abbrev Result := Except (UInt32 × String × String) String

private def color (env : List (String × String)) (tty : Bool) : Bool :=
  let get := fun (key : String) => (env.find? (fun kv => kv.1 == key)).map Prod.snd
  let set := fun key => !((get key).getD "").isEmpty
  let cli := get "CLICOLOR"
  if set "NO_COLOR" then false
  else if set "CLICOLOR_FORCE" then true
  else if cli == some "0" then false
  else tty && ((get "TERM").getD "dumb" != "dumb" || cli.isSome || (get "CI").isSome)

private def style (on : Bool) (code s : String) : String :=
  if on then code ++ s ++ "\x1b[0m" else s

private def heading (on : Bool) := style on "\x1b[1m\x1b[4m"
private def literal (on : Bool) := style on "\x1b[1m"
private def valid (on : Bool) := style on "\x1b[32m"
private def invalid (on : Bool) := style on "\x1b[33m"

private def usage (on : Bool) (flag : Option String) : String :=
  let opt := match flag with
    | none => ""
    | some f => literal on f ++ " "
  heading on "Usage:" ++ " " ++ literal on commandName ++ " " ++ opt ++ pathLabel

private def help (on : Bool) : String :=
  let intro := if about.isEmpty then "" else about ++ "\n\n"
  let desc := if pathDescription.isEmpty then "" else "  " ++ pathDescription
  intro ++ usage on none ++ "\n\n" ++
    heading on "Arguments:" ++ "\n  " ++ pathLabel ++ desc ++ "\n\n" ++
    heading on "Options:" ++ "\n  " ++
    literal on "-h" ++ ", " ++ literal on "--help" ++ "     Print help\n  " ++
    literal on "-V" ++ ", " ++ literal on "--version" ++ "  Print version\n"

private def fail (on : Bool) (message : String) (flag : Option String := none)
    (showUsage : Bool := true) : Result :=
  let synopsis := if showUsage then "\n\n" ++ usage on flag else ""
  let diagnostic := style on "\x1b[1m\x1b[31m" "error:" ++ " " ++ message ++ synopsis ++
    "\n\nFor more information, try '" ++ literal on "--help" ++ "'.\n"
  .error (2, "", diagnostic)

-- Jaro similarity as a numerator/denominator pair. Each candidate (help,
-- version) has distinct letters, so every candidate position can take the
-- first in-window occurrence independently of all other positions.
private def score (input : List (Char × Nat)) (size : Nat) (candidate : String) : Nat × Nat :=
  let n := candidate.length
  let radius := max size n / 2 - 1
  let indices := candidate.toList.zipIdx.filterMap fun (c, i) =>
    (input.find? fun (d, j) => c == d && j ≤ i + radius && i ≤ j + radius).map Prod.snd
  let m := indices.length
  if m == 0 then (0, 1) else
    let pairs := indices.zip (indices.mergeSort)
    let swaps := (pairs.filter fun p => p.1 != p.2).length / 2
    (m * m * (size + n) + (m - swaps) * size * n, 3 * size * n * m)

private def suggest (name : List Char) : Option String :=
  let len := name.length
  -- Even seven perfectly ordered matches cannot exceed 0.7 beyond here.
  if len > 70 then none else
    let chars := name.zipIdx
    let (h, d) := score chars len "help"
    let (v, e) := score chars len "version"
    -- For these candidates equality occurs only at m = n, size = 10*n,
    -- no swaps. The binary64 Jaro calculation rounds just above 0.7 there.
    if 10 * h ≥ 7 * d && h * e > v * d then some "--help"
    else if 10 * v ≥ 7 * e then some "--version"
    else none

private def unexpected (on : Bool) (arg : String) (isFlag : Bool)
    (hint : Option String := none) : Result :=
  let bad := invalid on arg
  let message := "unexpected argument '" ++ bad ++ "' found"
  let tip := "\n\n  " ++ valid on "tip:" ++ " "
  let advice := match hint with
    | some flag => tip ++ "a similar argument exists: '" ++ valid on flag ++ "'"
    | none =>
      if isFlag then
        tip ++ "to pass '" ++ bad ++ "' as a value, use '" ++ valid on ("-- " ++ arg) ++ "'"
      else ""
  fail on (message ++ advice) hint

private def longFlag (out err : Bool) (chars : List Char) : Result :=
  let key := chars.takeWhile (· != '=')
  let flag := "--" ++ String.ofList key
  if flag != "--help" && flag != "--version" then
    unexpected err flag true (suggest key)
  else match chars.drop key.length with
    | [] => .error (0, if flag == "--help" then help out else versionBanner, "")
    | _ :: value =>
      fail err ("unexpected value '" ++ invalid err (String.ofList value) ++
        "' for '" ++ literal err flag ++ "' found; no more were expected") (some flag)

private def finish (err : Bool) : Option String → Result
  | none =>
    fail err ("the following required arguments were not provided:\n  " ++ valid err pathLabel)
  | some path =>
    .ok path

-- The first short flag always terminates parsing: either help/version
-- exits immediately or the first unknown scalar is itself the error.
private def scan (out err : Bool) (path : Option String) (trailing : Bool) :
    List String → Result
  | [] => finish err path
  | arg :: rest =>
    match if trailing then [] else arg.toList with
    | ['-', '-'] => scan out err path true rest
    | '-' :: '-' :: key => longFlag out err key
    | '-' :: 'h' :: _ => .error (0, help out, "")
    | '-' :: 'V' :: _ => .error (0, versionBanner, "")
    | '-' :: c :: _ => unexpected err ("-".push c) true
    | _ =>
      if path.isSome then unexpected err arg false
      else scan out err (some arg) trailing rest

-- args does not include argv[0]. Early successful exits use stdout, not stderr.
def parse (args : List String) (env : List (String × String)) (outTTY errTTY : Bool) :
    Except (UInt32 × String × String) String :=
  scan (color env outTTY) (color env errTTY) none false args

end Eye.Cli
