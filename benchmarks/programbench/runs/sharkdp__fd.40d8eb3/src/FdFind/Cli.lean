import FdFind.Types
import FdFind.Help
import FdFind.CliOptions
import FdFind.CliDiag
import FdFind.CliActions
namespace FdFind.Cli
open FdFind.Types FdFind.CliOptions FdFind.CliDiag FdFind.CliActions

private inductive Pending where
  | normal
  | literal
  | value (key : Key)
  | command (key : Key) (reversed : List String)

private structure State where
  cfg : Config := {}
  seen : List Key := []
  pending : Pending := .normal

private def commit (s : State) (k : Key) (cfg : Config) : State :=
  { s with cfg, seen := remember s.seen k }

private def value (s : State) (k : Key) (v : String) : Except Message State := do
  return commit s k (← withValue k v s.cfg)

private def positional (s : State) (v : String) : Except Message State :=
  value s (if s.seen.contains .pattern then .path else .pattern) v

private def finishCmd (s : State) (k : Key) (revWords : List String) : Except Message State :=
  if revWords.isEmpty then .error (missing k) else
    .ok (commit { s with pending := .normal } k { s.cfg with cmd := revWords.reverse, batch := k == .batch })

private def option (s : State) (k : Key) (arg : Option String) (long : Bool) :
    Except Message State := do
  match k.info.mode with
  | .flag =>
    if let some v := arg then throw (unexpectedValue k v s.seen)
    if k == .help then
      throw { code := 0, out := if long then FdFind.Help.longHelp else FdFind.Help.shortHelp }
    if k == .version then throw { code := 0, out := FdFind.Help.version }
    return commit s k (← switchOn k s.cfg)
  | .value _ =>
    match arg with
    | some v => value s k v
    | none => return { s with pending := .value k }
  | .optionalWhen => value s k (arg.getD (if k == .hyperlink then "auto" else "always"))
  | .optionalShell => match arg with
    | some "" => throw (missing k)
    | some sh => value s k sh
    | none => return { s with pending := .value k }
  | .command =>
    if arg == some ";" then throw (missing k)
    return { s with pending := .command k arg.toList }
  | .positional => positional s (arg.getD "")

private def shortOpts (s : State) : List Char → Except Message State
  | [] => .ok s
  | c :: cs => do
    let some k := shortKey? c | throw (unexpected ("-" ++ String.singleton c) none s.seen)
    match k.info.mode with
    | .flag =>
      let t ← option s k none false
      shortOpts t cs
    | _ =>
      let attached := match cs with
        | [] => none
        | '=' :: rest => some (String.ofList rest)
        | rest => some (String.ofList rest)
      option s k attached false

private def longOpt (s : State) (chars : List Char) : Except Message State :=
  let nameChars := chars.takeWhile (· != '=')
  let name := String.ofList nameChars
  match longKey? name with
  | none => .error (unexpected ("--" ++ name) (some name) s.seen)
  | some k =>
    let arg := match chars.drop nameChars.length with
      | [] => none
      | _ :: vs => some (String.ofList vs)
    option s k arg true

private def regularToken (s : State) (word : String) : Except Message State :=
    match word.toList with
    | ['-', '-'] => .ok { s with pending := .literal }
    | '-' :: '-' :: chars => longOpt s chars
    | '-' :: c :: cs => shortOpts s (c :: cs)
    | _ => positional s word

private def token (s : State) (word : String) : Except Message State :=
  match s.pending with
  | .literal => positional s word
  | .command k revWords =>
    if word == ";" then finishCmd s k revWords
    else .ok { s with pending := .command k (word :: revWords) }
  | .value k =>
    if k == .completion && word.startsWith "-" then
      regularToken (commit {s with pending := .normal} k {s.cfg with completion := some ""}) word
    else if k != .andPat && k != .size && word.startsWith "-" && word != "-" then
      match regularToken {s with pending := .normal} word with
      | .error msg => if msg.err.startsWith "error: unexpected argument" then .error msg else .error (missing k)
      | .ok _ => .error (missing k)
    else value { s with pending := .normal } k word
  | .normal => regularToken s word

private def finish (s : State) : Except Message Config := do
  let done ← match s.pending with
    | .command k revWords => finishCmd s k revWords
    | .value .completion => value s .completion ""
    | .value k => throw (missing k)
    | _ => pure s
  validate done.seen
  return inOrder {done.cfg with
    hidden := done.seen.contains .hidden || done.seen.contains .unrestricted
    noIgnore := done.seen.contains .noIgnore || done.seen.contains .unrestricted}

private def readArgs (s : State) : List String → Except Message Config
  | [] => finish s
  | word :: ws =>
    match token s word with
    | .error m => .error m
    | .ok next => readArgs next ws

-- 'args' starts *after* argv[0]. No root is inserted for an implicit search.
def parse (args : List String) : Except Message Config :=
  readArgs {} args

end FdFind.Cli
