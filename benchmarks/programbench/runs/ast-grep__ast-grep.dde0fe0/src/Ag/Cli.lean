import Std
import Ag.Types
import Ag.CliSpec
import Ag.CliErrors
import Ag.CliHelp
namespace Ag.Cli
open Ag.Types Ag.CliSpec Ag.CliErrors

-- A detached value, unlike one attached with '=', is committed upon seeing
-- the next argument boundary. This affects which parse error takes priority.
private inductive Pending where
  | idle
  | option (arg : Arg) (value : Option String)
  | positions (rev : List String)
  deriving Inhabited

private structure Scope where
  cmd : String
  validLang : String → Bool := fun _ => true
  kvRev : List (String × String) := []
  pathsRev : List String := []
  keys : List String := []
  pending : Pending := .idle
  literal : Bool := false

private def remember (keys : List String) (k : String) :=
  if keys.contains k then keys else keys ++ [k]

private def record (s : Scope) (a : Arg) (v : String) : Except Reply Scope := do
  if !a.many && s.keys.contains a.key then throw (duplicate s.cmd a)
  if a.key == "lang" && !s.validLang v then throw (invalid a.label v (v ++ " is not supported!"))
  if let some e := argError a v then throw e
  return { s with kvRev := (a.key,v) :: s.kvRev, keys := remember s.keys a.key }

private def flush (s : Scope) : Except Reply Scope := do
  match s.pending with
  | .idle => return s
  | .option a none => throw (needValue a.label a.choices)
  | .option a (some v) => record {s with pending := .idle} a v
  | .positions rev =>
    if position s.cmd == .paths && rev.contains "" then throw (needValue "[PATHS]..." [])
    if position s.cmd == .shell then
      if let some e := enumError "[SHELL]" (rev.head?.getD "") shellKinds then throw e
    return {s with pending := .idle, pathsRev := rev ++ s.pathsRev, keys := remember s.keys ""}

private def seenSoFar (s : Scope) : List String :=
  match s.pending with
  | .positions _ => remember s.keys ""
  | .option a (some _) =>
    if !a.many && s.keys.contains a.key then s.keys.filter (· != a.key)
    else remember s.keys a.key
  | _ => s.keys

private def helpReply (cmd : String) (long : Bool) : Reply :=
  {out := Ag.CliHelp.render cmd long}

private def helpPath (cmd : String) : List String → Reply
  | [] => helpReply cmd true
  | w :: ws =>
    if (subcommands cmd).contains w then helpPath (subcontext cmd w) ws
    else failure ("unrecognized subcommand " ++ quoted w) (fullUsage cmd) (cmd != "help" && cmd != "new help")

private def takeOption (s : Scope) (a : Arg) (value : Option String) (long : Bool) : Except Reply Scope := do
  if a.isFlag then
    if let some v := value then throw (extraValue s.cmd s.keys a v)
  let s ← flush s
  if a.key == "help" then throw (helpReply s.cmd long)
  if a.key == "version" then throw {out := "ast-grep 0.42.1\n"}
  if let some v := value then record s a v
  else if let some v := a.optionalValue then record s a v
  else if a.isFlag then record s a "true"
  else return {s with pending := .option a none}

-- Split only at the first '='; all following punctuation is part of the value.
private def splitLong (w : String) : String × Option String :=
  match (w.drop 2).toString.splitOn "=" with
  | [] => ("", none)
  | k :: [] => (k, none)
  | k :: v => (k, some (String.intercalate "=" v))

private def longWord (s : Scope) (w : String) (tail : List String) : Except Reply Scope := do
  let (k,v) := splitLong w
  let some a := arg? s.cmd k
    | throw (unexpectedOpt s.cmd k true (seenSoFar s) tail)
  takeOption s a v true

-- A short value-taking option consumes the entire remainder of its cluster.
private def shortWord (s : Scope) : List Char → Except Reply Scope
  | [] => .ok s
  | c :: cs => do
    let short := String.singleton c
    let some a := short? s.cmd short
      | throw (unexpectedOpt s.cmd short false [] [])
    if a.isFlag then
      let s ← takeOption s a none false
      shortWord s cs
    else if cs.isEmpty then takeOption s a none false
    else
      let v := match cs with | '=' :: rest => String.ofList rest | _ => String.ofList cs
      takeOption s a (some v) false

private def acceptWord (s : Scope) (w : String) : Except Reply Scope := do
  let pos := position s.cmd
  let occupied := (seenSoFar s).contains ""
  if pos == .absent || (pos != .paths && occupied) then throw (unexpectedPos s.cmd w s.literal)
  match s.pending with
  | .positions rev => return {s with pending := .positions (w :: rev)}
  | _ =>
    let s ← flush s
    return {s with pending := .positions [w]}

private def finish (s : Scope) (parents : List Scope) : Except Reply Opts := do
  let s ← flush s
  if s.cmd == "" then
    if s.keys.isEmpty then throw {code := 2, err := Ag.CliHelp.render "" false}
    throw (failure ("'executable' requires a subcommand but one was not provided\n  [subcommands: " ++
      String.intercalate ", " rootCommands ++ "]") (fullUsage ""))
  if let some e := finishError s.cmd s.keys then throw e
  let mut kv := s.kvRev.reverse
  let mut ps := s.pathsRev.reverse
  for p in parents do
    let p ← flush p
    if p.cmd == "new" && ps.isEmpty then ps := p.pathsRev.reverse
    let inherited := p.kvRev.reverse.filter (fun (k,_) => !kv.any (fun q => q.1 == k))
    kv := inherited ++ kv
  let newChild := s.cmd.startsWith "new "
  let cmd := if newChild then "new" else if isRun s.cmd then "run" else s.cmd
  return {cmd, paths := (if newChild then [(s.cmd.drop 4).toString] else []) ++ ps, kv}

private def readWords (s : Scope) (parents : List Scope) : List String → Except Reply Opts
  | [] => finish s parents
  | w :: ws => do
    if !s.literal then
      if w == "--" then
        let s ← flush s
        return ← readWords {s with literal := true} parents ws
      if w.startsWith "--" then
        let s ← longWord s w ws
        return ← readWords s parents ws
      if w != "-" && w.startsWith "-" then
        let s ← shortWord s w.toList.tail
        return ← readWords s parents ws
    if let .option a none := s.pending then
      return ← readWords {s with pending := .option a (some w)} parents ws
    if !s.literal && (subcommands s.cmd).contains w then
      if w == "help" then throw (helpPath s.cmd ws)
      return ← readWords {cmd := subcontext s.cmd w, validLang := s.validLang} (s :: parents) ws
    let s ← acceptWord s w
    readWords s parents ws

-- args excludes argv[0]. The executable chooses its default parser before
-- clap examines any options, including --help and the global --config.
def parseWithLang (validLang : String → Bool) (args : List String) : Except Reply Opts :=
  let implicitRun := (args.head?.getD "").startsWith "-" &&
    args.any (fun w => w == "-p" || w == "--pattern" || w.startsWith "-p=" || w.startsWith "--pattern=")
  readWords {cmd := if implicitRun then "implicit" else "", validLang} [] args

-- Ordinary parsing leaves language validation and canonicalization to the caller.
def parse (args : List String) : Except Reply Opts := parseWithLang (fun _ => true) args

end Ag.Cli
