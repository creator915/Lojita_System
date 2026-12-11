import Trim.Types
import Trim.Flow
import Trim.Config
import Trim.Display
namespace Trim.Diagnostic
open Trim.Types Trim.Flow Trim.Config

def repoError (cwd msg : String) : Result :=
  if msg.contains "invalid gitfile format" then
    failure ("the `.git` file at '" ++ cwd ++ "/.git' is malformed; class=Repository (6)")
  else if msg.startsWith "fatal: not a git repository: " then
    let path := strip (msg.drop "fatal: not a git repository: ".length).toString
    failure ("failed to resolve path '" ++ path ++ "': No such file or directory; class=Os (2); code=NotFound (-3)")
  else failure "could not find repository at '.'; class=Repository (6); code=NotFound (-3)"

def badConfig (cwd text gitMsg : String) : Result := Id.run do
  let number := ((gitMsg.splitOn " ").findSome? String.toNat?).getD 1
  let line := strip ((text.splitOn "\n")[number - 1]?.getD "")
  if let some escape := ((line.splitOn "\\")[1]?).bind (fun s => s.toList.head?) then
    return failure ("invalid escape at " ++ String.singleton escape ++ "; class=Config (7)")
  let problem := if line.startsWith "[" then
      if line.contains "]" then "missing quotation marks in section header"
      else "missing ']' in section header"
    else "invalid configuration key"
  return failure ("failed to parse config file: " ++ problem ++ " (in " ++ cwd ++ "/.git/config:" ++ toString number ++ "); class=Config (7)")

-- Git's command-line repository discovery validates HEAD immediately.
-- Repository opening and subsequent HEAD lookup are distinct operations
-- for git-trim, so a damaged HEAD still permits config diagnostics.
def onOpenFailure (cli : Trim.Types.Options) (msg : String) : Script Result :=
  letI := scriptMonad
  do
    let cwd := (← request .cwd).out
    for path in [".git/HEAD", ".git/objects", ".git/refs"] do
      if (← request (.statAge path)).code != 0 then return repoError cwd msg
    if msg.contains "bad boolean config value" then
      if let some value := (msg.splitOn "'")[1]? then
        return failure ("failed to parse '" ++ value ++ "' as a boolean value; class=Config (7)")
    let r ← git ["config", "--file", ".git/config", "--null", "--list"]
    if r.code != 0 && r.err.contains "bad config" then
      return badConfig cwd (← request .localConfig).out r.err
    let cfg := entries ((r.out.splitOn "\x00").flatMap fun entry => ["local",entry])
    if let some v := lookup cfg "core.repositoryformatversion" then
      let some n := integer v | return failure ("failed to parse '" ++ v ++ "' as a 32-bit integer; class=Config (7)")
      if n > 1 then return failure ("unsupported repository version " ++ v ++ "; only versions up to 1 are supported; class=Repository (6)")
    if let .error e := readBool cfg "core.bare" false then return e
    let remotes := (cfg.filterMap fun (key,_) =>
      if key.startsWith "remote." && key.endsWith ".url" then
        some (((key.drop 7).dropEnd 4).toString)
      else none).eraseDups
    if remotes.isEmpty then return failure "git-trim requires at least one remote"
    match resolve cfg cli with
    | .error e => return e
    | .ok opts =>
      if opts.bases.isEmpty then return ← Trim.Display.noBases remotes (lookup cfg "trim.bases").isSome
      if opts.update then
        if opts.dryRun then emit 1 "\n" else emit 2 msg
      return failure "Key has been revoked (os error 128)"

end Trim.Diagnostic
