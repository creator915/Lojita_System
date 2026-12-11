import Trim.Types
import Trim.Flow
import Trim.Repo
import Trim.Config
namespace Trim.Actions
open Trim.Types Trim.Flow Trim.Repo

def gitError (code : UInt32) : Result :=
  let msg := match code.toNat with
    | 1 => "Operation not permitted"
    | 2 => "No such file or directory"
    | 128 => "Key has been revoked"
    | 129 => "Key was rejected by service"
    | n => "Unknown error " ++ toString n
  failure (msg ++ " (os error " ++ toString code ++ ")")

def runGit (args : List String) : Script (Option Result) :=
  letI := scriptMonad
  do
    let r ← git args
    put r
    if r.code != 0 then return some (gitError r.code)
    return none

-- A plain fetch is not evidence that stale tracking refs have been pruned.
-- Only use FETCH_HEAD's timestamp if pruning is configured.
def recentlyUpdated (cfg : Trim.Config.Config) (gitDir : String)
    (interval : Nat) : Script (Except Result Bool) :=
  letI := scriptMonad
  do
    if interval == 0 then return .ok false
    match Trim.Config.readBool cfg "fetch.prune" false with
    | .error e => return .error e
    | .ok false => return .ok false
    | .ok true =>
      let age ← request (.statAge (gitDir ++ "/FETCH_HEAD"))
      return .ok (age.code == 0 && age.out.toNat?.any (· < interval))

def updateRemotes (opts : Trim.Types.Options) : Script (Option Result) :=
  letI := scriptMonad
  do
    if opts.update then
      if !opts.dryRun then
        if let some err ← runGit ["remote","update","--prune"] then return some err
      emit 1 "\n"
    return none

def confirm : Script (Except Result Bool) :=
  letI := scriptMonad
  do
    if (← request .terminal).code != 0 then
      return .error (failure "IO error: not a terminal\n\nCaused by:\n    not a terminal")
    emit 2 "Confirm? [y/N] \x1b[?25l"
    let r ← request .prompt
    let yes := r.out.toLower == "y"
    emit 2 ("\x1b[?25h\r\x1b[2KConfirm? " ++ (if yes then "yes" else "no") ++ "\n")
    return .ok yes

def detach (head : Ref) (dry : Bool) : Script (Option Result) :=
  letI := scriptMonad
  do
    if !dry then return ← runGit ["checkout", head.full]
    let summary ← git ["log","-1","--format=%B",head.oid]
    emit 1 ("Note: switching to '" ++ head.full ++ "' (dry run)\n" ++
      "You are in 'detached HED' state... blah blah...\n" ++
      "HEAD is now at " ++ (head.oid.take 7).toString ++ " " ++ ((summary.out.splitOn "\n").headD "") ++ " (dry run)\n")
    return none

-- Perform remote operations first: a rejected push leaves local branches
-- intact. A simulated push uses Git's --dry-run to check the remote.
def applyPlan (opts : Trim.Types.Options) (deletes : Refs) : Script (Option Result) :=
  letI := scriptMonad
  do
    if deletes.isEmpty then return none
    if opts.confirm && !opts.dryRun then
      match ← confirm with
      | .error err => return some err
      | .ok false => return some {}
      | .ok true => pure ()
    let remoteRefs := deletes.filter (·.isRemote)
    for remote in (remoteRefs.map (·.remote)).eraseDups do
      let names := (remoteRefs.filter (·.remote == remote)).map (·.merge)
      let dry := if opts.dryRun then ["--dry-run"] else []
      if let some err ← runGit (["push","--delete","--no-verify"] ++ dry ++ ["--",remote] ++ names) then return some err
    let locals := deletes.filter (·.isLocal)
    if let some head := locals.find? (·.current) then
      if let some err ← detach head opts.dryRun then return some err
    if opts.dryRun then
      for r in locals do
        emit 1 ("Delete branch " ++ r.short ++ " (dry run).\n")
    else if !locals.isEmpty then
      return ← runGit (["branch","-D","--"] ++ locals.map (·.short))
    return none

def syncAdvice (changed : List (String × String × String)) : String :=
  let descriptions := changed.map fun (remote, old, newName) =>
    " * " ++ remote ++ ": " ++ old ++ " -> " ++ newName ++ "\n"
  let commands := changed.map fun (remote, _) =>
    " > git remote set-head " ++ remote ++ " --auto\n"
  "You are using default base branches, which is deduced from `refs/remotes/*/HEAD`s.\n" ++
  "However, they seems to be out of sync.\n" ++ String.join descriptions ++
  "You can sync them with these commands:\n" ++ String.join commands ++
  "Or you can set base branches manually:\n" ++
  " * `git config trim.bases develop,master` will set base branches for git-trim for a repository.\n" ++
  " * `git config --global trim.bases develop,master` will set base branches for `git-trim` globally.\n" ++
  " * `git trim --bases develop,master` will temporarily set base branches for `git-trim`\n"

def checkRemoteHeads (remotes : List String) (refs : Refs) : Script Result :=
  letI := scriptMonad
  do
    let mut changed := []
    for remote in remotes do
      let r ← git ["ls-remote","--symref","--",remote,"HEAD"]
      if r.code != 0 then return gitError r.code
      let some line := (lines r.out).find? (·.startsWith "ref: ")
        | return failure ("HEAD not found on " ++ remote)
      let name := (((line.drop 5).toString.splitOn "\t").headD "")
      if let some sym := getRef refs (rrefs ++ remote ++ "/HEAD") then
        if let some old := getRef refs sym.target then
          if name != old.merge then
            let found ← git ["show-ref","--verify","--quiet",old.full]
            if found.code == 0 then changed := (remote,old.merge,name) :: changed
    if !changed.isEmpty then return {err := syncAdvice changed.reverse}
    return {}

end Trim.Actions
