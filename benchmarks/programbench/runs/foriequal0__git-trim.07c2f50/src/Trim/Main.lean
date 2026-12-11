import Trim.Types
import Trim.Flow
import Trim.Runtime
import Trim.Cli
import Trim.Config
import Trim.Repo
import Trim.Plan
import Trim.Actions
import Trim.Display
import Trim.Diagnostic
namespace Trim.Main
open Trim.Types Trim.Flow Trim.Config Trim.Repo Trim.Plan Trim.Actions

def analyze (opts : Trim.Types.Options) (remotes : List String) (refs : Refs)
    (names : List String) : Script Result :=
  letI := scriptMonad
  do
    if let some err ← checkHead then return err
    let branches := branchRefs refs
    if let some err := unknownRemote branches remotes then return err
    match basesFrom refs names with
    | .error e => return e
    | .ok bases =>
      let unmapped := branches.find? (fun r => r.isRemote && r.remote.isEmpty)
      if !bases.isEmpty && unmapped.isSome then return failure "remote with matching refspec not found"
      match ← fetchDirect branches with
      | .error e => return e
      | .ok allRefs =>
        let ctx : Context := {opts, refs := allRefs, bases, merged := []}
        let checks := scanList ctx
        let relevant := checks ++ checks.filterMap (fun r => getRef allRefs r.upstream)
        match ← mergedTips bases relevant with
        | .error e => return e
        | .ok info =>
          let ctx := {ctx with merged := info.merged}
          if let some err := invalidCandidate ctx info.invalid then return err
          let plan := build ctx
          if let some unmappedRef := unmapped then
            let before := plan.takeWhile (·.ref.full != unmappedRef.full)
            emit 1 ("Branches that will remain:\n  local branches:\n" ++ retained before true ++
              "  remote references:\n" ++ retained before false)
            return failure "remote with matching refspec not found"
          emit 1 (report plan)
          if let some r ← applyPlan opts (toDelete plan) then return r
          if opts.update then return ← checkRemoteHeads remotes refs
          return {}

def process (gitDir : String) (forceUpdate : Bool) (cfg : Config) (initialOpts : Trim.Types.Options) (remotes : List String) : Script Result :=
  letI := scriptMonad
  do
    let mut opts := initialOpts
    let mut initial := []
    let mut names := opts.bases
    if names.isEmpty then
      let configured := (lookup cfg "trim.bases").isSome
      if configured then return ← Trim.Display.noBases remotes true
      match ← readRefs cfg remotes with
      | .error err => return err
      | .ok refs =>
        initial := refs
        names := defaultBases refs
      if names.isEmpty then return ← Trim.Display.noBases remotes false
    if opts.update && !forceUpdate then
      match ← recentlyUpdated cfg gitDir (opts.interval.getD 5) with
      | .error e => return e
      | .ok true =>
        emit 1 "Repository is updated recently. Skip to update it\n"
        opts := {opts with update := false}
      | .ok false => pure ()
    if lookup cfg "core.bare" == some "true" then
      if opts.update && opts.dryRun then emit 1 "\n"
      return failure "Bare repository is not supported"
    if let some err ← updateRemotes opts then return err
    if !initial.isEmpty && (!opts.update || opts.dryRun) then
      return ← analyze opts remotes initial names
    match ← readRefs cfg remotes with
    | .error err => return err
    | .ok refs => analyze opts remotes refs names

def trim (cli : Trim.Types.Options) : Script Result :=
  letI := scriptMonad
  do
    let repo ← git ["rev-parse","--absolute-git-dir"]
    if repo.code != 0 then return ← Trim.Diagnostic.onOpenFailure cli repo.err
    let remotes := lines (← git ["remote"]).out
    if remotes.isEmpty then return failure "git-trim requires at least one remote"
    let cfg ← Trim.Config.read
    match resolve cfg cli with
    | .error e =>
      if e.code == 101 then
        let pid := (← request .pid).out
        return {e with err := "\nthread 'main' (" ++ pid ++ ") " ++ e.err}
      return e
    | .ok opts => process (strip repo.out) cli.update cfg opts remotes

def execute (args : List String) : Script UInt32 :=
  match Trim.Cli.parse args with
  | .error result => Trim.Display.cliExit result
  | .ok cli => (trim cli).bind finish

def app := Trim.Runtime.machine execute

end Trim.Main
