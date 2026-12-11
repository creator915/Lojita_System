import Fetch.Types
import Fetch.Patterns
import Fetch.Sources
namespace Fetch.Repository
open Fetch.Types

-- The worktree view, the index, and the history are separate snapshots:
-- untracked sources contribute to LOC, but not to the repository size.
def queries : List (String × List String) := [
  ("version", ["--version"]),
  ("user", ["config", "--get", "user.name"]),
  ("remote", ["config", "--get", "remote.origin.url"]),
  ("head", ["symbolic-ref", "-q", "HEAD"]),
  ("shallow", ["rev-parse", "--is-shallow-repository"]),
  ("refs", ["for-each-ref","--sort=-creatordate","--format=%(objectname) %(refname)"]),
  ("status", ["status","--porcelain=v1","-z","-uall","--no-renames","--ignore-submodules=all"]),
  ("index", ["ls-files","--debug"]),
  ("files", ["ls-files","-z","--cached","--others","--exclude-standard"]),
  ("history", ["log","--pretty=format:%x1e%H%x00%at%x00%ct%x00%aN%x00%aE%x00%P%x00",
    "--name-only","--no-renames","--root","-z","HEAD","--"])]

def splitNul (s : String) := s.splitOn "\x00"

def names (results : List String) : List String :=
  (splitNul results[8]!).filter (!·.isEmpty)

def numeric (s : String) := s.toNat?.getD 0

def pad (n : Nat) := (if n < 10 then "0" else "") ++ toString n

def isoTime (t : Nat) : String :=
  let days := t / 86400 + 719468
  let era := days / 146097
  let d := days % 146097
  let y := (d - d/1460 + d/36524 - d/146096) / 365
  let doy := d - (365*y + y/4 - y/100)
  let mp := (5*doy+2)/153
  let day := doy - (153*mp+2)/5 + 1
  let month := if mp < 10 then mp+3 else mp-9
  let year := era*400+y+(if month <= 2 then 1 else 0)
  toString year ++ "-" ++ pad month ++ "-" ++ pad day ++ "T" ++
    pad (t/3600%24) ++ ":" ++ pad (t/60%60) ++ ":" ++ pad (t%60) ++ "Z"

def relativeTime (now t : Nat) : String :=
  let d := (now - t) + (t - now)
  let phrase := fun (n : Nat) (unit : String) => toString (max 2 n) ++ " " ++ unit ++ "s"
  let ago :=
    if d <= 10 then "" else
    if d <= 45 then phrase d "second" else
    if d <= 90 then "a minute" else
    if d <= 45*60 then phrase (d/60) "minute" else
    if d <= 90*60 then "an hour" else
    if d <= 22*3600 then phrase (d/3600) "hour" else
    if d <= 36*3600 then "a day" else
    if d <= 6*86400 + 12*3600 then phrase (d/86400) "day" else
    if d <= 10*86400 + 12*3600 then "a week" else
    if d <= 28*86400 + 12*3600 then phrase (d/604800) "week" else
    if d <= 45*86400 then "a month" else
    if d <= 345*86400 then phrase (d/2592000) "month" else
    if d <= 547*86400 then "a year" else phrase (d/31536000) "year"
  if ago.isEmpty then "now" else if now < t then "in " ++ ago else ago ++ " ago"

def humanSize (bytes : Nat) : String := Id.run do
  let mut unit := "B"
  let mut den := 1
  for u in ["KiB","MiB","GiB","TiB","PiB","EiB"] do
    if bytes < den * 1024 then break
    den := den * 1024
    unit := u
  let n := (bytes * 100 + den/2) / den
  let frac := if n%100 == 0 then "" else if n%10 == 0 then "." ++ toString (n/10%10) else "." ++ pad (n%100)
  return toString (n/100) ++ frac ++ " " ++ unit

def indexData (s : String) : Nat × Nat :=
  let sizes := ((s.splitOn "\n  size: ").drop 1).filterMap fun part =>
    ((part.splitOn "\t").headD "").toNat?
  (sizes.length, sizes.sum)

def pendingData (s : String) : Nat × Nat × Nat := Id.run do
  let mut added := 0
  let mut deleted := 0
  let mut modified := 0
  for line in splitNul s do
    match line.toList[1]? with
    | some '?' | some 'A' => added := added + 1
    | some 'D' => deleted := deleted + 1
    | some 'M' | some 'T' | some 'U' => modified := modified + 1
    | _ => pure ()
  return (added,deleted,modified)

structure Commit where
  hash : String
  authored : Nat
  committed : Nat
  name : String
  email : String
  merge : Bool
  files : List String
  deriving Inhabited

def parseLog (raw : String) : List Commit :=
  (raw.splitOn "\x1e").filterMap fun part =>
    match splitNul part with
    | hash :: a :: t :: name :: email :: parents :: files =>
      let files := match files with
        | f::fs => (if f.startsWith "\n" then (f.drop 1).toString else f)::fs
        | _ => []
      some ⟨hash, numeric a, numeric t, name, email, parents.contains ' ', files.filter (!·.isEmpty)⟩
    | _ => none

def bumpAuthor (c : Commit) : List Author → List Author
  | [] => [⟨c.name,c.email,1,0⟩]
  | a :: as => if a.email == c.email && a.name == c.name then { a with count := a.count+1 } :: as
    else a :: bumpAuthor c as

def contributors (cs : List Commit) : List Author :=
  let authors := cs.foldl (fun acc c => bumpAuthor c acc) []
  (authors.mergeSort (fun x y => x.count > y.count || (x.count == y.count && x.name <= y.name))).map fun a =>
    { a with percent := (a.count * 100 + cs.length / 2) / cs.length }

def churn (o : Options) (cs : List Commit) : Nat × List (String × Nat) := Id.run do
  let mut count := 0
  let mut counts : List (String × Nat) := []
  for c in cs do
    if count >= max 1 (o.pool.getD 0) then break
    count := count+1
    if o.numChurns == 0 || !o.showField "churn" then continue
    for path in c.files do
      if !o.exclude.isEmpty && Sources.churnExcluded o.exclude path then continue
      match counts.lookup path with
      | none => counts := (path,1) :: counts
      | some n => counts := counts.map fun p => if p.1 == path then (path,n+1) else p
  return (count, (counts.reverse.mergeSort (fun x y => x.2 >= y.2)).take o.numChurns)

def repoName (url : String) : String :=
  let base := ((url.splitOn "/").filter (!·.isEmpty)).getLast?.getD ""
  let base := (base.splitOn ":").getLast?.getD ""
  if base.endsWith ".git" then (base.dropEnd 4).toString else base

def urlFor (o : Options) (url : String) : String := Id.run do
  let parts := url.splitOn "://"
  let scheme := parts.headD ""
  let rest := String.intercalate "://" (parts.drop 1)
  if parts.length > 1 && (scheme == "https" || scheme == "http") then
    let authority := (rest.splitOn "/").headD ""
    if authority.contains '@' then
      let rhs := (rest.splitOn "@").getLast?.getD ""
      let user := (authority.splitOn "@").headD ""
      let safe := if user.contains ':' then (user.splitOn ":").headD "" ++ ":redacted" else user
      return scheme ++ "://" ++ (if o.hideToken then "" else safe ++ "@") ++ rhs
  if o.http && url.contains '@' then
    let rhs := (url.splitOn "@").getLast?.getD ""
    if rhs.contains ":" then return "https://" ++ rhs.replace ":" "/"
  return url

def report (o : Options) (now : Nat) (results : List String) (files : List (String × String)) :
    Except String Info := do
  let rows := (queries.map Prod.fst).zip results
  let raw := fun key => (rows.lookup key).getD ""
  let get := fun key => (raw key).trimAscii.toString
  let branch := get "head"
  let cs := parseLog (raw "history")
  let c :: _ := cs | throw ("Error: Failed to traverse Git commit history\n\nCaused by:\n    Branch '" ++
    branch ++ "' does not have any commits\n")
  let refs := ((get "refs").splitOn "\n").filterMap fun line => match line.splitOn " " with
    | [id, ref] => some (id,ref)
    | _ => none
  let tags := refs.filterMap fun (_,ref) =>
    if ref.startsWith "refs/tags/" then some (ref.drop 10).toString else none
  if o.showField "churn" then
    for pattern in o.exclude do
      if let some problem := Sources.globProblem pattern then
        throw ("Error: error parsing glob '" ++ pattern ++ "': " ++ problem ++ "\n")
  let remote := refs.filter (fun (_,ref) => ref.startsWith "refs/remotes/")
  let headRefs := if branch.startsWith "refs/heads/" then [(branch.drop 11).toString] else []
  let url := get "remote"
  let pkg := Sources.metadata files
  let isBot := Patterns.botFilter o.noBots
  let history := cs.filter (fun a => !(a.merge && o.noMerges))
  let visible := history.filter (fun a => !isBot a.name)
  let authors := contributors visible
  let (added,deleted,modified) := pendingData (raw "status")
  let (fileCount,bytes) := indexData (raw "index")
  let shallow := get "shallow" == "true"
  let visible := if shallow then visible.dropLast ++ visible.getLast?.toList.map (fun x => { x with files := [] }) else visible
  let (pool,churns) := churn o visible
  let fmt := if o.iso then isoTime else relativeTime now
  return {
    username := get "user", gitVersion := get "version", repoName := repoName url
    branches := remote.length-1, tags := tags.length, description := pkg.description
    shortId := (c.hash.take 7).toString, refs := headRefs, added, deleted, modified
    version := tags.headD pkg.version, created := fmt ((history.getLast?.getD c).committed)
    stats := Sources.analyze o files, authors := authors.take o.numAuthors
    lastChange := fmt (history.headD c).committed, contributors := authors.length, url := urlFor o url
    commits := visible.length, shallow
    churns, poolSize := pool, size := humanSize bytes, files := fileCount }

end Fetch.Repository
