import Trim.Types
import Trim.Flow
import Trim.Config
namespace Trim.Repo
open Trim.Types Trim.Flow Trim.Config

structure Ref where
  full : String := ""
  oid : String := ""
  upstream : String := ""
  target : String := ""
  current : Bool := false
  worktree : String := ""
  remote : String := ""
  merge : String := ""
  direct : Bool := false
  peer : Option String := none
  deriving Inhabited, Repr

def heads := "refs/heads/"
def rrefs := "refs/remotes/"

def Ref.isLocal (r : Ref) := r.full.startsWith heads
def Ref.isRemote (r : Ref) := r.full.startsWith rrefs || (r.direct && !r.isLocal)
def Ref.short (r : Ref) : String :=
  if r.isLocal then (r.full.drop heads.length).toString
  else if r.full.startsWith rrefs then (r.full.drop rrefs.length).toString
  else r.full

def Ref.tracks (r : Ref) := r.isLocal && !r.remote.isEmpty

def directName (s : String) : Bool :=
  s == "." || s.startsWith "/" || s.startsWith "./" || s.startsWith "../" || s.contains ":"

-- Invert the fetch mapping to obtain the source name used in a push.
def invertFetch (dest spec : String) : Option String := do
  let [source, pat] := spec.splitOn ":" | none
  let source := if source.startsWith "+" then (source.drop 1).toString else source
  if pat == dest then return source
  let [before, after] := pat.splitOn "*" | none
  if dest.startsWith before && dest.endsWith after && dest.length >= before.length + after.length then
    let mid := ((dest.drop before.length).dropEnd after.length).toString
    return source.replace "*" mid
  none

def fromRemote (cfg : Config) (remotes : List String) (dest : String) : Option (String × String) :=
  remotes.findSome? fun remote => do
    let src ← (values cfg ("remote." ++ remote ++ ".fetch")).findSome? (invertFetch dest)
    return (remote, src)

def toRef (cfg : Config) (remotes : List String) (line : String) : Option Ref := do
  let full :: oid :: upstream :: target :: marker :: path :: _ := line.splitOn "\t" | none
  let row : Ref := {full, oid, upstream, target, current := marker == "*", worktree := path}
  if row.isLocal then
    let key := "branch." ++ row.short ++ "."
    let remote := (lookup cfg (key ++ "remote")).getD ""
    let merge := (lookup cfg (key ++ "merge")).getD ""
    let direct := !remotes.contains remote && directName remote
    return {row with remote, merge, direct}
  if row.isRemote then
    let (remote, merge) := (fromRemote cfg remotes row.full).getD ("", "")
    return {row with remote, merge}
  return row

abbrev Refs := List Ref

def getRef (rs : Refs) (full : String) : Option Ref := rs.find? (·.full == full)

def readRefs (cfg : Config) (remotes : List String) : Script (Except Result Refs) :=
  letI := scriptMonad
  do
    let fmt := "--format=%(refname)%09%(objectname)%09%(upstream)%09%(symref)%09%(HEAD)%09%(worktreepath)"
    let result ← git ["for-each-ref", "--sort=refname", fmt]
    if result.code != 0 then return .error (failure (strip result.err))
    return .ok ((lines result.out).filterMap (toRef cfg remotes))

def branchRefs (rs : Refs) : Refs :=
  rs.filter (fun r => r.target.isEmpty && (r.isLocal || r.isRemote))

def defaultBases (rs : Refs) : List String :=
  rs.flatMap fun sym =>
    if sym.isRemote && sym.full.endsWith "/HEAD" then
      let dest := if sym.target.isEmpty then sym.full else sym.target
      let trackers := rs.filter (fun b => b.isLocal && b.upstream == dest)
      if trackers.isEmpty then [dest] else trackers.map (·.full)
    else []

def checkHead : Script (Option Result) :=
  letI := scriptMonad
  do
    let head ← git ["rev-parse","--verify","--quiet","HEAD"]
    if head.code == 0 then return none
    let name ← git ["symbolic-ref","-q","HEAD"]
    if name.code == 0 then
      return some (failure ("reference '" ++ strip name.out ++ "' not found; class=Reference (4); code=UnbornBranch (-9)"))
    return some (failure "reference 'HEAD' not found; class=Reference (4); code=NotFound (-3)")

-- Resolve a base like reference_dwim: only named branches, not revision
-- expressions. Local bases compare against their upstream commit.
def badName (s : String) : Bool :=
  !s.isEmpty && (s.endsWith "." || s.contains ".." || s.contains "@{" ||
    s.toList.any (fun c => c.toNat <= 32 || c.toNat == 127 || "~^:?*[\\".contains c) ||
    (s.splitOn "/").any (fun w => w.isEmpty || w.startsWith "." || w.endsWith ".lock"))

def findName (rs : Refs) (name : String) : Option Ref := do
  if name == "HEAD" then return (rs.find? (·.current)).getD {full := "HEAD"}
  let candidates := [name, "refs/" ++ name, "refs/tags/" ++ name, heads ++ name, rrefs ++ name, rrefs ++ name ++ "/HEAD"]
  let r ← candidates.findSome? (getRef rs)
  if r.target.isEmpty then return r
  getRef rs r.target

structure Base where
  label : String
  source : Ref
  upstream : Ref
  deriving Inhabited, Repr

def basesFrom (rs : Refs) (names : List String) : Except Result (List Base) := do
  let mut bases := []
  for name in names do
    if badName name then
      throw (failure ("could not use '" ++ name ++ "' as valid reference name; class=Reference (4); code=InvalidSpec (-12)"))
    if let some r := findName rs name then
      if r.isRemote then
        bases := (⟨name,r,r⟩ : Base) :: bases
      else if r.isLocal then
        if let some up := getRef rs r.upstream then
          if up.isRemote then bases := ⟨name,r,up⟩ :: bases
      else
        throw (failure ("Reference Some(\"" ++ r.full ++ "\") is not a branch"))
  return bases.reverse

def unknownRemote (rs : Refs) (remotes : List String) : Option Result := do
  let r ← rs.find? (fun r => r.tracks && !r.direct && !remotes.contains r.remote)
  return failure ("remote '" ++ r.remote ++ "' does not exist; class=Config (7); code=NotFound (-3)")

def fetchDirect (refs : Refs) : Script (Except Result Refs) :=
  letI := scriptMonad
  do
    let mut branches := refs
    let direct := refs.filter (fun r => r.direct && r.tracks && !r.merge.isEmpty)
    for remote in (direct.map (·.remote)).eraseDups do
      let res ← git ["ls-remote","--heads","--",remote]
      if res.code != 0 then
        return .error (failure ("remote_url=" ++ remote ++ "\n\nCaused by:\n    Key has been revoked (os error 128)"))
      let pairs := (lines res.out).filterMap fun line => do
        let [oid,name] := line.splitOn "\t" | none
        return (name,oid)
      branches := branches.map fun r =>
        if r.direct && r.remote == remote then {r with peer := pairs.lookup r.merge} else r
    return .ok branches

-- Compare net changes against single commits as well as matching the
-- individual patches on the right of a symmetric difference. This keeps
-- squash detection read-only (no dangling synthetic commit in the ODB).
def patch (s : String) : List String :=
  ((lines s).filter fun line => !line.startsWith "index " && !line.startsWith "@@ ").map
    fun line => String.ofList (line.toList.filter (!·.isWhitespace))

def squash (base tip : String) : Script Bool :=
  letI := scriptMonad
  do
    let common ← git ["merge-base", base, tip]
    if common.code != 0 then return false
    let fork := strip common.out
    if fork == base || fork.isEmpty then return false
    let count ← git ["rev-list","--count","--max-count=2",fork ++ ".." ++ tip]
    if strip count.out != "2" then return false
    let flags := ["--no-color","--no-ext-diff","--no-textconv","--no-renames","--binary","--full-index"]
    let changes ← git (["diff"] ++ flags ++ [fork,tip,"--"])
    if changes.code != 0 then return false
    let candidate := patch changes.out
    if candidate.isEmpty then return false
    let history ← git (["log","--no-merges","--format=%x00","-p"] ++ flags ++ [fork ++ ".." ++ base,"--"])
    if history.code != 0 then return false
    return (history.out.splitOn "\x00").any (fun diff => patch diff == candidate)

def replayed (base oid : String) : Script (Option Bool) :=
  letI := scriptMonad
  do
    let diff ← git ["rev-list","--cherry-pick","--right-only","--no-merges","-n1",base ++ "..." ++ oid,"--"]
    if diff.code != 0 then return none
    if diff.out.isEmpty then return some true
    return some (← squash base oid)

def peelError (r : Ref) : String :=
  "the reference '" ++ r.full ++ "' cannot be peeled - Cannot retrieve reference target; class=Invalid (3); code=NotFound (-3)"

structure MergeInfo where
  merged : List String := []
  invalid : List String := []
  deriving Inhabited

-- Compute ancestry once per base, then check unique unmerged tips.
def mergedTips (bases : List Base) (refs : Refs) : Script (Except Result MergeInfo) :=
  letI := scriptMonad
  do
    let mut merged := []
    let mut invalid := []
    let tips := (refs.map (·.oid)).eraseDups
    for b in bases do
      let base := b.upstream.oid
      let ancestors ← git ["for-each-ref","--format=%(objectname)", "--merged=" ++ base, "refs/heads", "refs/remotes"]
      if ancestors.code != 0 then
        let check ← git ["cat-file","-e",base ++ "^{commit}"]
        if check.code != 0 then return .error (failure (peelError b.upstream))
      merged := (base :: lines ancestors.out) ++ merged
      for oid in tips do
        if !merged.contains oid then
          match ← replayed base oid with
          | none => invalid := oid :: invalid
          | some true => merged := oid :: merged
          | some false => pure ()
    return .ok {merged, invalid}

end Trim.Repo
