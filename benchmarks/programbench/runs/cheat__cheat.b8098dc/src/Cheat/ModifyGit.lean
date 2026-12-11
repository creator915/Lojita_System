import Cheat.Types
import Cheat.ModifyProc
import Cheat.GitNative
import Cheat.ModifyHttp
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.ModifyGit
open Cheat.Types LojitaCtx.Posix

private def executable := "/usr/bin/git"

-- A local update needs no credential helper, interactive prompt, network
-- protocol, pager, hooks, submodule recursion, or ambient Git configuration.
private def gitEnv : Env := [
  ("PATH", "/usr/bin:/bin"), ("HOME", "/dev/null"), ("LC_ALL", "C"),
  ("GIT_ALLOW_PROTOCOL", "file"), ("GIT_TERMINAL_PROMPT", "0"),
  ("GIT_CONFIG_NOSYSTEM", "1"), ("GIT_CONFIG_GLOBAL", "/dev/null"),
  ("GIT_ATTR_NOSYSTEM", "1"), ("GIT_NO_REPLACE_OBJECTS", "1")]

private def base (bare : Bool) : List String :=
  [executable, "--no-pager", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
   "-c", "gc.auto=0", "-c", "maintenance.auto=false", "-c", "submodule.recurse=false"] ++
  (if bare then ["--git-dir=."] else ["--git-dir=.git", "--work-tree=."])

private def invoke (dir : String) (bare : Bool) (args : List String) (limit := 65536) :=
  Cheat.ModifyProc.capture executable dir (base bare ++ args) gitEnv limit

private def output? (r : Ret (ExitStatus × String)) : Option String :=
  match r with | .ok (.exited 0, s) => some s | _ => none

private def hasKind (path : String) (kind : FileKind) : Act Bool := do
  match ← statPath path false with
  | .ok st => return st.kind == kind
  | _ => return false

-- Look only at this directory, never Git's inferred enclosing repository.
private def bareLayout? (dir : String) : Act (Option Bool) := do
  if ← hasKind (joinPath dir ".git") .directory then return some false
  if ← hasKind (joinPath dir "HEAD") .regular then
    if ← hasKind (joinPath dir "objects") .directory then
      if ← hasKind (joinPath dir "refs") .directory then return some true
  return none

private def ordinaryKey (raw : String) : Bool :=
  let k := raw.toLower
  ["core.repositoryformatversion", "core.filemode", "core.bare", "core.logallrefupdates",
   "core.ignorecase", "core.precomposeunicode", "core.autocrlf", "core.symlinks",
   "core.eol", "core.safecrlf", "core.editor", "core.hookspath",
   "init.defaultbranch", "extensions.objectformat", "receive.denycurrentbranch",
   "commit.gpgsign", "pull.rebase", "pull.ff", "push.default"].contains k ||
  k.startsWith "user." || k.startsWith "color." ||
  (k.startsWith "remote." && [".url", ".fetch", ".pushurl", ".push"].any (fun s => k.endsWith s)) ||
  (k.startsWith "branch." && [".remote", ".merge", ".rebase", ".description", ".pushremote"].any (fun s => k.endsWith s))

-- Do not interpret nonstandard repository-side commands or worktree redirects.
-- Inspect only the explicit file, before using this directory as a repository.
private def ordinary (dir : String) (bare : Bool) : Act Bool := do
  let config := if bare then "config" else ".git/config"
  if !(← hasKind (joinPath dir config) .regular) then return false
  let r ← Cheat.ModifyProc.capture executable dir
    [executable, "config", "--file", config, "--no-includes", "--null", "--name-only", "--list"] gitEnv
  let some s := output? r | return false
  return s.utf8ByteSize < 65536 && ((s.splitOn (String.singleton (Char.ofNat 0))).all
    (fun k => k.isEmpty || ordinaryKey k))

private def localRemote? (dir url : String) : Option String :=
  let path := if url.startsWith "file://localhost/" then (url.drop 16).toString
    else if url.startsWith "file:///" then (url.drop 7).toString else url
  if path.isEmpty || path.contains ':' || path.toList.any (fun c => c.toNat < 32) then none
  else some (cleanPath (if path.startsWith "/" then path else joinPath dir path))

private def hashOK (s : String) : Bool :=
  (s.length == 40 || s.length == 64) &&
  s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def refs (s : String) : List (String × String) :=
  (s.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [hash, name] => if hashOK hash then some (name, hash) else none
    | _ => none

private def alreadyHave (localRefs : List (String × String)) (remoteRef : String × String) : Bool :=
  let (name, hash) := remoteRef
  if name == "HEAD" then localRefs.any (fun p => p.2 == hash)
  else if name.startsWith "refs/heads/" then
    localRefs.contains ("refs/remotes/origin/" ++ (name.drop 11).toString, hash)
  else localRefs.contains (name, hash)

-- An exclusive regular file under the destination's own .git. Never replace an
-- existing file. Use a bundle so normal Git transfer works without invoking a
-- shell-based remote transport, even when a pathname contains spaces.
private def reserve (dir : String) : Nat → Act (Ret (String × Fd))
  | 0 => pure (.err .EEXIST)
  | n+1 => do
    let file := joinPath dir (".git/cheat-update-" ++ toString n ++ ".bundle")
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes file)
      {access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs
    match r with
    | .ok fd => return .ok (file, fd)
    | .err .EEXIST => reserve dir n
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w

private def fetchLocal (dest source : String) (bare : Bool) : Act Bool := do
  let .ok (file, fd) ← reserve dest 256 | return false
  let packed ← Cheat.ModifyProc.toFd executable source
    (base bare ++ ["bundle", "create", "-", "HEAD", "--branches", "--tags"]) gitEnv fd
  let closed ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  let mut ok := false
  if let .ok (.exited 0) := packed then
    if let .ok () := closed then
      let fetched ← invoke dest false ["fetch", "--quiet", "--no-auto-maintenance",
        "--no-recurse-submodules", "--no-write-fetch-head", "--tags", "--", file,
        "HEAD", "+refs/heads/*:refs/remotes/origin/*"]
      ok := (output? fetched).isSome
  let removed ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes file) false))).toSys hFs
  return ok && (match removed with | .ok _ => true | _ => false)

private def fromRemote (dir remoteDir : String) : Act (Except String String) := do
  let some bare ← bareLayout? remoteDir | return .error "repository not found"
  if !(← ordinary remoteDir bare) then return .error "unsupported git configuration"
  let limit := 1048576
  let remoteR ← invoke remoteDir bare ["show-ref", "--head", "--heads", "--tags"] limit
  if let .ok (.exited 1, "") := remoteR then return .error "remote repository is empty"
  let some listed := output? remoteR | return .error "repository not found"
  if listed.utf8ByteSize ≥ limit then return .error "too many remote references"
  let targets := refs listed
  let some (_, hash) := targets.find? (fun x => x.1 == "HEAD") | return .error "reference not found"
  let here := refs ((output? (← invoke dir false ["show-ref", "--head"] limit)).getD "")
  if !(targets.all (alreadyHave here)) then
    if !(← fetchLocal dir remoteDir bare) then return .error "failed to fetch local repository"
    if let some (_,old) := here.find? (fun r => r.1 == "HEAD") then
      if old != hash && (output? (← invoke dir false ["merge-base","--is-ancestor",old,hash])).isNone then
        return .error "non-fast-forward update"
  -- Fast-forward only, no merge commits or rebases. A locally-ahead branch
  -- remains unchanged. This also installs the first commit on an unborn HEAD.
  let merged ← invoke dir false ["merge", "--no-edit", "--ff-only", "--no-stat", hash]
  if (output? merged).isSome then return .ok "ok"
  return .error "non-fast-forward update"

-- A newly prepared repository can have HEAD but neither objects nor an
-- index yet. Such a worktree is dirty if it contains any ordinary file.
private def nonemptyTree : Nat → List String → Act Bool
  | _, [] => pure false
  | 0, _ => pure false
  | n+1, d::rest => do
    let .ok ents ← readDir d | return false
    let es := ents.filter (fun e => str e.name != ".git")
    if es.any (fun e => e.kind != .directory) then return true
    nonemptyTree n (es.map (fun e => joinPath d (str e.name)) ++ rest)

private def updateOne (path : PathSpec) : Act (Except String String) := do
  let .ok cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return .error "cannot get current directory"
  let dir := cleanPath (if path.path.startsWith "/" then path.path else joinPath (str cwd) path.path)
  let some bare ← bareLayout? dir | return .ok "skipped (not a git repository)"
  if bare then return .error "worktree not available in a bare repository"
  let headFile := joinPath dir ".git/HEAD"
  if !(← hasKind headFile .regular) then return .ok "skipped (not a git repository)"
  if !(← hasKind (joinPath dir ".git/objects") .directory) then
    let .ok hd ← readFile headFile | return .ok "skipped (not a git repository)"
    if !(str hd).startsWith "ref: " then return .error "object not found"
    if ← nonemptyTree 16777216 [dir] then return .ok "skipped (dirty worktree)"
    return .error "remote not found"
  if (← hasKind (joinPath dir ".git/config") .regular) && !(← ordinary dir false) then return .error "unsupported git configuration"
  let status ← invoke dir false ["status", "--porcelain=v1", "-z", "--untracked-files=normal"] 1
  let some st := output? status | return .error "failed to read worktree status"
  if !st.isEmpty then return .ok "skipped (dirty worktree)"
  let some origin := output? (← invoke dir false ["config", "--local", "--get", "remote.origin.url"])
    | return .error "remote not found"
  let url := trim origin
  if url.startsWith "https://" || url.startsWith "http://" then return ← ModifyHttp.update dir url
  if url.startsWith "git://" then return ← GitNative.update dir url false
  if url.startsWith "ssh://" || (!url.contains "://" && ((url.splitOn "/").headD "").contains ':') then
    return ← GitNative.update dir url true
  let some remoteDir := localRemote? dir url | return .error ("unsupported scheme " ++ reprStr ((url.splitOn ":").headD ""))
  fromRemote dir remoteDir

def update (paths : List PathSpec) : Act Reply := do
  let mut r : Reply := {}
  for path in paths do
    match ← updateOne path with
    | .ok s => r := {r with out := r.out ++ path.name ++ ": " ++ s ++ "\n"}
    | .error e => r := {r with code := 1, err := r.err ++ path.name ++ ": error (" ++ e ++ ")\n"}
  return r

end Cheat.ModifyGit
