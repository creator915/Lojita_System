import Cheat.Types
import Cheat.ModifyProc
import Cheat.HttpReply
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.ModifyHttp
open Cheat.Types Cheat.HttpReply LojitaCtx.Posix

-- This list replaces, rather than augments, the caller's environment. In
-- particular, proxy, pager, askpass, trace and Git config injection variables
-- have no ambient defaults here.
private def env : Env :=
  [("PATH","/usr/bin:/bin"), ("LC_ALL","C"), ("HOME","/dev/null"), ("XDG_CONFIG_HOME","/dev/null"),
   ("GIT_CONFIG_NOSYSTEM","1"), ("GIT_CONFIG_GLOBAL","/dev/null"), ("GIT_ATTR_NOSYSTEM","1"),
   ("GIT_NO_REPLACE_OBJECTS","1"), ("GIT_TERMINAL_PROMPT","0"), ("GIT_ALLOW_PROTOCOL","http:https"),
   ("GIT_PROTOCOL_FROM_USER","0"), ("GIT_LFS_SKIP_SMUDGE","1"), ("GIT_HTTP_LOW_SPEED_LIMIT","1"),
   ("GIT_HTTP_LOW_SPEED_TIME","15")]

private def options : List String := ["--no-pager", "-c", "core.hooksPath=/dev/null",
  "-c","core.fsmonitor=false", "-c","credential.helper=", "-c","credential.interactive=false",
  "-c","core.askPass=", "-c","protocol.version=0", "-c","http.followRedirects=initial",
  "-c","http.proxy=", "-c","http.sslVerify=true", "-c","gc.auto=0",
  "-c","submodule.recurse=false", "-c","fetch.fsckObjects=true",
  "-c","remote.origin.followRemoteHEAD=never"]

private abbrev Result := Ret (ExitStatus × String)
private def git (dir : String) (args : List String) (extra : Env := []) (limit : Nat := 65536) : Act Result :=
  Cheat.ModifyProc.capture "/usr/bin/git" dir
    (["git","--git-dir=" ++ joinPath dir ".git","--work-tree=" ++ dir] ++ options ++ args) (extra ++ env) limit

private def configKey (key : String) : Bool :=
  ["core.repositoryformatversion","core.filemode","core.bare","core.logallrefupdates","core.ignorecase",
   "core.precomposeunicode","core.symlinks","core.autocrlf","core.eol","core.safecrlf","core.abbrev",
   "core.hookspath","core.fsmonitor","user.name","user.email","init.defaultbranch","credential.helper"].contains key ||
  (key.startsWith "remote." && [".url",".fetch",".pushurl",".push",".tagopt"].any (fun (s : String) => key.endsWith s)) ||
  (key.startsWith "branch." && [".remote",".merge",".rebase",".pushremote",".description"].any (fun (s : String) => key.endsWith s))

-- Parse the isolated file as data, before letting any worktree-aware Git
-- command run. A whitelist also excludes includes, filters, worktree config,
-- URL rewrites, remote helpers, and repository-provided transport programs.
private def ordinary (dir url : String) : Act Bool := do
  let cfg := joinPath dir ".git/config"
  let .ok st ← statPath cfg false | return false
  if st.kind != .regular || st.size > 1048576 then return false
  let .ok (.exited 0, data) ← Cheat.ModifyProc.capture "/usr/bin/git" "/"
    ["git","--no-pager","config","--no-includes","--file",cfg,"--null","--list"] env 2097152
    | return false
  let sep := String.singleton (Char.ofNat 0)
  if data.utf8ByteSize >= 2097152 || !data.endsWith sep then return false
  let mut origins := ([] : List String)
  for field in data.splitOn sep do
    if field.isEmpty then continue
    let key :: val := field.splitOn "\n" | return false
    if !configKey key then return false
    if key == "remote.origin.url" then origins := "\n".intercalate val :: origins
  return origins == [url]

private def successful : Result → Bool
  | .ok (.exited 0, _) => true
  | _ => false

private def oid? (s : String) : Option String :=
  let h := trim s
  if h.length == 40 && h.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then some h else none

private def resolve (dir ref : String) : Act (Option String) := do
  match ← git dir ["rev-parse","--verify","--quiet",ref ++ "^{commit}"] with
  | .ok (.exited 0, h) => return oid? h
  | _ => return none

-- Treat only a genuinely unborn branch as a missing HEAD. An unreadable or
-- non-commit HEAD must not turn a failed revision lookup into an initial checkout.
private def currentHead (dir : String) : Act (Except String (Option String)) := do
  if let some h ← resolve dir "HEAD" then return .ok (some h)
  let .ok (.exited 0, branch) ← git dir ["symbolic-ref","--quiet","HEAD"] | return .error "reference not found"
  let branch := trim branch
  if !branch.startsWith "refs/heads/" then return .error "reference not found"
  match ← git dir ["show-ref","--verify","--quiet","--",branch] with
  | .ok (.exited 1, _) => return .ok none
  | _ => return .error "reference not found"

private def refSnapshot (dir : String) : Act (Option String) := do
  let limit := 1048576
  match ← git dir ["for-each-ref","--format=%(refname) %(objectname)","refs/remotes/origin","refs/tags"] [] limit with
  | .ok (.exited 0, value) => return if value.utf8ByteSize < limit then some value else none
  | _ => return none

private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private def fetchHead (dir : String) (e : Endpoint) : Act (Except String String) := do
  let .ok seed ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClock
    | return .error "could not prepare fetch"
  if seed.size != 16 then return .error "could not prepare fetch"
  let token := "-".intercalate (seed.data.toList.map (fun c => toString c.toNat))
  let log := joinPath dir (".git/cheat-http-" ++ token)
  let ref := "refs/cheat-http-" ++ token
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes log)
    {access := .readWrite, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs
    | return .error "could not prepare fetch"
  -- Only header/status diagnostics, in an exclusive owner-only file. No
  -- packet or pack dumps. Never forward the trace or raw Git stderr.
  let trace := [("GIT_TRACE_CURL",log),("GIT_TRACE_CURL_NO_DATA","1"),("GIT_TRACE_REDACT","1")]
  let res ← git dir ["fetch","--atomic","--no-recurse-submodules","--no-auto-gc","--no-write-fetch-head",
    "--refmap=","--tags","--","origin","+HEAD:" ++ ref,"+refs/heads/*:refs/remotes/origin/*"] trace
  let result ← if successful res then do
      let h ← resolve dir ref
      let removed ← git dir ["update-ref","-d",ref]
      pure (if !successful removed then .error "could not release temporary ref" else
        match h with | some target => .ok target | none => .error "reference not found")
    else do
      let buf ← FreeSys.call (PolyOp.observe (.stream fd 131072 (some 0))).toSys hIo
      let t := match buf with | .ok bs => str bs.data.toList | _ => ""
      pure (.error (← transportError e t))
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes log) false))).toSys hFs
  Cheat.ModifyProc.close fd
  return result

private def ancestor (dir a b : String) : Act Bool := do
  return successful (← git dir ["merge-base","--is-ancestor",a,b])

private def moveTo (dir : String) (old : Option String) (target : String) : Act (Except String String) := do
  let switched ← git dir (["read-tree","-u","-m"] ++ old.toList ++ [target])
  if !successful switched then return .error "could not update working tree"
  -- Compare-and-swap a detached HEAD or the current branch; never assume that
  -- its name agrees with the remote's default branch.
  let expected := old.getD "0000000000000000000000000000000000000000"
  if !successful (← git dir ["update-ref","-m","cheat: fast-forward","HEAD",target,expected]) then
    return .error "could not update HEAD"
  return .ok "ok"

def update (dir url : String) : Act (Except String String) := do
  let some ep := endpoint? url | return .error "unsupported remote URL"
  if !dir.startsWith "/" || !(← ordinary dir url) then return .error "unsupported repository configuration"
  if let some error ← localFailure ep then return .error error
  let before ← refSnapshot dir
  let .ok current ← currentHead dir | return .error "reference not found"
  match ← fetchHead dir ep with
  | .error msg => return .error msg
  | .ok target =>
    if let some old := current then
      if old == target then return .ok "ok"
      if !(← ancestor dir old target) then
        -- A local branch ahead of an unchanged origin is already current.
        if let some snap := before then
          if (← refSnapshot dir) == some snap && (← ancestor dir target old) then return .ok "ok"
        return .error "non-fast-forward update"
    moveTo dir current target

end Cheat.ModifyHttp
