import Cheat.Types
import Cheat.ModifyProc
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.GitNative
open Cheat.Types LojitaCtx.Posix

private def fields : Act Env := do
  match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with
  | .ok xs => return xs.map (fun (k,v) => (str k,str v))
  | _ => return []

private def viaGit (dir : String) (env : Env) (args : List String) : Act (Except String String) := do
  let cmd := "/usr/bin/git"
  let options := [cmd,"--no-pager","--git-dir=.git","--work-tree=.","-c","core.hooksPath=/dev/null",
    "-c","core.fsmonitor=false","-c","gc.auto=0","-c","maintenance.auto=false","-c","submodule.recurse=false"]
  match ← ModifyProc.captureBoth cmd dir (options ++ args) env with
  | .ok (.exited 0,result) => return .ok result
  | .ok (_,msg) => return .error msg
  | _ => return .error "unable to start git"

private def authority (url : String) : String :=
  let rest := (url.splitOn "://").getLastD ""
  (rest.splitOn "/").headD ""
private def dialFailure (url why : String) : Act String := do
  let hostPort := authority url
  let parts := hostPort.splitOn ":"
  let host := parts.headD ""
  let peer := if host == "localhost" then "[::1]:" ++ (parts[1]?.getD "9418")
    else if parts.length == 1 then host ++ ":9418" else hostPort
  if why.contains "Connection refused" then return "dial tcp " ++ peer ++ ": connect: connection refused"
  if why.contains "Network is unreachable" then return "dial tcp " ++ peer ++ ": connect: network is unreachable"
  if why.contains "not found" && !why.contains "unable to look up" then return "repository not found"
  if why.contains "unable to look up" then
    if let .ok cfg ← readFile "/etc/resolv.conf" then
      let ns := (str cfg).splitOn "\n" |>.filterMap fun l =>
        match ModifyProc.editorWords l with
        | "nameserver" :: ip :: _ => some ip | _ => none
      if let some last := (ns.take 3).getLast? then
        return "dial tcp: lookup " ++ host ++ " on " ++ last ++ ":53: dial udp " ++ last ++ ":53: connect: network is unreachable"
  return "unable to fetch repository"

private def agentError (detail : String) := "error creating SSH agent: \"" ++ detail ++ "\""

/-- Standard git-daemon and agent-backed SSH transports. Only pinned Git and
    its native SSH transport are selected; there is no command-string option. -/
def update (dir url : String) (ssh : Bool) : Act (Except String String) := do
  let systemEnv ← fields
  let mut env : Env := [("PATH","/usr/bin:/bin"),("LC_ALL","C"),("GIT_ALLOW_PROTOCOL",if ssh then "ssh" else "git"),
    ("GIT_TERMINAL_PROMPT","0"),("SSH_ASKPASS_REQUIRE","never"),("GIT_CONFIG_NOSYSTEM","1"),
    ("GIT_CONFIG_GLOBAL","/dev/null"),("GIT_NO_REPLACE_OBJECTS","1"),("GIT_ATTR_NOSYSTEM","1")]
  if ssh then
    let sock := envVal systemEnv "SSH_AUTH_SOCK"
    if sock.isEmpty then return .error (agentError "SSH agent requested but SSH_AUTH_SOCK not-specified")
    match ← statPath sock with
    | .ok st => if st.kind != .socket then return .error (agentError ("Error connecting to SSH_AUTH_SOCK: dial unix " ++ sock ++ ": connect: connection refused"))
    | .err e => return .error (agentError ("Error connecting to SSH_AUTH_SOCK: dial unix " ++ sock ++ ": connect: " ++ errText e))
    | _ => return .error (agentError "could not connect to SSH_AUTH_SOCK")
    env := [("GIT_SSH","/usr/bin/ssh"),("GIT_SSH_VARIANT","ssh"),("SSH_AUTH_SOCK",sock),("HOME",envVal systemEnv "HOME")] ++ env
  if url.isEmpty || url.startsWith "-" || !url.toList.all (fun c => c.isAlphanum || "/.:_@+-~[]".contains c) then
    return .error "invalid repository URL"
  let refs := ["for-each-ref","--format=%(refname) %(objectname)","refs/remotes/origin","refs/tags"]
  let before ← viaGit dir env refs
  let prior ← viaGit dir env ["rev-parse","--verify","HEAD^{commit}"]
  let clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  let .ok seed ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys clockCap | return .error "could not prepare fetch"
  let localRef := "refs/cheat-native-" ++ "-".intercalate (seed.data.toList.map (fun x => toString x.toNat))
  let fetched ← viaGit dir env ["fetch","--atomic","--no-write-fetch-head","--no-recurse-submodules","--no-auto-maintenance","--quiet","--tags","--",url,"+HEAD:" ++ localRef,"+refs/heads/*:refs/remotes/origin/*"]
  match fetched with
  | .error msg =>
    if msg.contains "couldn't find remote ref HEAD" then return .error "remote repository is empty"
    if ssh then return .error "unable to fetch repository over SSH"
    return .error (← dialFailure url msg)
  | .ok _ => pure ()
  let resolved ← viaGit dir env ["rev-parse","--verify",localRef ++ "^{commit}"]
  let .ok _ ← viaGit dir env ["update-ref","-d",localRef] | return .error "could not release temporary ref"
  let .ok head := resolved | return .error "reference not found"
  let hash := trim head
  if ![40,64].contains hash.length || !hash.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    return .error "reference not found"
  if let .ok old := prior then
    if trim old != hash && before.toOption != (← viaGit dir env refs).toOption then
      if (← viaGit dir env ["merge-base","--is-ancestor","HEAD",hash]).isOk == false then
        return .error "non-fast-forward update"
  match ← viaGit dir env ["merge","--ff-only","--no-edit","--no-stat",hash] with
  | .ok _ => return .ok "ok"
  | _ => return .error "non-fast-forward update"

end Cheat.GitNative
