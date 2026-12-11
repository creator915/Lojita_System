import Caps.Types
import Caps.Runtime
import Caps.Term
import Caps.Valid
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace Caps.Git
open LojitaCtx.Posix Caps.Types Caps.Runtime
open Caps.Valid (GitOptions)

def closeFd (fd : Fd) : M Unit := do
  let _ ← call (.release (.fd fd)) hIo

def reap (child : Fd) : M UInt32 := do
  let wait ← call (.observe (.childReap child false)) hProc
  closeFd child
  match wait with
  | .ok (some {status := .exited n, ..}) => return n.toUInt32
  | .ok (some {status := .signaled n, ..}) => return (128 + n).toUInt32
  | _ => return 1

def withEnv (env : Pairs) (patch : Pairs) : List (Bytes × Bytes) :=
  ((env.filter fun p => (lookup patch p.1).isNone) ++ patch).map (fun (k,v) => (bs k,bs v))

-- Git's SSH helper convention uses exec arguments. Supply the identity as its
-- own argument to ssh, never as interpolated shell text.
def sshMode (path : String) : M UInt32 := do
  let args ← Caps.Term.arguments
  let cmd := ["ssh", "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes", "-i", path] ++ args
  let .ok child ← call (.acquire (.spawnChild {
    program := bs "/usr/bin/ssh", argv := cmd.map bs, fdMap := [(0,0),(1,1),(2,2)],
    newProcessGroup := false
  })) hProc | return 127
  reap child

structure Response where
  code : UInt32
  message : String

def git (o : Options) (g : GitOptions) (args : List String) : M Response := do
  let .ok (rd,wr) ← call (.acquire (.pipe false true)) hIo | return ⟨1,"Could not create pipe"⟩
  let .ok null ← call (.acquire (.openFile none (bs "/dev/null") {cloexec := true} 0)) hFs
    | closeFd rd; closeFd wr; return ⟨1,"Could not open /dev/null"⟩
  let proc ← call (.getAttr .sysInfo) hEnv
  let helper : Pairs := match proc with
    | .ok info => [("GIT_SSH", "/proc/" ++ toString info.pid ++ "/exe"),
      ("GIT_SSH_VARIANT","ssh"), ("CAPS_LOG_SSH_IDENTITY",g.keyPath)]
    | _ => []
  let env := withEnv (o.env.filter (fun p => p.1 != "GIT_SSH_COMMAND")) <|
    helper ++ [("GIT_ALLOW_PROTOCOL","file:ssh"),("GIT_TERMINAL_PROMPT","0")]
  let argv := ["git","-c","core.hooksPath=/dev/null","-c","core.fsmonitor=false","-c","commit.gpgSign=false",
    "-c","gc.auto=0","-C",g.root] ++ args
  let child ← call (.acquire (.spawnChild {
    program := bs "/usr/bin/git", argv := argv.map bs, envOverride := some env,
    fdMap := [(null,0),(wr,1),(wr,2)], newProcessGroup := true
  })) hProc
  closeFd null
  closeFd wr
  let .ok fd := child | closeFd rd; return ⟨127,"Could not execute git"⟩
  let data ← perform (.drain rd)
  closeFd rd
  return ⟨← reap fd, match data with | .ok b => (str b).trimAscii.toString | _ => ""⟩

def pull (o : Options) (g : GitOptions) : M (Option String) := do
  let name ← git o g ["remote","get-url","--",g.remote]
  if name.code != 0 then return some ("Git error @/workspace/source/utils/git_repo.cpp:213\n\tremote '" ++ g.remote ++ "' does not exist")
  let fetch ← git o g ["fetch","--",g.remote]
  if fetch.code != 0 then return some fetch.message
  let branch := "refs/remotes/" ++ g.remote ++ "/" ++ g.branch
  let has ← git o g ["rev-parse","--verify","--quiet",branch]
  if has.code != 0 then return none
  let merge ← git o g ["merge","--ff-only","--no-edit","--",branch]
  return if merge.code == 0 then none else some merge.message

def push (o : Options) (g : GitOptions) : M (Option String) := do
  let state ← git o g ["status","--porcelain"]
  if state.code != 0 then return some state.message
  if state.message.isEmpty then return none
  let added ← git o g ["add","--all","--","."]
  if added.code != 0 then return some added.message
  let changed ← git o g ["diff","--cached","--quiet"]
  if changed.code == 0 then return none
  let committed ← git o g ["commit","-m","caps-log auto push"]
  if committed.code != 0 then return some committed.message
  let sent ← git o g ["push","--",g.remote,"refs/heads/" ++ g.branch]
  return if sent.code == 0 then none else some sent.message

end Caps.Git
