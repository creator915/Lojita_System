import CapsLog.Types
import CapsLog.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Process
open CapsLog.Types CapsLog.Runtime LojitaCtx.Posix

private def cString (s : String) : Bool := !s.contains (Char.ofNat 0)

private def finishWord (started : Bool) (rev : List Char) (words : List String) : List String :=
  if started then String.ofList rev.reverse :: words else words

-- A word splitter, not a shell. Single quotes are literal. Backslash quotes
-- the next unquoted character; in double quotes it escapes " and backslash.
private def splitWords (quote : Option Char) (escape started : Bool)
    (rev : List Char) (words : List String) : List Char → Except String (List String)
  | [] =>
    if escape || quote.isSome then .error "Invalid quoting in EDITOR"
    else .ok (finishWord started rev words).reverse
  | c :: cs =>
    if escape then
      let tail := if quote == some '"' && c != '"' && c != '\\' then '\\' :: rev else rev
      splitWords quote false true (c :: tail) words cs
    else if quote == some c then splitWords none false true rev words cs
    else if c == '\\' && quote != some '\'' then splitWords quote true true rev words cs
    else if quote.isSome then splitWords quote false true (c :: rev) words cs
    else if c == '\'' || c == '"' then splitWords (some c) false true rev words cs
    else if c.isWhitespace then splitWords none false false [] (finishWord started rev words) cs
    else splitWords none false true (c :: rev) words cs

def parseEditor (s : String) : Except String (String × List String) := do
  unless cString s do throw "Invalid EDITOR"
  match ← splitWords none false false [] [] s.toList with
  | [] => return ("vi", [])
  | p :: args =>
    if p.isEmpty then throw "Empty editor program"
    return (p, args)

private def candidates (env : Env) (program : String) : List String :=
  if program.contains '/' then [program]
  else ((getEnv env "PATH" "/usr/bin:/bin").splitOn ":").map (fun d => joinPath d program)

private def probe {α : Type} (label : String) (r : Ret α) : Job (Option α) := letI := workMonad; do
  match r with
  | .err .ENOENT | .err .ENOTDIR | .err .EACCES => return none
  | _ => return some (← insist label r)

private def resolve (label : String) (env : Env) (program : String) : Job String := letI := workMonad; do
  for p in candidates env program do
    unless cString p do throw "Invalid executable path"
    let stat? ← probe label (← request (.getAttr (.stat (.atPath none (bytes p) true))) hFs)
    if let some { kind := .regular, .. } := stat? then
      if (← probe label (← request (.getAttr (.access none (bytes p) 1 true)) hFs)).isSome then
        return p
  throw (label ++ ": executable not found or not executable")

private def stdio : List (Fd × Fd) := [(0,0), (1,1), (2,2)]

private def start (label program : String) (args : List String) (env : Env)
    (fds : List (Fd × Fd)) : Job Fd := letI := workMonad; do
  unless cString program && args.all cString &&
      env.all (fun (k,v) => !k.isEmpty && !k.contains '=' && cString k && cString v) do
    throw (label ++ ": invalid process arguments")
  let spec : SpawnSpec := {
    program := bytes program
    argv := args.map bytes
    envOverride := some (env.map fun (k,v) => (bytes k, bytes v))
    fdMap := fds
    newProcessGroup := false }
  insist label (← request (.acquire (.spawnChild spec)) hProc)

private def waitReadable (label : String) (fd : Fd) : Job Unit := letI := workMonad; do
  match ← request (.await (.poll [{ fd, events := 1 }] none false)) hIo with
  | .err .EINTR | .wouldBlock _ => pure ()
  | r => discard <| insist label r

private def reap (label : String) (child : Fd) : Job Nat := letI := workMonad; do
  loopJob () fun _ => do
    match ← request (.observe (.childReap child false)) hProc with
    | .err .EINTR => return .inl ()
    | .wouldBlock _ => waitReadable label child; return .inl ()
    | r =>
      match ← insist label r with
      | some { status := .exited n, .. } => return .inr n
      | some { status := .signaled n, .. } => throw (label ++ ": terminated by signal " ++ toString n)
      | none => throw (label ++ ": missing exit status")

private def run (label program : String) (args : List String) (env : Env)
    (fds : List (Fd × Fd)) : Job Nat := letI := workMonad; do
  let child ← start label program args env fds
  finallyJob (reap label child) (closeFd child)

private def requireOK (label : String) (code : Nat) : Job Unit := letI := workMonad; do
  if code != 0 then throw (label ++ ": exited with status " ++ toString code)

def editFile (env : Env) (path : String) : Job Unit := letI := workMonad; do
  if path.isEmpty || !cString path then throw "Invalid entry path"
  let (p, args) ← checkE (parseEditor (getEnv env "EDITOR"))
  let exe ← resolve "Editor" env p
  -- Keep option-like relative filenames unambiguous even for editors without --.
  let file := if path.startsWith "-" || path.startsWith "+" then "./" ++ path else path
  requireOK "Editor" (← run "Editor" exe (p :: args ++ [file]) env stdio)

private def absoluteUTF8 (bs : Bytes) : Except String String := do
  let some p := String.fromUTF8? bs.toByteArray | throw "Unsupported filesystem path encoding"
  unless p.startsWith "/" && cString p do throw "Expected an absolute filesystem path"
  return p

private def fromCwd (p : String) : Job String := letI := workMonad; do
  if p.startsWith "/" then return p
  let cwd ← insist "Current directory" (← request (.getAttr .cwd) hFs)
  return joinPath (← checkE (absoluteUTF8 cwd)) p

-- Interpret user-supplied relative paths in the caller's cwd, not in Git's
-- later -C directory. Do not cancel '..' lexically across symlinks.
private def absolutePath (env : Env) (path : String) : Job String := letI := workMonad; do
  if path.isEmpty || !cString path then throw "Invalid configured path"
  let home := getEnv env "HOME"
  if (path == "~" || path.startsWith "~/") && (!home.startsWith "/" || !cString home) then
    throw "Cannot expand home directory"
  fromCwd (expandHome home path)

private def physicalDir (env : Env) (path : String) : Job String := letI := workMonad; do
  let p ← absolutePath env path
  let d : Fd ← insist "Open configured directory" (← request
    (.acquire (.openFile none (bytes p) { directory := true, cloexec := true } 0)) hFs)
  finallyJob (do
    let actual ← insist "Resolve directory" (← request
      (.getAttr (.readlink none (bytes ("/proc/self/fd/" ++ toString d)))) hFs)
    checkE (absoluteUTF8 actual)) (closeFd d)

-- Both inputs must be physical directory paths. Equality is intentional: a
-- dedicated journal work tree may store its entries at the repository root.
def logSubtree? (root dir : String) : Option String := Id.run do
  if !root.startsWith "/" then return none
  if dir == root then return some "."
  let base := joinPath root ""
  unless dir.startsWith base do return none
  let rel := (dir.drop base.length).toString
  if (rel.splitOn "/").any (fun x => x.isEmpty || x == ".." || x == "." || x.toLower == ".git") then
    return none
  return some rel

private def withNull {α : Type} (f : Fd → Job α) : Job α := letI := workMonad; do
  let fd ← insist "Open null device" (← request (.acquire (.openFile none (bytes "/dev/null")
    { access := .readWrite, cloexec := true } 0)) hFs)
  finallyJob (f fd) (closeFd fd)

private def sshMode := "CAPS_LOG_SSH_HELPER"
private def sshKey := "CAPS_LOG_SSH_KEY"
private def sshPub := "CAPS_LOG_SSH_PUBKEY"
private def sshClient := "CAPS_LOG_SSH_CLIENT"
private def helperVar (k : String) : Bool := k == sshMode || k == sshKey || k == sshPub || k == sshClient

-- The only helper invocation produced by Git with GIT_SSH_VARIANT=ssh has
-- optional transport flags, a host and one remote service command. No shell,
-- extra local command, interactive session or re-tokenizing the remote argv.
private def serviceArgs : List String → Bool
  | ["--", host, cmd] | [host, cmd] =>
    !host.isEmpty && !host.startsWith "-" &&
      (cmd.startsWith "git-upload-pack " || cmd.startsWith "git-receive-pack ")
  | "-4" :: xs | "-6" :: xs | "-o" :: "SendEnv=GIT_PROTOCOL" :: xs => serviceArgs xs
  | "-p" :: n :: xs => !n.isEmpty && n.toList.all Char.isDigit && serviceArgs xs
  | _ => false

-- Call before normal CLI parsing. In normal mode not even PATH is probed.
def sshHelper? (env : Env) (args : List String) : Job (Option UInt32) := letI := workMonad; do
  if getEnv env sshMode != "1" then return none
  let key := getEnv env sshKey
  let pubKey := getEnv env sshPub
  unless getEnv env "GIT_SSH_VARIANT" == "ssh" && serviceArgs args do
    throw "Invalid Git SSH helper invocation"
  unless key.startsWith "/" && pubKey.startsWith "/" do throw "Git SSH key paths are required"
  let clean := env.filter fun (k,_) => !helperVar k &&
    !(["GIT_SSH", "GIT_SSH_VARIANT", "GIT_SSH_COMMAND"].contains k)
  let exe := getEnv env sshClient
  unless exe.startsWith "/" && exe.endsWith "/ssh" do throw "Invalid Git SSH client path"
  -- OpenSSH can use the public identity with an agent as well as the private
  -- file directly. Both paths are single argv elements, never command text.
  withNull fun fd => do
    let code ← run "SSH" exe
      (["ssh", "-T", "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes",
        "-o", "ClearAllForwardings=yes", "-o", "PermitLocalCommand=no", "-i", key, "-i", pubKey] ++ args)
      clean [(0,0), (1,1), (fd,2)]
    return some (UInt32.ofNat code)

private def gitBaseEnv (env : Env) : Env :=
  let identity := ["GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_AUTHOR_DATE",
    "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL", "GIT_COMMITTER_DATE"]
  -- In particular, don't inherit GIT_DIR, GIT_WORK_TREE, GIT_INDEX_FILE,
  -- GIT_CONFIG_PARAMETERS, GIT_SSH_COMMAND, pathspec overrides or trace flags.
  [("GIT_TERMINAL_PROMPT", "0"), ("GIT_NO_LAZY_FETCH", "1")] ++
    env.filter fun (k,_) => !helperVar k && (!k.startsWith "GIT_" || identity.contains k)

-- Fail before starting transport if an identity is missing. OpenSSH can
-- otherwise warn and fall back to its default identity list.
private def checkIdentity (p : String) : Job Unit := letI := workMonad; do
  let st : StatObs ← insist "Git SSH identity" (← request (.getAttr (.stat (.atPath none (bytes p) true))) hFs)
  match st.kind with
  | .regular => discard <| insist "Git SSH identity" (← request (.getAttr (.access none (bytes p) 4 true)) hFs)
  | _ => throw "Git SSH identity is not a regular file"

private def transportEnv (env : Env) (cfg : GitConfig) : Job Env := letI := workMonad; do
  if cfg.key.isEmpty || cfg.pubKey.isEmpty then throw "Git SSH key paths are required"
  -- Resolve relative PATH entries before Git changes directory to the work tree.
  let client ← fromCwd (← resolve "SSH" env "ssh")
  let key ← absolutePath env cfg.key
  let pubKey ← absolutePath env cfg.pubKey
  checkIdentity key
  checkIdentity pubKey
  let exe ← checkE (absoluteUTF8 (← insist "Locate Git SSH helper"
    (← request (.getAttr (.readlink none (bytes "/proc/self/exe"))) hFs)))
  -- Only the documented SSH transport: no local, URL-helper or shell transport.
  -- GIT_SSH names a literal executable rather than an interpolated command.
  return [("GIT_ALLOW_PROTOCOL", "ssh"), ("GIT_SSH_VARIANT", "ssh"),
    ("GIT_SSH", exe), (sshMode,"1"), (sshClient,client), (sshKey,key), (sshPub,pubKey)] ++ gitBaseEnv env

private structure Repo where
  gitExe : String
  root : String
  rel : String
  remote : String
  ref : String
  localEnv : Env
  transport : Env
  sink : Fd

private def gitArgv (cwd : String) (args : List String) : List String :=
  ["git", "--no-pager", "--literal-pathspecs", "-C", cwd,
    "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
    "-c", "maintenance.auto=false", "-c", "gc.auto=0", "-c", "submodule.recurse=false"] ++ args

private def gitCode (r : Repo) (args : List String) (network := false) : Job Nat := letI := workMonad; do
  run "Git" r.gitExe (gitArgv r.root args) (if network then r.transport else r.localEnv)
    [(r.sink,0), (r.sink,1), (r.sink,2)]

private def gitOK (r : Repo) (label : String) (args : List String) (network := false) : Job Unit :=
  letI := workMonad; do requireOK label (← gitCode r args network)

-- Compare exact bytes (including Git's final LF); never trim, decode with a
-- replacement character, or echo subprocess output. Drain even on mismatch.
private def readEquals (fd : Fd) (expected : Bytes) : Job Bool := letI := workMonad; do
  loopJob (some expected) fun remain => do
    match ← request (.observe (.stream fd 4096 none)) hIo with
    | .err .EINTR => return .inl remain
    | .wouldBlock _ => waitReadable "Read Git response" fd; return .inl remain
    | r =>
      let chunk : ByteArray ← insist "Read Git response" r
      if chunk.size == 0 then return .inr (remain == some [])
      return .inl (remain.bind fun xs =>
        if chunk.data.toList.isPrefixOf xs then some (xs.drop chunk.size) else none)

private def gitExpect (r : Repo) (cwd : String) (args : List String)
    (line msg : String) : Job Unit := letI := workMonad; do
  let (rd, wr) ← insist "Create Git response pipe" (← request (.acquire (.pipe false true)) hIo)
  let started ← attempt (start "Git" r.gitExe (gitArgv cwd args) r.localEnv
    [(r.sink,0), (wr,1), (r.sink,2)])
  match started with
  | .error e => finallyJob (throw e) (finallyJob (closeFd wr) (closeFd rd))
  | .ok child =>
    finallyJob (do
      -- Drop the parent's writer before reading; release the reader before
      -- waiting even if reading fails. Don't give up ownership of the child.
      let result ← attempt (finallyJob (do
        closeFd wr
        readEquals rd (bytes (line ++ "\n"))) (closeFd rd))
      requireOK msg (← reap "Git" child)
      unless ← checkE result do throw msg) (closeFd child)

private def checkTop (r : Repo) (dir : String) : Job Unit := letI := workMonad; do
  gitExpect r dir ["rev-parse", "--show-toplevel"] r.root
    "Log directory is not in the configured Git work tree"

private def checkUnset (r : Repo) (name msg : String) : Job Unit := letI := workMonad; do
  match ← gitCode r ["config", "--get", name] with
  | 1 => pure ()
  | 0 => throw msg
  | n => requireOK "Read Git configuration" n

private def withRepo {α : Type} (env : Env) (cfg : Config) (f : Repo → Job α) : Job α :=
  letI := workMonad; do
    let g := cfg.git
    if g.remote.isEmpty || !cString g.remote || g.remote.startsWith "-" || g.remote == "." ||
        g.remote.contains '=' then throw "Invalid Git remote name"
    if g.branch.isEmpty || !cString g.branch || g.branch.startsWith "-" then throw "Invalid Git branch"
    let root ← physicalDir env g.root
    let dir ← physicalDir env cfg.dir
    let some rel := logSubtree? root dir | throw "Log directory is outside the configured Git work tree"
    let exe ← resolve "Git" env "git"
    let transport ← transportEnv env g
    withNull fun fd => do
      let r : Repo := {
        root, rel, transport, gitExe := exe, remote := g.remote, ref := "refs/heads/" ++ g.branch
        localEnv := ("GIT_ALLOW_PROTOCOL", "") :: gitBaseEnv env
        sink := fd }
      checkTop r root
      if dir != root then checkTop r dir
      gitOK r "Invalid Git branch" ["check-ref-format", r.ref]
      gitExpect r root ["symbolic-ref", "--quiet", "HEAD"] r.ref "Check out the configured Git branch"
      -- A missing named remote must not fall back to interpreting the name as
      -- a URL or path. Reject transports that bypass the argv-only SSH helper.
      gitOK r "No URL configured for Git remote" ["config", "--get", "remote." ++ r.remote ++ ".url", "."]
      gitOK r "Unknown Git remote" ["remote", "get-url", "--", r.remote]
      checkUnset r "core.sshCommand" "Cannot sync with a custom Git SSH command"
      checkUnset r ("remote." ++ r.remote ++ ".vcs") "Unsupported Git remote helper"
      f r

def pull (env : Env) (cfg : Config) : Job Unit := letI := workMonad; do
  unless cfg.git.enabled do return ()
  withRepo env cfg fun r => do
    gitOK r "Git pull" ["pull", "--ff-only", "--no-rebase", "--no-autostash",
      "--no-recurse-submodules", "--no-tags", "--", r.remote, r.ref] true
    -- A fast-forward may itself have replaced the log directory by a symlink.
    let dir ← physicalDir env cfg.dir
    if (logSubtree? r.root dir).isNone then throw "Log directory left the configured Git work tree"
    checkTop r dir

def push (env : Env) (cfg : Config) : Job Unit := letI := workMonad; do
  unless cfg.git.enabled do return ()
  withRepo env cfg fun r => do
    gitOK r "Stage log entries" ["add", "-A", "--", r.rel]
    match ← gitCode r ["diff", "--cached", "--quiet", "--no-ext-diff", "--no-textconv",
        "--ignore-submodules=none", "--", r.rel] with
    | 0 => pure ()
    | 1 =>
      -- --only keeps any pre-staged changes outside this path out of the commit.
      gitOK r "Commit log entries" ["commit", "--only", "--no-gpg-sign", "-m",
        "Update Captain's Log", "--", r.rel]
    | n => requireOK "Inspect staged log entries" n
    -- Push even with a clean log (e.g. retrying an earlier failed push).
    gitOK r "Git push" ["-c", "remote." ++ r.remote ++ ".mirror=false", "push", "--no-force", "--no-follow-tags", "--no-signed",
      "--recurse-submodules=no", "--", r.remote, r.ref ++ ":" ++ r.ref] true

end CapsLog.Process
