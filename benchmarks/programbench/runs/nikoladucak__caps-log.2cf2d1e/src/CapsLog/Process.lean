import CapsLog.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Process

open LojitaCtx.Posix

private abbrev Sys := FreeSys CoreCaps
private abbrev Act := ExceptT String Sys
private abbrev Env := List (Bytes × Bytes)
private def b (s : String) : Bytes := s.toUTF8.data.toList
private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def fromE (r : Except String α) : Act α := ExceptT.mk (FreeSys.pure r)

private def checkRet (what : String) (r : Ret α) : Except String α :=
  match r with
  | .ok x => .ok x
  | .err e => .error (what ++ ": errno " ++ toString e.code)
  | .wouldBlock _ => .error (what ++ ": unexpectedly would block")

private def checked (what : String) (s : Sys (Ret α)) : Act α :=
  ExceptT.mk (checkRet what <$> s)

-- Keep the primary diagnostic and still report a cleanup failure.
private def finishing (body : Act α) (cleanup : Act Unit) : Act α := ExceptT.mk do
  let r ← body.run
  let c ← cleanup.run
  return match r, c with
    | .error e, .error f => .error (e ++ "; cleanup: " ++ f)
    | .ok _, .error f => .error f
    | _, .ok () => r

private def closeFd (fd : Fd) : Act Unit :=
  checked "close" <| FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

-- A blocking wait is used (no spin/poll on normal execution). The retry
-- allowance keeps this an actual finite FreeSys even on persistent EINTR.
private def retryIntr (s : Sys (Ret α)) : Nat → Sys (Ret α)
  | 0 => s
  | n+1 => do
    match ← s with
    | .err .EINTR => retryIntr s n
    | r => return r

private def reap (label : String) (fd : Fd) (retries : Nat) : Act ExitStatus := do
  let r ← checked (label ++ ": wait") (retryIntr
    (FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc) retries)
  match r with
  | some ch => return ch.status
  | none => throw (label ++ ": no status from blocking wait")

-- Kill only our child, never the foreground process group. Always try wait
-- even if the child raced the signal and has already exited.
private def cancel (label : String) (fd : Fd) : Act Unit :=
  finishing (checked (label ++ ": cancel") <|
    FreeSys.call (PolyOp.mutate (.signalChild fd 9 false)).toSys hProc)
    (do let _ ← reap label fd 8; pure ())

-- Transfer an optional parent's copy of an fd to a child. Release that copy
-- on BOTH success and failure, before waiting/reading (essential for EOF).
private def launch (label : String) (spec : SpawnSpec) (giveUp : Option Fd) : Act Fd := do
  let r ← liftM (FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc)
  let releaseCopy : Act Unit := match giveUp with
    | none => pure ()
    | some fd => closeFd fd
  match r with
  | .ok child =>
    try
      releaseCopy
      return child
    catch msg =>
      finishing (throw msg) (finishing (cancel label child) (closeFd child))
  | _ => finishing (fromE (checkRet (label ++ ": spawn") r)) releaseCopy

private def during (label : String) (child : Fd) (work : Act α) : Act (α × Nat) :=
  finishing (do
    let (x, st) ← try
        let x ← work
        let st ← reap label child 8
        pure (x, st)
      catch msg => finishing (throw msg) (cancel label child)
    match st with
    | .exited n => return (x, n)
    | .signaled n => throw (label ++ ": signal " ++ toString n))
    (closeFd child)

private def runChild (label : String) (spec : SpawnSpec) (giveUp : Option Fd := none) : Act Nat := do
  let child ← launch label spec giveUp
  let (_, rc) ← during label child (pure ())
  return rc

private def success (label : String) (rc : Nat) : Act Unit := do
  unless rc == 0 do throw (label ++ ": exit " ++ toString rc)

private def terminal : List (Fd × Fd) := [(0, 0), (1, 1), (2, 2)]

private def getEnv (env : Env) (name : String) : Option Bytes :=
  (env.find? (fun e => e.1 == b name)).map Prod.snd

private def validEnv (env : Env) : Bool :=
  env.all fun (k, v) => !k.isEmpty && !k.contains 0 && !k.contains 61 && !v.contains 0

private def ws (c : UInt8) : Bool := c == 32 || (c >= 9 && c <= 13)

-- Quotes group bytes; adjacent quoted/unquoted pieces make one word.
-- A backslash quotes one byte except inside single quotes. No expansions.
private def wordsAux : Bytes → UInt8 → Bool → Bool → Bytes → List Bytes → Except String (List Bytes)
  | [], q, esc, active, rev, acc =>
    if esc || q != 0 then .error "EDITOR: unfinished quote or escape"
    else .ok ((if active then rev.reverse :: acc else acc).reverse)
  | c :: cs, q, esc, active, rev, acc =>
    if c == 0 then .error "EDITOR: NUL byte"
    else if esc then wordsAux cs q false true (c :: rev) acc
    else if c == 92 && q != 39 then wordsAux cs q true true rev acc
    else if q != 0 then
      if c == q then wordsAux cs 0 false true rev acc
      else wordsAux cs q false true (c :: rev) acc
    else if c == 34 || c == 39 then wordsAux cs c false true rev acc
    else if ws c then wordsAux cs 0 false false [] (if active then rev.reverse :: acc else acc)
    else wordsAux cs 0 false true (c :: rev) acc

private def splitBytes (sep : UInt8) : Bytes → Bytes → List Bytes
  | [], rev => [rev.reverse]
  | c :: cs, rev =>
    if c == sep then rev.reverse :: splitBytes sep cs [] else splitBytes sep cs (c :: rev)

private def findExe (name : Bytes) : List Bytes → Act Bytes
  | [] => throw "EDITOR: executable not found in PATH"
  | dir :: rest => do
    let p := (if dir.isEmpty then [46] else dir) ++ [47] ++ name
    let st ← liftM (FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs)
    if let .ok { kind := .regular, .. } := st then
      let r ← liftM (FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs)
      if let .ok () := r then return p
    findExe name rest

/-- Start the configured editor directly, attached to the caller's terminal.
    The caller is responsible for restoring its terminal modes. -/
def edit (env : List (Bytes × Bytes)) (file : String) : FreeSys CoreCaps (Except String Unit) := ExceptT.run do
  unless validEnv env do throw "editor: invalid environment"
  if file.isEmpty || (b file).contains 0 then throw "editor: invalid file"
  let raw := (getEnv env "EDITOR").getD []
  let args ← fromE <| wordsAux (if raw.all ws then b "vi" else raw) 0 false false [] []
  let cmd :: flags := args | throw "EDITOR: missing command"
  if cmd.isEmpty then throw "EDITOR: empty command"
  let exe ← if cmd.contains 47 then pure cmd else
    findExe cmd (splitBytes 58 ((getEnv env "PATH").getD (b "/usr/bin:/bin")) [])
  let operand := if file.startsWith "-" || file.startsWith "+" then "./" ++ file else file
  let spec : SpawnSpec := {
    program := exe
    argv := cmd :: (flags ++ [b operand])
    envOverride := some env
    fdMap := terminal
    newProcessGroup := false
  }
  success "editor" (← runChild "editor" spec)

-- A provider child gets one end of a close-on-exec channel. The consumer
-- takes ownership of the other end (including if its own spawn fails).
private def channel (label : String) (make : Sys (Ret (Fd × Fd)))
    (provider : Fd → SpawnSpec) (consume : Fd → Act α) : Act α := do
  let (ours, theirs) ← checked (label ++ ": channel") make
  let child ← try launch label (provider theirs) (some theirs)
    catch msg => finishing (throw msg) (closeFd ours)
  let (v, rc) ← during label child (consume ours)
  success label rc
  return v

private def readChunk (fd count : Nat) : Sys (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd count none)).toSys hIo

private def readSmall (fd : Fd) : Nat → Nat → Bytes → Act Bytes
  | 0, _, _ => throw "child output limit exceeded"
  | fuel+1, room, rev => do
    let data ← checked "read child stdout" (retryIntr (readChunk fd (min 4096 (room + 1))) 8)
    if data.isEmpty then return rev.reverse
    if room < data.size then throw "child output limit exceeded"
    readSmall fd fuel (room - data.size) (data.data.toList.reverse ++ rev)

private def capture (label : String) (s : SpawnSpec) (limit : Nat := 8192) : Act Bytes :=
  channel label (FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo)
    (fun wr => { s with fdMap := [(0, 0), (wr, 1), (2, 2)] })
    (fun rd => finishing (readSmall rd (limit + 1) limit []) (closeFd rd))

private def controlFree (s : String) : Bool :=
  s.toList.all fun c => c.toNat >= 32 && c.toNat != 127

-- No lossy decoding, whitespace trimming, or picking the first of many URLs.
private def oneLine (what : String) (out : Bytes) : Act String := do
  let 10 :: rev := out.reverse | throw (what ++ ": expected a line")
  let some s := String.fromUTF8? rev.reverse.toByteArray | throw (what ++ ": invalid UTF-8")
  unless !s.isEmpty && controlFree s do throw (what ++ ": expected a single nonempty line")
  return s

private def toolSpec (env : Env) (cwd : Option Bytes) (exe : String) (args : List String) : SpawnSpec := {
  program := b exe
  argv := b exe :: args.map b
  envOverride := some env
  cwd := cwd
  fdMap := terminal
  newProcessGroup := false
}

-- Do not inherit repository/index redirection, command, transport, pathspec
-- or dynamic-loader overrides. Keep the caller's Git identity, home and agent.
private def childEnv (env : Env) : Env :=
  let keep := ["HOME", "USER", "LOGNAME", "XDG_CONFIG_HOME", "TERM", "TZ", "SSH_AUTH_SOCK",
    "GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL"].map b
  [(b "PATH", b "/usr/bin:/bin"), (b "LC_ALL", b "C"), (b "GIT_TERMINAL_PROMPT", b "0"),
   (b "GIT_OPTIONAL_LOCKS", b "0"), (b "GIT_ALLOW_PROTOCOL", b "fd")] ++ env.filter (fun e => keep.contains e.1)

private structure Repo where
  env : Env
  root : String
  journal : List String
  remote : String
  branch : String
  key : String
  pubKey : String

private def Repo.pathspec (r : Repo) : String :=
  if r.journal.isEmpty then "." else String.intercalate "/" r.journal

private def Repo.headRef (r : Repo) : String := "refs/heads/" ++ r.branch

private def gitSpec (r : Repo) (args : List String) : SpawnSpec :=
  toolSpec r.env (some (b r.root)) "/usr/bin/git" <|
    ["--no-pager", "--literal-pathspecs", "-c", "core.hooksPath=/dev/null",
     "-c", "core.fsmonitor=false", "-c", "submodule.recurse=false",
     "-c", "maintenance.auto=false", "-c", "gc.auto=0"] ++ args

private def gitRC (r : Repo) (args : List String) : Act Nat :=
  runChild ("git " ++ args.headD "") (gitSpec r args)

private def git (r : Repo) (args : List String) : Act Unit := do
  success ("git " ++ args.headD "") (← gitRC r args)

private def query (r : Repo) (args : List String) : Act String := do
  let what := "git " ++ args.headD ""
  oneLine what (← capture what (gitSpec r args))

private def alphaNum (c : Char) : Bool :=
  ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || ('0' <= c && c <= '9')

private def idChar (c : Char) : Bool := alphaNum c || c == '_' || c == '-' || c == '.'

private def refPart (p : String) : Bool :=
  !p.isEmpty && p.toList.all idChar && !p.startsWith "." && !p.endsWith "." &&
  !p.endsWith ".lock" && (p.splitOn "..").length == 1

private def remoteOK (s : String) : Bool := refPart s && !s.startsWith "-"
private def branchOK (s : String) : Bool :=
  !s.startsWith "-" && s != "HEAD" && !s.startsWith "refs/" && (s.splitOn "/").all refPart

-- Both relative config paths refer to the caller's cwd, just as for ordinary
-- journal I/O. Never rebase a relative journal onto a different directory.
private def components (cwd s : String) : Except String (List String) := do
  if s.isEmpty || !controlFree s || s.startsWith "~" then throw "invalid or unexpanded config path"
  let abs := if s.startsWith "/" then s else cwd ++ "/" ++ s
  let xs := abs.splitOn "/"
  if xs.contains ".." then throw "parent components in config path"
  return xs.filter (fun x => !x.isEmpty && x != ".")

private def absolute (parts : List String) : String := "/" ++ String.intercalate "/" parts
private def underDir (dir base : String) : String := if dir == "/" then dir ++ base else dir ++ "/" ++ base

private def statAt (path : String) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) false))).toSys hFs

-- lstat each component, not just the last one. A missing journal suffix is
-- valid before the pull and when staging deletion of the last journal file.
private def directories (mayBeMissing : Bool) (dir : String) : List String → Act Unit
  | [] => pure ()
  | p :: ps => do
    let next := underDir dir p
    match ← liftM (statAt next) with
    | .ok {kind := .directory, ..} => directories mayBeMissing next ps
    | .err .ENOENT => unless mayBeMissing do throw "required directory is missing"
    | .ok _ => throw "config path traverses a symlink or non-directory"
    | r => discard (fromE (checkRet "inspect directory" r))

private def keyPath (parts : List String) (secret : Bool) : Act String := do
  let _ :: parents := parts.reverse | throw "empty SSH key path"
  directories false "/" parents.reverse
  let path := absolute parts
  if path.toList.any (fun c => c == '%' || c == '$') then throw "SSH key path contains interpolation"
  let st ← checked "inspect SSH key" (statAt path)
  unless st.kind == .regular do throw "SSH key must be a regular non-symlink file"
  if secret && st.nlink != 1 then throw "private SSH key must not have hard links"
  return path

private def prepare (env : Env) (root logDir remote branch key pubKey : String) : Act Repo := do
  unless validEnv env do throw "git: invalid environment"
  unless remoteOK remote && branchOK branch do throw "git: invalid remote or short branch name"
  let cwd ← if [root, logDir, key, pubKey].all (fun p => p.startsWith "/") then pure "/" else do
    let raw ← checked "getcwd" (FreeSys.call (PolyOp.getAttr .cwd).toSys hFs)
    let some s := String.fromUTF8? raw.toByteArray | throw "cwd is not UTF-8"
    unless s.startsWith "/" && controlFree s do throw "invalid cwd"
    pure s
  let rp ← fromE (components cwd root)
  let lp ← fromE (components cwd logDir)
  let kp ← fromE (components cwd key)
  let pp ← fromE (components cwd pubKey)
  unless !rp.isEmpty && rp.isPrefixOf lp do throw "journal must be within a non-root repository"
  let rel := lp.drop rp.length
  if lp.any (fun p => p.toLower == ".git") then throw "journal in Git metadata"
  if lp.isPrefixOf kp || lp.isPrefixOf pp || kp == pp then
    throw "SSH keys must be distinct and outside the journal"
  directories false "/" rp
  directories true (absolute rp) rel
  let priv ← keyPath kp true
  let pub ← keyPath pp false
  return ⟨childEnv env, absolute rp, rel, remote, branch, priv, pub⟩

-- Decode ordinary SSH URLs and scp-style Git URLs. Never interpret an
-- arbitrary URL as an ssh argument (or as a Git external remote helper).
private structure Peer where
  host : String
  user : Option String
  port : Option Nat
  path : String
  deriving Repr, BEq

private def hostWord (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "-" && !s.startsWith "." && s.toList.all idChar

private def parsePeer (authority path : String) (uri : Bool) : Except String Peer := do
  let (user, hostPort) ← match authority.splitOn "@" with
    | [h] => pure (none, h)
    | [u, h] => if hostWord u then pure (some u, h) else throw "invalid SSH user"
    | _ => throw "invalid SSH authority"
  let (host, port) ← match hostPort.splitOn ":" with
    | [h] => pure (h, none)
    | [h, p] => do
      unless uri && !p.isEmpty && p.toList.all Char.isDigit do throw "invalid SSH port"
      let some n := p.toNat? | throw "invalid SSH port"
      unless n > 0 && n <= 65535 do throw "invalid SSH port"
      pure (h, some n)
    | _ => throw "unsupported SSH host syntax"
  unless hostWord host do throw "invalid SSH host"
  let plain := if path.startsWith "/~/" then (path.drop 3).toString
    else if path.startsWith "~/" then (path.drop 2).toString else path
  let parts := (plain.splitOn "/").filter (fun p => !p.isEmpty)
  unless !parts.isEmpty && !plain.startsWith "-" &&
      parts.all (fun p => p != "." && p != ".." && p.toList.all idChar) do
    throw "unsupported SSH repository path"
  return ⟨host, user, port, (if plain.startsWith "/" then "/" else "") ++ String.intercalate "/" parts⟩

private def sshPeer (url : String) : Except String Peer := do
  if url.startsWith "ssh://" then
    let hp :: rest := ((url.drop 6).toString.splitOn "/") | throw "missing SSH authority"
    parsePeer hp ("/" ++ String.intercalate "/" rest) true
  else
    if (url.splitOn "://").length != 1 then throw "remote is not SSH"
    let [hp, p] := url.splitOn ":" | throw "remote is not a supported SSH URL"
    parsePeer hp p false

-- ssh-keygen's fingerprint, not the filename/comment. The separately
-- configured public key is an identity, not necessarily an SSH certificate.
private def fingerprint (r : Repo) (path : String) : Act String := do
  let cmd := toolSpec r.env none "/usr/bin/ssh-keygen" ["-l", "-E", "sha256", "-f", path]
  let line ← oneLine "ssh-keygen" (← capture "ssh-keygen" cmd)
  let _ :: fp :: _ := (line.splitOn " ").filter (fun s => !s.isEmpty)
    | throw "missing SSH fingerprint"
  unless fp.startsWith "SHA256:" && fp.length > 7 do throw "invalid SSH fingerprint"
  return fp

private def transportPeer (r : Repo) (push : Bool) : Act Peer := do
  let opts := if push then ["--push"] else []
  let url ← query r (["remote", "get-url"] ++ opts ++ ["--all", "--", r.remote])
  let peer ← fromE (sshPeer url)
  let expected ← fingerprint r r.pubKey
  unless (← fingerprint r r.key) == expected do throw "SSH key pair does not match"
  return peer

private def sshSpec (r : Repo) (p : Peer) (push : Bool) (fd : Fd) : SpawnSpec :=
  let port := match p.port with | some n => ["-p", toString n] | none => []
  let user := match p.user with | some u => ["-l", u] | none => []
  let service := if push then "git-receive-pack" else "git-upload-pack"
  -- The SSH protocol carries a remote command. Its service is fixed and the
  -- quoted operand contains only path-validated ASCII (including no quote).
  let args := ["-F", "/dev/null", "-T", "-oBatchMode=yes", "-oStrictHostKeyChecking=yes",
    "-oIdentitiesOnly=yes", "-oPreferredAuthentications=publickey", "-oClearAllForwardings=yes",
    "-i", r.key, "-i", r.pubKey] ++ port ++ user ++ ["--", p.host, service, "'" ++ p.path ++ "'"]
  { (toolSpec r.env none "/usr/bin/ssh" args) with fdMap := [(fd, 0), (fd, 1), (2, 2)] }

-- git-remote-fd bridges an already-connected descriptor. This allows REAL
-- argv for ssh -i; GIT_SSH_COMMAND/core.sshCommand with options use a shell.
-- No temporary agent, wrapper, private key copy or repository config edit.
private def transfer (r : Repo) (p : Peer) (push : Bool) : Act Unit :=
  channel "ssh" (FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet)
    (sshSpec r p push) fun sock => do
      let slot := if sock == 3 then 4 else 3
      let conn := "fd::" ++ toString slot
      let args := if push then
        ["push", "--no-follow-tags", "--recurse-submodules=no", "--", conn, r.headRef ++ ":" ++ r.headRef]
      else
        ["fetch", "--no-tags", "--no-prune", "--no-recurse-submodules", "--", conn, r.headRef]
      let spec := { (gitSpec r args) with fdMap := terminal ++ [(sock, slot)] }
      let label := if push then "git push" else "git fetch"
      success label (← runChild label spec (some sock))

private def checkBranch (r : Repo) : Act Unit := do
  unless (← query r ["symbolic-ref", "--quiet", "HEAD"]) == r.headRef do
    throw "not on the configured journal branch"

private def idleRepo (r : Repo) : Act Unit := do
  unless (← query r ["rev-parse", "--show-toplevel"]) == r.root do
    throw "repoRoot is not the top of the working tree"
  checkBranch r
  let dir ← query r ["rev-parse", "--absolute-git-dir"]
  for mark in ["MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD", "REBASE_HEAD",
      "rebase-merge", "rebase-apply", "sequencer", "BISECT_LOG", "index.lock"] do
    match ← liftM (statAt (underDir dir mark)) with
    | .err .ENOENT => pure ()
    | .ok _ => throw ("repository operation in progress: " ++ mark)
    | other => discard (fromE (checkRet "inspect repository state" other))
  unless (← capture "git ls-files" (gitSpec r ["ls-files", "--unmerged", "-z"]) 65536).isEmpty do
    throw "unmerged index entries"

private def statusBytes (r : Repo) (paths : List String) : Act Bytes :=
  capture "git status" (gitSpec r (["status", "--porcelain=v1", "-z", "--no-renames",
    "--untracked-files=normal", "--ignore-submodules=none", "--"] ++ paths)) 65536

private def openRepo (r : Repo) : Act Unit := do
  idleRepo r
  unless (← statusBytes r []).isEmpty do
    throw "working tree is not clean; refusing to pull"
  let p ← transportPeer r false
  -- Pull in two steps: don't touch the checkout until both ends of the
  -- transfer succeeded. No init, checkout, rebase, stash, force or reset.
  transfer r p false
  checkBranch r
  git r ["merge", "--ff-only", "--no-autostash", "--no-overwrite-ignore", "--no-edit", "FETCH_HEAD"]
  directories true r.root r.journal

private def statusXY (out : Bytes) : Except String (Bool × Bool) := do
  -- --no-renames -z: each entry is exactly XY SP <opaque path bytes> NUL.
  -- In particular neither newlines nor unusual encodings split a filename.
  let rec scan : List Bytes → Bool → Bool → Except String (Bool × Bool)
    | [[]], x, y => .ok (x, y)
    | (a :: c :: 32 :: _ :: _) :: rest, x, y => do
      if a == 63 && c == 63 then scan rest x true
      else
        unless ([32, 65, 68, 77, 84] : Bytes).contains a &&
            ([32, 65, 68, 77, 84] : Bytes).contains c && !(a == c && (a == 65 || a == 68)) do
          throw "unsupported or conflicting journal status"
        scan rest (x || a != 32) (y || c != 32)
    | _, _, _ => .error "malformed journal status"
  scan (splitBytes 0 out []) false false

private def closeRepo (r : Repo) : Act Unit := do
  idleRepo r
  let path := r.pathspec
  let (staged, unstaged) ← fromE (statusXY (← statusBytes r [path]))
  unless staged || unstaged do return ()
  if staged && unstaged then throw "mixed staged/unstaged journal changes; index left untouched"
  -- Resolve and validate the PUSH target and keypair before touching index
  -- or HEAD. A separate pushurl is not assumed to equal the fetch URL.
  let p ← transportPeer r true
  if unstaged then git r ["add", "--all", "--", path]
  match ← gitRC r ["diff", "--cached", "--quiet", "--no-ext-diff", "--no-textconv", "--", path] with
  | 0 => return ()
  | 1 => pure ()
  | n => throw ("git diff: exit " ++ toString n)
  -- --only excludes even pre-existing staged changes outside the journal.
  git r ["commit", "--only", "-m", "Update journal", "--", path]
  try
    checkBranch r
    transfer r p true
  catch msg => throw ("journal committed locally; push not confirmed: " ++ msg)

private def syncGit (closing enabled : Bool) (env : Env)
    (root logDir remote branch key pubKey : String) : Sys (Except String Unit) :=
  if !enabled then .pure (.ok ()) else ExceptT.run do
    let r ← prepare env root logDir remote branch key pubKey
    if closing then closeRepo r else openRepo r

/-- Sync a clean working tree on the configured branch by fast-forward only.
    Paths relative to cwd (and any tildes already expanded by the caller)
    must designate real, non-symlink directory components. The worktree and
    local Git configuration are trusted; the caller serializes journal use. -/
def gitOpen (c : CapsLog.Types.Config) (env : List (Bytes × Bytes)) :
    FreeSys CoreCaps (Except String Unit) :=
  syncGit false c.gitEnabled env c.repoRoot c.logDir c.remoteName c.branchName c.sshKey c.sshPubKey

/-- Commit the literal journal subtree and push just the configured branch.
    When logDir equals repoRoot the whole worktree is designated as journal.
    On push failure the local commit is preserved for manual retry. -/
def gitClose (c : CapsLog.Types.Config) (env : List (Bytes × Bytes)) :
    FreeSys CoreCaps (Except String Unit) :=
  syncGit true c.gitEnabled env c.repoRoot c.logDir c.remoteName c.branchName c.sshKey c.sshPubKey

theorem gitOpen_disabled (c : CapsLog.Types.Config) (env : List (Bytes × Bytes))
    (off : c.gitEnabled = false) : gitOpen c env = FreeSys.pure (.ok ()) := by
  simp [gitOpen, syncGit, off]

theorem gitClose_disabled (c : CapsLog.Types.Config) (env : List (Bytes × Bytes))
    (off : c.gitEnabled = false) : gitClose c env = FreeSys.pure (.ok ()) := by
  simp [gitClose, syncGit, off]

end CapsLog.Process
