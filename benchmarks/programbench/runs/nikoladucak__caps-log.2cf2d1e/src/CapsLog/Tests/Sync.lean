import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Process
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Tests.Sync
open LojitaCtx.Posix CapsLog.Types CapsLog.Runtime

def git (env : Env) (args : List String) : Job Unit := letI := workMonad; do
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/git"
    argv := ("git" :: args).map bytes
    envOverride := some (env.map fun (k,v) => (bytes k,bytes v))
    fdMap := [(0,0),(1,1),(2,2)]
    newProcessGroup := false }
  let fd ← insist "git fixture setup" (← request (.acquire (.spawnChild spec)) hProc)
  finallyJob (do
    match ← insist "wait git" (← request (.observe (.childReap fd false)) hProc) with
    | some {status := .exited 0, ..} => return ()
    | _ => throw ("fixture git failed: " ++ String.intercalate " " args)) (closeFd fd)

def exercise : Job UInt32 := letI := workMonad; do
  let cwd := stringOf (← insist "cwd" (← request (.getAttr .cwd) hFs))
  let home := joinPath cwd "home"
  let origin := joinPath cwd "upstream.git"
  let logRepo := joinPath cwd "log repo"
  let rel := "days [fixture]"
  let days := joinPath logRepo rel
  let peer := joinPath cwd "peer"
  let bin := joinPath home "bin"
  let env := [("HOME",home),("PATH",bin ++ ":/bin:/usr/bin"),("CAPS_FIXTURE_REPO", origin),
    ("GIT_AUTHOR_NAME","Fixture"),("GIT_AUTHOR_EMAIL","fixture@localhost"),
    ("GIT_COMMITTER_NAME","Fixture"),("GIT_COMMITTER_EMAIL","fixture@localhost")]
  mkdirs bin
  let exe ← insist "locate argv-only test peer" (← request (.getAttr (.readlink none (bytes "/proc/self/exe"))) hFs)
  let _ ← insist "install test transport" (← request (.mutate (.graph (.symlink exe none (bytes (joinPath bin "ssh"))))) hFs)
  createOnly (joinPath home "ssh-key") (bytes "test only")
  createOnly (joinPath home "ssh-key.pub") (bytes "test only")
  git env ["init", "--bare", "-b", "main", origin]
  git env ["init", "-b", "main", logRepo]
  mkdirs days
  createOnly (joinPath days "d24_06_01.md") (bytes "# first\n")
  createOnly (joinPath logRepo "outside") (bytes "initial")
  git env ["-C",logRepo,"add","-A"]
  git env ["-C",logRepo,"commit","-m","Initial log directory"]
  git env ["-C",logRepo,"remote","add","origin",origin]
  git env ["-C",logRepo,"push","origin","main"]
  git env ["clone","--branch","main",origin,peer]
  let note := "d24_06_02.md"
  createOnly (joinPath (joinPath peer rel) note) (bytes "remote entry")
  git env ["-C",peer,"add","-A"]
  git env ["-C",peer,"commit","-m","Add remote entry"]
  git env ["-C",peer,"push","origin","main"]
  let g : GitConfig := {root := logRepo, enabled := true, branch := "main", key := joinPath home "ssh-key", pubKey := joinPath home "ssh-key.pub"}
  git env ["-C",logRepo,"remote","set-url","origin","ssh://caps-fixture.invalid/journal"]
  let cfg : Config := {dir := days, git := g}
  CapsLog.Process.pull env cfg
  if (← readFile (joinPath days note)) != bytes "remote entry" then throw "Missing fast-forwarded entry"
  saveFile (joinPath days note) (bytes "edited local entry")
  saveFile (joinPath logRepo "outside") (bytes "leave me staged but uncommitted")
  git env ["-C",logRepo,"add","outside"]
  CapsLog.Process.push env cfg
  git env ["-C",peer,"pull","--ff-only"]
  if (← readFile (joinPath (joinPath peer rel) note)) != bytes "edited local entry" then throw "Entry not pushed"
  if (← readFile (joinPath peer "outside")) != bytes "initial" then throw "Committed outside log subtree"
  CapsLog.Process.push env cfg
  match ← attempt (CapsLog.Process.pull env {cfg with dir := home}) with
  | .ok _ => throw "Accepted unrelated log subtree"
  | .error _ => pure ()
  console 1 "Local remote pull, path-limited commit, push, and clean re-push passed\n"
  return 0

-- Fixed local peer for an end-to-end Git protocol test. This test binary is
-- not part of CapsLog.Main. No SSH server, shell, keys or network are needed.
def testPeer (env : Env) (args : List String) : Job UInt32 := letI := workMonad; do
  let repo := getEnv env "CAPS_FIXTURE_REPO"
  if !repo.endsWith "/upstream.git" || !args.contains "caps-fixture.invalid" then throw "Unexpected test peer"
  let binary ← match args.getLast? with
    | some "git-upload-pack '/journal'" => pure "git-upload-pack"
    | some "git-receive-pack '/journal'" => pure "git-receive-pack"
    | _ => throw "Unexpected test service"
  let sp : SpawnSpec := {
    program := bytes ("/usr/bin/" ++ binary)
    argv := [bytes binary,bytes repo]
    fdMap := [(0,0),(1,1),(2,2)]
    newProcessGroup := false }
  let fd ← insist "start peer" (← request (.acquire (.spawnChild sp)) hProc)
  finallyJob (do
    match ← insist "wait peer" (← request (.observe (.childReap fd false)) hProc) with
    | some {status := .exited n, ..} => return UInt32.ofNat n
    | _ => throw "Fixture peer stopped") (closeFd fd)

def command : Job UInt32 := letI := workMonad; do
  let env ← CapsLog.Boot.environment
  let args ← CapsLog.Boot.args
  if let some code ← CapsLog.Process.sshHelper? env args then return code
  if !args.isEmpty then testPeer env args else exercise

def app := (CapsLog.Boot.result command).machine

end CapsLog.Tests.Sync
