import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ds.Types
import Ds.Info
import Ds.Host
namespace Ds.Repo
open LojitaCtx.Posix Ds.Types Ds.Info Ds.Host

def statuses := ["pending","deferred","active","delegated","resolved","recurring","paused","template"]

def setup (repo : String) : Job (Option Output) := letI := jobMonad; do
  let msg := some (fail "Failed to create directory in git repository")
  if let .err .ENOENT ← stat repo then
    let .ok _ ← mkdir repo | return msg
    if (← git repo ["init"]) != 0 then return some (fail "Failed to run git cmd.")
    printOut "\nAdd a remote repository with:\n\n\tdstask git remote add origin <repo>\n\n"
  let d := repo ++ "/.git/dstask"
  if let .err .ENOENT ← stat d then
    let .ok _ ← mkdir d | return msg
  return none

def gitCmd (c : Config) (cmd : String) : Job Output := letI := jobMonad; do
  let err := fail "Failed to run git cmd."
  if cmd == "sync" then
    if (← git c.repo ["pull","--no-rebase"]) != 0 then return err
    if (← git c.repo ["push"]) != 0 then return err
  else if cmd == "undo" then
    let n := if c.args.length == 2 then c.args[1]?.getD "" else "1"
    let some k := n.toInt? | return {err := usage "undo"}
    if (← git c.repo ["revert","--no-edit","HEAD~" ++ toString k ++ ".."]) != 0 then return err
  else
    if (← git c.repo (c.args.drop 1)) != 0 then return err
  return {}

end Ds.Repo
