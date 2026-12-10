import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Storage
import CapsLog.Editing
import CapsLog.Filenames
import CapsLog.Vault
import CapsLog.Session
import CapsLog.Driver
import CapsLog.Tests.Fixture
import LojitaCtx.Posix.Program
namespace CapsLog.Tests.Interactive
open CapsLog.Types CapsLog.Runtime CapsLog.Storage CapsLog.Tests.Fixture

def exercise (root : String) : Job Unit := letI := workMonad; do
  let cfg : Config := {dir := joinPath root "days", events := [⟨"Leap day",29,2,"anniversaries"⟩]}
  let parse := Filenames.parseDate cfg.format
  let fs ← scan cfg.dir parse
  let j ← unlock Vault.cipher cfg (throw "Unexpected prompt") fs
  let env := [("PATH","/usr/bin:/bin"), ("HOME", root), ("EDITOR","/bin/true")]
  Session.browse CapsLog.Driver.front Vault.cipher env cfg parse (Filenames.formatDate cfg.format) ⟨2024,2,29⟩ j
  if (← readOpt (joinPath cfg.dir "d24_02_29.md")).isSome then throw "Confirmed deletion did not take effect"
  let note := joinPath (scratchDir cfg.dir) "note-0002.md"
  if (← readOpt note) != some [] then throw "New scratch was not created"
  remove note
  saveFile (joinPath cfg.dir "d24_02_29.md") data1
  inspectData root false
  console 1 "Interactive navigation, confirmation, and scratch editing passed\n"

def command : Job UInt32 := letI := workMonad; do
  let root ← setup
  finallyJob (do exercise root; return 0) (cleanup root)

def app := (CapsLog.Boot.result command).machine

end CapsLog.Tests.Interactive
