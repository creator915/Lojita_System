import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Crypto
import CapsLog.Vault
import CapsLog.Filenames
import CapsLog.Storage
import CapsLog.Editing
import CapsLog.Tests.Fixture
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace CapsLog.Tests.Archive
open LojitaCtx.Posix CapsLog.Types CapsLog.Runtime CapsLog.Storage CapsLog.Tests.Fixture

def cfgFor (root : String) : Config := {dir := joinPath root "days", password := "test passphrase"}
def noPrompt : Job String := letI := workMonad; throw "Unexpected password prompt"

def useCfg (cfg : Config) : Job (Journal Crypto.Keys) := letI := workMonad; do
  unlock Vault.cipher cfg noPrompt (← scan cfg.dir (Filenames.parseDate cfg.format))

def reject {α : Type} (task : Job α) (msg : String) : Job Unit := letI := workMonad; do
  match ← attempt task with
  | .ok _ => throw msg
  | .error _ => return ()

def checks (root : String) : Job Unit := letI := workMonad; do
  let cfg := cfgFor root
  let original := joinPath cfg.dir "d24_02_29.md"
  let binary := joinPath cfg.dir "d24_03_01.md"
  let parser := Filenames.parseDate cfg.format
  reject (useCfg cfg) "Allowed a password for plaintext logs"
  let j ← useCfg {cfg with encrypt := true}
  inspectData root true
  let first ← readFile original
  let second ← readFile binary
  if (first.drop 25).take 16 == (second.drop 25).take 16 then throw "Reused the nonce for two entries"
  reject (useCfg {cfg with password := "wrong", decrypt := true}) "Accepted a wrong password"
  if (← readFile original) != first then throw "Wrong password modified a file"
  let bad := ((second.take (second.length-1)) ++ [second.getLast?.getD 0 ^^^ 1])
  saveFile binary bad
  reject (useCfg {cfg with decrypt := true}) "Accepted tampering"
  if (← readFile original) != first then throw "Preflight decrypted another page before rejecting a bad tag"
  saveFile binary second
  let d := {year := 2024,month := 2, day := 29 : Date}
  let screen : Types.Screen := {today := d, cursor := d}
  let newData := data1 ++ bytes "After editing.\n"
  let editor := fun path => (do
    if path == original || (← readFile path) != data1 then throw "Editor did not receive a private cleartext copy"
    if (← readFile original) != first then throw "Encrypted original changed during edit"
    saveFile path newData : Job Unit)
  Editing.edit Vault.cipher [] cfg parser (Filenames.formatDate cfg.format) editor j screen
  let after ← readFile original
  if after == newData || after == first then throw "Edited value was not encrypted"
  let view ← Editing.refresh Vault.cipher cfg.dir parser j
  if ((selectedPage view.pages screen).map Page.clear) != some newData then throw "Edited page lost"
  -- Restore the authentic initial ciphertext before verifying the byte-for-byte round trip.
  saveFile original first
  let _ ← useCfg {cfg with decrypt := true}
  inspectData root false
  console 1 "Password rejection, tamper rejection, IV separation, private edit, and binary round trip passed\n"

def command : Job UInt32 := letI := workMonad; do
  let root ← setup
  finallyJob (do
    checkScan root
    checks root
    return 0) (cleanup root)

def app := (CapsLog.Boot.result command).machine

end CapsLog.Tests.Archive
