import Jot.Types
import Jot.Fs
import Jot.Cli
import Jot.Store
import Jot.Config
import Jot.Vault
import Jot.Items
import Jot.Mutate
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Jot.Main
open Jot.Types Jot.Fs LojitaCtx.Posix

def dispatch (s : JState) (c : Cmd) : Act (JState × Reply) :=
  match c.name with
  | "vault" | "enter" => Jot.Vault.run s c
  | "config" => Jot.Config.run s c
  | "note" | "folder" | "open" | "opdir" | "list" | "chdir" => Jot.Items.run s c
  | _ => Jot.Mutate.run s c

def execute (p : Jot.Store.Layout) (c : Cmd) : Act Reply := letI := actMonad; do
  let s ← Jot.Store.loadAt p
  let (new, r) ← dispatch s c
  Jot.Store.saveChanges p s new
  return r

def emit (r : Reply) : Act UInt32 := letI := actMonad; do
  if !r.out.isEmpty then writeFd 1 r.out
  if !r.err.isEmpty then writeFd 2 r.err
  return r.code

def run : Act UInt32 := letI := actMonad; do
  let args ← getArgs
  let name ← progName
  match Jot.Cli.parse (if name.isEmpty then "jt" else name) args with
  | .error r => emit r
  | .ok cmd =>
    let p := Jot.Store.layout (← env)
    emit (← execute p cmd)

def app := run.run
end Jot.Main
