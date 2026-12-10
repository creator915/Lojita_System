import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Options
import CapsLog.Filenames
import CapsLog.Storage
import CapsLog.Session
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Command
open CapsLog.Types CapsLog.Runtime CapsLog.Storage

structure Services (K : Type) where
  cipher : Cipher K
  view : Session.Front
  today : Env → Job Date
  passwordPrompt : Job String
  pull : Env → Config → Job Unit
  push : Env → Config → Job Unit
  sshHelper? : Env → List String → Job (Option UInt32)

def absolute (home cwd p : String) : Except String String := do
  if p.isEmpty || p.toList.any (fun c => c.toNat == 0) then throw "Invalid empty or NUL-containing path"
  if (p == "~" || p.startsWith "~/") && home.isEmpty then throw "HOME is not set"
  let p := expandHome home p
  return if p.startsWith "/" then p else joinPath cwd p

def paths (cfg : Config) (home cwd : String) : Except String Config := do
  let dir ← absolute home cwd cfg.dir
  if !cfg.git.enabled then return {cfg with dir}
  let root ← absolute home cwd cfg.git.root
  let key ← absolute home cwd cfg.git.key
  let pubKey ← absolute home cwd cfg.git.pubKey
  return {cfg with dir, git := {cfg.git with root, key, pubKey}}

/-- Bulk transformations are local: in particular decrypting files does not
publish plaintext to the configured remote. Only ordinary journal sessions sync. -/
def execute {K : Type} (sys : Services K) (env : Env) (args : List String) : Job UInt32 :=
  letI := workMonad; do
    if let some status ← sys.sshHelper? env args then return status
    let (help, config, cli) ← checkE (Options.parseArgs args)
    if help then
      console 1 Options.helpText
      return 0
    let home := getEnv env "HOME"
    let cwd := stringOf (← insist "current directory" (← request (.getAttr .cwd) hFs))
    let ini ← match config with
      | some path => do
        let p ← checkE (absolute home cwd path)
        Boot.loadIni home (some p)
      | none => if home.isEmpty then pure "" else Boot.loadIni home none
    let cfg ← checkE ((Options.configure ini cli).bind (fun cfg => paths cfg home cwd))
    let _ ← checkE (Filenames.checkFormat cfg.format)
    if !cfg.decrypt && !cfg.git.enabled then mkdirs cfg.dir
    withLock cfg.dir (do
      let bulk := cfg.encrypt || cfg.decrypt
      if !bulk then sys.pull env cfg
      let parse := Filenames.parseDate cfg.format
      let fs ← scan cfg.dir parse
      let j ← unlock sys.cipher cfg sys.passwordPrompt fs
      if !bulk then
        let day ← sys.today env
        Session.browse sys.view sys.cipher env cfg parse (Filenames.formatDate cfg.format) day j
        sys.push env cfg
      return 0)

end CapsLog.Command
