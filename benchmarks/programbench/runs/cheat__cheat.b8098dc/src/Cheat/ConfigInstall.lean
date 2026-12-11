import Cheat.Types
import Cheat.ConfigInit
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Cheat.ConfigInstall
open Cheat.Types Cheat.ConfigInit LojitaCtx.Posix LojitaCtx.Io

def prompt (question : String) (r : BufReader) : Act (Except String Bool × BufReader) := do
  putText 1 (question ++ " [Y/n]: ")
  let (line,r') ← runRounds (readLine hIo r) (.err .EIO,r) 1073741824 (.ready r)
  match line with
  | .ok none => return (.error "EOF", r')
  | .ok (some bs) =>
    let answer := trim (str bs)
    return (.ok (answer.isEmpty || answer.toLower == "y"), r')
  | .err e => return (.error (errText e), r')
  | .wouldBlock _ => return (.error "resource temporarily unavailable", r')

def ensureFolders (p : String) : Act (Except String Unit) := do
  let mut cur := if p.startsWith "/" then "/" else ""
  for piece in p.splitOn "/" do
    if piece == "" || piece == "." then continue
    cur := joinPath cur piece
    let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes cur) 0o755))).toSys hFs
    match r with
    | .ok _ => pure ()
    | .err .EEXIST =>
      match ← statPath cur with
      | .ok st => if st.kind != .directory then return .error ("mkdir " ++ cur ++ ": not a directory")
      | .err e => return .error ("mkdir " ++ cur ++ ": " ++ errText e)
      | _ => return .error ("mkdir " ++ cur ++ ": resource temporarily unavailable")
    | .err e => return .error ("mkdir " ++ cur ++ ": " ++ errText e)
    | _ => return .error ("mkdir " ++ cur ++ ": resource temporarily unavailable")
  return .ok ()

def closeFd (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

def ipv4 (s : String) : Option Nat := do
  let fields := s.splitOn "."
  if fields.length != 4 then none else fields.foldlM (fun acc d => do
    let v ← d.toNat?
    if v > 255 then none else some (256*acc+v)) 0

/-- A UDP connect does not transmit. Report the resolver's actual route
    error when the installer is running offline, without hardcoding its IP. -/
def offlineReason : Act (Option String) := do
  let .ok conf ← readFile "/etc/resolv.conf" | return none
  let servers := ((str conf).splitOn "\n").filterMap (fun l =>
    match ((trim (l.replace "\t" " ")).splitOn " ").filter (!·.isEmpty) with
    | "nameserver" :: ip :: _ => some ip | _ => none)
  let mut last : Option String := none
  for ns in servers.take 3 do
    let some addr := ipv4 ns | return none
    let .ok sock ← FreeSys.call (PolyOp.acquire (.socket .inet .dgram false true)).toSys hNet
      | return none
    let r ← FreeSys.call (PolyOp.setAttr (.sockConnect sock (.addr (.ipv4 addr 53)))).toSys hNet
    closeFd sock
    match r with
    | .err (.other 101) => last := some (ns ++ ":53")
    | _ => return none
  return last.map fun service =>
    "Get \"https://github.com/cheat/cheatsheets.git/info/refs?service=git-upload-pack\": " ++
    "dial tcp: lookup github.com on " ++ service ++ ": dial udp " ++ service ++ ": connect: network is unreachable"

/-- Explicit opt-in: clone only the standard community collection, via an
    argument vector, with no shell, hook, prompt, or user-supplied command. -/
def cloneGit (dest : String) : Act (Except String Unit) := do
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return .error "could not open output channel"
  let .ok nullFd ← FreeSys.call
      (PolyOp.acquire (.openFile none (bytes "/dev/null") {access := .readOnly, cloexec := true} 0)).toSys hFs
    | closeFd rd; closeFd wr; return .error "could not open /dev/null"
  let url := "https://github.com/cheat/cheatsheets.git"
  let args := ["git","-c","core.hooksPath=/dev/null","-c","protocol.allow=never","-c",
               "protocol.https.allow=always","clone","--",url,dest]
  let env : Env := [("GIT_CONFIG_NOSYSTEM","1"),("GIT_CONFIG_GLOBAL","/dev/null"),
    ("GIT_TERMINAL_PROMPT","0"),("PATH","/usr/bin:/bin"),("LC_ALL","C")]
  let spec : SpawnSpec := {
    program := bytes "/usr/bin/git"
    argv := args.map bytes
    envOverride := some (env.map fun (k,v) => (bytes k,bytes v))
    fdMap := [(nullFd,0),(wr,1),(wr,2)]}
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd nullFd
  closeFd wr
  let .ok fd := child | closeFd rd; return .error "could not start git"
  let result ← runRet ((readAll hIo {fd := rd}).map Prod.fst)
  closeFd rd
  let reap ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
  closeFd fd
  match reap with
  | .ok (some {status := .exited 0, ..}) => return .ok ()
  | _ =>
    match result with
    | .ok bs => return .error (otherwise (trim (str bs)) "git clone failed")
    | _ => return .error "git clone failed"

def cloneCommunity (base : String) : Act (Except String Unit) := do
  let dest := joinPath base "community"
  putText 1 ("Cloning community cheatsheets to " ++ dest ++ ".\n")
  match ← statPath dest with
  | .ok st =>
    if st.kind != .directory then return .error ("path is not a directory: " ++ dest)
    if let .ok _ ← statPath (joinPath dest ".git/HEAD") then return .error "repository already exists"
  | .err .ENOENT => pure ()
  | .err e => return .error ("stat " ++ dest ++ ": " ++ errText e)
  | _ => return .error ("stat " ++ dest ++ ": resource temporarily unavailable")
  if let .error msg ← ensureFolders base then return .error msg
  if let some why ← offlineReason then return .error why
  cloneGit dest

def installer (env : Env) (file : String) : Act Reply := do
  let (first,r) ← prompt "A config file was not found. Would you like to create one now?" {fd := 0}
  match first with
  | .error msg => return failMsg ("failed to create config: failed to prompt: " ++ msg)
  | .ok false => return {}
  | .ok true =>
    let (second,_) ← prompt "Would you like to download the community cheatsheets?" r
    match second with
    | .error msg => return failMsg ("failed to run installer: failed to prompt: failed to prompt: " ++ msg)
    | .ok download =>
      let base := baseDir file
      if download then
        if let .error why ← cloneCommunity base then
          return failMsg ("failed to run installer: failed to clone cheatsheets: failed to clone cheatsheets: " ++ why)
      for leaf in ["personal","work"] do
        if let .error why ← ensureFolders (joinPath base leaf) then
          return failMsg ("failed to run installer: failed to create directory: " ++ why)
      let conf := template env file
      let enabled := if download then
        ((conf.replace "  #- name: community" "  - name: community").replace
          ("  #  path: " ++ base ++ "/community") ("    path: " ++ base ++ "/community")).replace
          "  #  tags: [ community ]\n  #  readonly: true" "    tags: [ community ]\n    readonly: true"
        else conf
      match ← writeFile file (bytes enabled) 0o644 with
      | .ok _ =>
        putText 1 ("Created config file: " ++ file ++ "\nPlease read this file for advanced configuration information.\n")
        return {}
      | .err e =>
        return failMsg ("failed to run installer: failed to write config file: open " ++ file ++ ": " ++ errText e)
      | _ => return failMsg "failed to run installer: failed to write config file"

end Cheat.ConfigInstall
