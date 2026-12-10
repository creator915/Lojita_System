import CapsLog.Types
import CapsLog.Effects
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Files
open LojitaCtx.Posix CapsLog.Types CapsLog.Effects

def expand (home s : String) : String :=
  if s == "~" then home
  else if s.startsWith "~/" then joinPath home (s.drop 2).toString
  else s

def paths (home : String) (c : Config) : Config :=
  {c with logDir := expand home c.logDir, configPath := expand home c.configPath,
          repoRoot := expand home c.repoRoot, sshKey := expand home c.sshKey,
          sshPubKey := expand home c.sshPubKey}

structure RawFile where
  name : String
  date : Date
  data : Bytes
  deriving Inhabited

def optionalRead (p : String) (noFollow := true) : Journal (Option Bytes) := letI := scriptMonad; do
  match ← liftS (issue (.read p noFollow)) with
  | .err .ENOENT => return none
  | other => return some (← checked p other)

def optionalDir (p : String) : Journal (List DirEntry) := letI := scriptMonad; do
  match ← liftS (issue (.list p)) with
  | .err .ENOENT => return []
  | other => checked p other

def names (es : List DirEntry) : List String :=
  let ns := es.filterMap fun e => if e.kind == .regular then
      (String.fromUTF8? e.name.toByteArray).filter safeName
    else none
  ns.mergeSort (· ≤ ·)

def loadRaw (p : String) (parse : String → Option Date) : Journal (List RawFile) := letI := scriptMonad; do
  let ns := names (← optionalDir p)
  let mut rev := []
  for name in ns do
    if let some date := parse name then
      let data ← read (joinPath p name)
      rev := ⟨name, date, data⟩ :: rev
  return rev.reverse

def scratchDir (c : Config) := joinPath c.logDir ".scratchpad"

def scratchNames (p : String) : Journal (List String) := letI := scriptMonad; do
  let r ← liftS (call (.getAttr (.stat (.atPath none (bytes p) false))) hFs)
  if let .err .ENOENT := r then return []
  let st ← checked p r
  if st.kind != .directory then throw (p ++ " is not a scratchpad directory")
  return names (← directory p)

def loadNotes (c : Config) : Journal (List Note) := letI := scriptMonad; do
  let p := scratchDir c
  let mut rev := []
  for name in ← scratchNames p do
    if name.endsWith ".md" then
      let data ← read (joinPath p name)
      rev := ⟨name, (String.fromUTF8? data.toByteArray).getD "[Not UTF-8 text]"⟩ :: rev
  return rev.reverse

def writeChanged (p : String) (before : Option Bytes) (data : Bytes) : Journal Unit := letI := scriptMonad; do
  if let some original := before then
    let current ← read p
    if current != original then throw (p ++ " changed while it was open; not overwriting")
    save p data
  else create p data

def hex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun x => [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar])

def checkedName (s : String) : Except String String :=
  if safeName s then .ok s else .error "the log filename format must produce an ordinary filename"

def execFree (job : LojitaCtx.Posix.FreeSys CoreCaps (Except String α)) : Journal α := letI := scriptMonad; do
  check (← liftS (free job))

end CapsLog.Files
