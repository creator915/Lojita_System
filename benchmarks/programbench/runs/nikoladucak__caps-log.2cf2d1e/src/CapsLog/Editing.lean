import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Storage
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Editing
open LojitaCtx.Posix CapsLog.Types CapsLog.Runtime CapsLog.Storage

def temporaryName (nonce : Bytes) : String :=
  ".caps-log-edit-" ++ String.ofList (nonce.flatMap fun b =>
    [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

-- This directory is private and acquired exclusively by this instance. Do not
-- follow any symlink an editor may have created for a swap or backup file.
def discardPrivateDir (path : String) : Job Unit := letI := workMonad; do
  for e in ← listDir path do
    let child := bytes (path ++ "/") ++ e.name
    let _ ← insist "remove temporary editor file"
      (← request (.mutate (.graph (.unlink none child (e.kind = .directory)))) hFs)
  insist "remove temporary editor directory" (← request (.mutate (.graph (.unlink none (bytes path) true))) hFs)

def withPrivateCopy (env : Env) (name : String) (data : Bytes) (editor : String → Job Unit) :
    Job Bytes := letI := workMonad; do
  let candidate := getEnv env "XDG_RUNTIME_DIR"
  let base := if candidate.startsWith "/" then candidate else "/tmp"
  let path := joinPath base (temporaryName (← entropy 16))
  let _ ← insist "create private editing directory"
    (← request (.mutate (.graph (.mkdir none (bytes path) 0o700))) hFs)
  finallyJob (do
    let tmp := joinPath path name
    createOnly tmp data
    editor tmp
    readFile tmp) (discardPrivateDir path)

def target (j : Journal K) (s : Types.Screen) (fmt : Date → String) : Kind × String × Option Page :=
  let existing := selectedPage j.pages s
  match existing with
  | some p => (p.kind,p.name,existing)
  | none =>
    if s.scratch then (.note, nextNoteName j.pages, none)
    else (.day s.cursor, fmt s.cursor, none)

def safeName (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && !(s.toList.any (fun c => c == '/' || c.toNat == 0))

def ensureNotes (dir : String) : Job Unit := letI := workMonad; do
  let path := scratchDir dir
  match ← request (.mutate (.graph (.mkdir none (bytes path) 0o700))) hFs with
  | .ok _ => return ()
  | .err .EEXIST =>
    let st ← insist path (← request (.getAttr (.stat (.atPath none (bytes path) false))) hFs)
    if st.kind != FileKind.directory then throw "Scratchpad path is not a directory"
  | r => insist path r

def edit {K : Type} (c : Cipher K) (env : Env) (cfg : Config) (parse : String → Option Date)
    (fmt : Date → String) (editor : String → Job Unit) (j : Journal K) (s : Types.Screen) :
    Job Unit := letI := workMonad; do
  let (kind,n,old) := target j s fmt
  if !safeName n then throw "Not a valid entry filename"
  match kind with
  | .day d =>
    if parse n != some d then throw "The selected date cannot be represented by this filename format"
  | .note => ensureNotes cfg.dir
  let path := filePath cfg.dir kind n
  let data := (old.map Page.clear).getD (match kind with | .day d => header d | .note => [])
  unchanged path (old.map (fun p => p.data))
  if j.key.isNone then
    if old.isNone then createOnly path data
    editor path
  else
    let changed ← withPrivateCopy env n data editor
    unchanged path (old.map (fun p => p.data))
    if changed != data || old.isNone then
      let stored ← transform c j.key changed
      if old.isNone then createOnly path stored else saveFile path stored

def erase (dir : String) (p : Page) : Job Unit := letI := workMonad; do
  let path := filePath dir p.kind p.name
  unchanged path (some p.data)
  remove path

def refresh {K : Type} (c : Cipher K) (dir : String) (parse : String → Option Date)
    (j : Journal K) : Job (Journal K) := letI := workMonad; do
  let fs ← scan dir parse
  let clean ← checkE (decodeFiles c j.key false fs)
  return {j with pages := clean}

end CapsLog.Editing
