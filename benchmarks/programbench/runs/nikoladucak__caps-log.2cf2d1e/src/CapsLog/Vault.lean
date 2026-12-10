import CapsLog.Types
import CapsLog.Effects
import CapsLog.Files
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Vault
open LojitaCtx.Posix CapsLog.Types CapsLog.Effects CapsLog.Files

structure Codec where
  locked : Bytes → Bool
  encode : String → Bytes → Bytes → Except String Bytes
  decode : String → Bytes → Except String Bytes

def password (c : Config) : Except String String :=
  match c.password with
  | some pw => if pw.isEmpty then .error "password may not be empty" else .ok pw
  | none => .error "a password is required (use --password)"

def encode (codec : Codec) (pw : String) (data : Bytes) : Journal Bytes := letI := scriptMonad; do
  let nonce ← entropy 32
  check (codec.encode pw nonce data)

def body (codec : Codec) (c : Config) (f : RawFile) : Except String Bytes := do
  if codec.locked f.data then
    match codec.decode (← password c) f.data with
    | .ok b => return b
    | .error msg => throw (f.name ++ ": " ++ msg)
  else if c.password.isSome then
    throw (f.name ++ ": password supplied for an unencrypted log")
  else return f.data

def entries (codec : Codec) (c : Config) (fs : List RawFile) : Except String (List Entry) :=
  fs.mapM fun f => do
    let b ← body codec c f
    return {date := f.date, name := f.name, body := (String.fromUTF8? b.toByteArray).getD "[Not UTF-8 text]"}

/-- Stage and validate every selected conversion before changing the first file. Re-running
the operation after a filesystem error finishes a mixed directory without double encryption. -/
def convert (codec : Codec) (c : Config) (fs : List RawFile) : Journal Unit := letI := scriptMonad; do
  let pw ← check (password c)
  if c.decrypt && !(fs.any (fun f => codec.locked f.data)) && !fs.isEmpty then
    throw "the log directory is not encrypted"
  let mut writes : List (RawFile × Bytes) := []
  for f in fs do
    if codec.locked f.data then
      let data ← check (codec.decode pw f.data)
      if c.decrypt then writes := (f, data) :: writes
    else if c.encrypt then
      let encrypted ← encode codec pw f.data
      writes := (f, encrypted) :: writes
  for (f, data) in writes.reverse do
    writeChanged (joinPath c.logDir f.name) (some f.data) data

def tempDir (env : List (Bytes × Bytes)) : Journal String := letI := scriptMonad; do
  let base := (envVar env "TMPDIR").filter (fun s => s.startsWith "/")
  let n ← entropy 16
  let p := joinPath (base.getD "/tmp") ("caps-log-" ++ hex n)
  let _ ← need p (call (.mutate (.graph (.mkdir none (bytes p) 0o700))) hFs)
  return p

def cleanup (dir : String) : Journal Unit := letI := scriptMonad; do
  for f in ← directory dir do
    if f.kind != .directory then
      let p := bytes (joinPath dir "") ++ f.name
      let _ ← need dir (call (.mutate (.graph (.unlink none p false))) hFs)
  unlink dir true

/-- The external editor sees a user-private temporary file, never the ciphertext path.
Read back from disk (editors commonly replace the inode) and clean up even on error. -/
def editPrivate (env : List (Bytes × Bytes)) (name : String) (initial : Bytes)
    (editor : String → Journal Unit) : Journal Bytes := letI := scriptMonad; do
  let dir ← tempDir env
  let path := joinPath dir name
  let editCopy : Journal Bytes := do
    create path initial
    editor path
    read path
  let result ← liftS editCopy.run
  let cleanupResult ← liftS (cleanup dir).run
  if let .error err := cleanupResult then
    throw ("could not clean up private editor directory " ++ dir ++ ": " ++ err)
  check result

def editDay (codec : Codec) (c : Config) (env : List (Bytes × Bytes)) (day : Date)
    (expectedName : String) (template : Bytes) (files : List RawFile)
    (editor : String → Journal Unit) : Journal Unit := letI := scriptMonad; do
  let old := files.find? (fun f => f.date == day)
  let name ← check (checkedName ((old.map RawFile.name).getD expectedName))
  let path := joinPath c.logDir name
  mkdirs c.logDir
  if let some pw := c.password then
    let initial ← match old with
       | none => pure template
       | some f => check (body codec c f)
    let updated ← editPrivate env name initial editor
    if updated != initial || old.isNone then
      writeChanged path (old.map RawFile.data) (← encode codec pw updated)
  else
    if old.isNone then
      create path template
    else
      if (old.bind (fun f => String.fromUTF8? f.data.toByteArray)).isNone then
        throw (path ++ ": not a recognized encrypted entry or UTF-8 Markdown; not opening it as plaintext")
      let st ← need path (call (.getAttr (.stat (.atPath none (bytes path) false))) hFs)
      if st.kind != .regular then throw (path ++ " is not a regular file")
    let result ← liftS (editor path).run
    if let .error msg := result then
      if old.isNone then
        let disk ← optionalRead path
        if disk == some template then unlink path
      throw msg

end CapsLog.Vault
