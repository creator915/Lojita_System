import CapsLog.Types
import CapsLog.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Storage
open CapsLog.Types CapsLog.Runtime LojitaCtx.Posix

structure Cipher (K : Type) where
  deriveKey : String → Bytes → K
  wrap : K → Bytes → Bytes → Bytes → Option Bytes
  openLog : K → Bytes → Option Bytes
  saltOf? : Bytes → Option Bytes
  isEncrypted : Bytes → Bool

structure Keyring (K : Type) where
  key : K
  salt : Bytes

inductive Kind where
  | day (d : Date)
  | note
  deriving Inhabited, BEq

structure File where
  name : String
  kind : Kind
  data : Bytes

structure Page extends File where
  clear : Bytes

def scratchDir (dir : String) := joinPath dir "scratchpad"
def keyPath (dir : String) := joinPath dir ".caps-log-keycheck"
def keyText := bytes "Caps-Log key check, version 1\n"

def filePath (dir : String) (k : Kind) (name : String) : String :=
  joinPath (match k with | .day _ => dir | .note => scratchDir dir) name

def noteNumber (s : String) : Option Nat :=
  if s.startsWith "note-" && s.endsWith ".md" then
    ((s.drop 5).dropEnd 3).toString.toNat?
  else none

def regularNames (es : List DirEntry) : List String :=
  (es.filterMap fun e =>
    if e.kind = .regular then String.fromUTF8? e.name.toByteArray else none).mergeSort (· ≤ ·)

def scanDir (dir : String) (parse : String → Option Kind) : Job (List File) := letI := workMonad; do
  let names := regularNames (← listDir dir)
  let mut files := []
  for n in names do
    if let some k := parse n then
      files := ⟨n,k,← readFile (joinPath dir n)⟩ :: files
  return files.reverse

def scan (dir : String) (parse : String → Option Date) : Job (List File) := letI := workMonad; do
  let logs ← scanDir dir (fun n => (parse n).map Kind.day)
  let sd := scratchDir dir
  match ← request (.getAttr (.stat (.atPath none (bytes sd) false))) hFs with
  | .err .ENOENT => return logs
  | r =>
    let st ← insist sd r
    if st.kind != FileKind.directory then return logs
    let notes ← scanDir sd (fun n => (noteNumber n).map (fun _ => Kind.note))
    return logs ++ notes

def withLock {α : Type} (dir : String) (f : Job α) : Job α := letI := workMonad; do
  let fd ← insist dir (← request (.acquire (.openFile none (bytes dir)
    {directory := true, cloexec := true} 0)) hFs)
  finallyJob (do
    match ← request (.setAttr (.flock fd true false true)) hFs with
    | .err .EAGAIN | .wouldBlock _ => throw "Another process is using this journal"
    | r => let _ ← insist "lock journal" r; f) (closeFd fd)

def decodeFiles {K : Type} (c : Cipher K) (ring : Option (Keyring K)) (mixed : Bool)
    (files : List File) : Except String (List Page) :=
  files.mapM fun f => do
    if c.isEncrypted f.data then
      let some k := ring | throw "Password required for encrypted logs"
      let some salt := c.saltOf? f.data | throw ("Invalid encrypted file: " ++ f.name)
      if salt != k.salt then throw "Encrypted logs use different repository salts"
      let some plain := c.openLog k.key f.data | throw "Incorrect password or damaged encrypted log"
      return ⟨f,plain⟩
    else
      if ring.isSome && !mixed then
        throw "Mixture of plaintext and encrypted logs. Finish --encrypt or --decrypt first"
      return ⟨f,f.data⟩

def transform {K : Type} (c : Cipher K) (k : Option (Keyring K)) (plain : Bytes) : Job Bytes :=
  letI := workMonad; do
    match k with
    | none => return plain
    | some ring =>
      let iv ← entropy 16
      let some sealedData := c.wrap ring.key ring.salt iv plain | throw "Invalid key material; file not written"
      return sealedData

structure Journal (K : Type) where
  key : Option (Keyring K)
  pages : List Page

def unchanged (path : String) (old : Option Bytes) : Job Unit := letI := workMonad; do
  if (← readOpt path) != old then throw ("File changed; not overwriting: " ++ path)

-- Authenticate every encrypted input before the first write. The marker is
-- installed first and removed last, so an interrupted batch can be resumed.
def unlock {K : Type} (c : Cipher K) (cfg : Config) (ask : Job String) (files : List File) :
    Job (Journal K) := letI := workMonad; do
  let marker ← readOpt (keyPath cfg.dir)
  let encrypted := files.find? (fun f => c.isEncrypted f.data)
  let sample := marker.orElse (fun _ => encrypted.map File.data)
  let converting := cfg.encrypt || cfg.decrypt
  let ring ← (do
    match sample with
    | none =>
      if cfg.decrypt then throw "Log repository is not encrypted"
      if cfg.encrypt then
        if cfg.password.isEmpty then throw "--encrypt requires a password"
        let salt ← entropy 16
        return some ⟨c.deriveKey cfg.password salt, salt⟩
      if !cfg.password.isEmpty then throw "Password provided for an unencrypted log repository"
      return none
    | some blob =>
      let some salt := c.saltOf? blob | throw "Unrecognized or damaged encryption header"
      let pass ← if cfg.password.isEmpty then ask else pure cfg.password
      if pass.isEmpty then throw "Password required for encrypted logs"
      let key := c.deriveKey pass salt
      if let some m := marker then
        if c.openLog key m != some keyText then throw "Incorrect password or damaged repository marker"
      return some ⟨key,salt⟩ : Job (Option (Keyring K)))
  let decoded ← checkE (decodeFiles c ring converting files)
  if cfg.encrypt && marker.isNone then
    unchanged (keyPath cfg.dir) none
    saveFile (keyPath cfg.dir) (← transform c ring keyText)
  let mut finalPages := []
  for p in decoded do
    let was := c.isEncrypted p.data
    if (cfg.encrypt && !was) || (cfg.decrypt && was) then
      let path := filePath cfg.dir p.kind p.name
      unchanged path (some p.data)
      let dest := if cfg.encrypt then ring else none
      let stored ← transform c dest p.clear
      saveFile path stored
      finalPages := {p with data := stored} :: finalPages
    else
      finalPages := p :: finalPages
  if cfg.decrypt && marker.isSome then remove (keyPath cfg.dir)
  return ⟨(if cfg.decrypt then none else ring), finalPages.reverse⟩

def logEntries (pages : List Page) : List Entry := pages.filterMap fun p =>
  match p.kind with
  | .day d => some ⟨d,p.name,stringOf p.clear⟩
  | .note => none

def noteEntries (pages : List Page) : List Scratch := pages.filterMap fun p =>
  match p.kind with
  | .note => some ⟨p.name,stringOf p.clear⟩
  | .day _ => none

def nextNoteName (pages : List Page) : String :=
  let n := pages.foldl (fun acc p =>
    if p.kind == .note then max acc ((noteNumber p.name).getD 0) else acc) 0
  "note-" ++ padNum 4 (n+1) ++ ".md"

def selectedPage (pages : List Page) (s : Types.Screen) : Option Page :=
  if s.scratch then (pages.filter fun (p : Page) => p.kind == .note)[s.scratchIdx]?
  else pages.find? (fun p => p.kind == .day s.cursor)

def header (d : Date) : Bytes := bytes ("# " ++ padNum 2 d.day ++ ". " ++ padNum 2 d.month ++
  ". " ++ padNum 2 (d.year%100) ++ ".\n\n")

end CapsLog.Storage
