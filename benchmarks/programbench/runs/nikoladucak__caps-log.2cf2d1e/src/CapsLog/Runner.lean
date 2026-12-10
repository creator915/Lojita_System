import CapsLog.Types
import CapsLog.Calendar
import CapsLog.Effects
import CapsLog.Files
import CapsLog.Vault
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Runner
open LojitaCtx.Posix CapsLog.Types CapsLog.Effects CapsLog.Files

abbrev Env := List (Bytes × Bytes)

structure Services where
  codec : Vault.Codec
  help : String
  parseArgs : List String → Config → Except String Config
  parseIni : String → Config → Except String Config
  zoneFile : Option String → Option String
  localDay : Nat → Option String → Bytes → Nat
  render : Config → List Entry → List Note → View → Nat → Nat → String
  handle : Config → List Entry → List Note → View → String → View × Action
  key : FreeSys CoreCaps (Except String String)
  secret : FreeSys CoreCaps (Except String String)
  editor : Env → String → FreeSys CoreCaps (Except String Unit)
  syncOpen : Config → Env → FreeSys CoreCaps (Except String Unit)
  syncClose : Config → Env → FreeSys CoreCaps (Except String Unit)

structure Console where
  input : Option Termios
  display : Bool
  color : Bool
  cols : Nat
  rows : Nat

structure Session where
  config : Config
  env : Env
  console : Console
  files : List RawFile
  logs : List Entry
  notes : List Note
  view : View

def escape := String.singleton (Char.ofNat 27)

def consoleInfo (env : Env) : Journal Console := letI := scriptMonad; do
  let attrs ← liftS (call (.getAttr (.ttyAttr 0)) hTty)
  let input := match attrs with | .ok x => some x | _ => none
  let display ← liftS (call (.getAttr (.isatty 1)) hTty)
  let interactive := match display with | .ok true => true | _ => false
  let color := interactive && (envVar env "NO_COLOR").isNone && envVar env "TERM" != some "dumb"
  let number := fun s default => ((envVar env s).bind (·.toNat?)).getD default
  return {input, display := interactive, color, cols := number "COLUMNS" 100, rows := number "LINES" 42}

def setActive (t : Console) : Journal Unit := letI := scriptMonad; do
  if let some attr := t.input then
    let _ ← need "setting terminal input" (call (.setAttr (.ttyAttr 0 .now (cfmakeraw attr))) hTty)
  if t.display then emit 1 (escape ++ "[?1049h" ++ escape ++ "[?25l")

def restore (t : Console) : Script Unit := letI := scriptMonad; do
  if let some attr := t.input then
    let _ ← call (.setAttr (.ttyAttr 0 .now attr)) hTty
  if t.display then
    let _ ← issue (.output 1 (bytes (escape ++ "[0m" ++ escape ++ "[?25h" ++ escape ++ "[?1049l")))
  return ()

def activate (t : Console) : Journal Unit := letI := scriptMonad; do
  let r ← liftS (setActive t).run
  if let .error _ := r then let _ ← liftS (restore t)
  check r

def fetchToday (a : Services) (env : Env) : Journal Date := letI := scriptMonad; do
  let ns : Nat ← need "reading clock" (call (.getAttr (.clock true)) hClock)
  let tz := envVar env "TZ"
  let mut data : Bytes := []
  if let some path := a.zoneFile tz then
    if let .ok b ← liftS (issue (.read path false)) then data := b
  return Calendar.dateFromDays (a.localDay (ns / 1000000000) tz data)

def configText (path : String) (explicit : Bool) : Journal String := letI := scriptMonad; do
  let data ← optionalRead path false
  match data with
  | none => if explicit then throw ("could not open config file: " ++ path) else return ""
  | some b => check ((String.fromUTF8? b.toByteArray).elim (.error (path ++ ": invalid UTF-8")) Except.ok)

def parsed (a : Services) (args : List String) (initial : Config) (env : Env) : Journal Config := letI := scriptMonad; do
  let home := (envVar env "HOME").getD "."
  let explicit := args.any (fun s => s == "--config" || s.startsWith "--config=" || s.startsWith "-c")
  let ini ← configText (expand home initial.configPath) explicit
  let fromIni ← check (a.parseIni ini {})
  let c := paths home (← check (a.parseArgs args fromIni))
  if c.encrypt && c.decrypt then throw "--encrypt and --decrypt cannot be used together"
  if c.logDir.isEmpty then throw "log directory path may not be empty"
  let _ ← check (checkedName (Calendar.formatDate c.nameFormat ⟨2024, 2, 29⟩))
  return c

def filesFor (c : Config) := loadRaw c.logDir (Calendar.parseDate c.nameFormat)

def initialPassword (a : Services) (c : Config) (fs : List RawFile) : Journal Config := letI := scriptMonad; do
  if fs.any (fun f => a.codec.locked f.data) then
    if c.password.isNone then
      emit 2 "Password: "
      let r ← liftS (free a.secret)
      emit 2 "\n"
      let pw ← check r
      return {c with password := some pw}
  else if c.password.isSome then throw "password supplied for an unencrypted log directory"
  return c

def init (a : Services) : Journal (Session ⊕ UInt32) := letI := scriptMonad; do
  let av ← need "reading arguments" (call (.getAttr .args) hEnv)
  let args := av.map asText
  let initial ← check (a.parseArgs args {})
  if initial.help then
    emit 1 a.help
    return .inr 0
  let env ← need "reading environment" (call (.getAttr .environ) hEnv)
  let c ← parsed a args initial env
  if c.encrypt || c.decrypt then
    let _ ← check (Vault.password c)
  if c.gitEnabled then execFree (a.syncOpen c env)
  let fs ← filesFor c
  if c.encrypt || c.decrypt then
    Vault.convert a.codec c fs
    if c.gitEnabled then execFree (a.syncClose c env)
    return .inr 0
  let c ← initialPassword a c fs
  let logs ← check (Vault.entries a.codec c fs)
  let notes ← loadNotes c
  let today ← fetchToday a env
  let console ← consoleInfo env
  activate console
  return .inl {config := c, env, console, files := fs, logs, notes, view := {today, cursor := today}}

def stripCSI (s : String) : String := Id.run do
  let mut out := ""
  let mut state : Nat := 0
  for ch in s.toList do
    if state == 0 then
      if ch.toNat == 27 then state := 1 else out := out.push ch
    else if state == 1 then
      state := if ch == '[' then 2 else 0
    else if ch.toNat >= 64 && ch.toNat <= 126 then
      state := 0
  return out

def frame (a : Services) (s : Session) : Journal Unit := letI := scriptMonad; do
  let sz ← liftS (call (.getAttr (.ttyWinsize 1)) hTty)
  let size := match sz with | .ok v => v | _ => Winsize.mk s.console.rows s.console.cols
  let rows := max 1 (min 180 (if size.rows == 0 then s.console.rows else size.rows))
  let cols := max 1 (min 400 (if size.cols == 0 then s.console.cols else size.cols))
  let scratchWarning := s.view.scratch && s.config.password.isSome
  let pic := a.render s.config s.logs s.notes s.view cols (if scratchWarning then rows - 1 else rows)
  let pic := if scratchWarning then "Scratchpad: plain Markdown (not covered by journal encryption)\n" ++ pic else pic
  let pic := if s.console.color then pic else stripCSI pic
  if s.console.display then
    emit 1 (escape ++ "[H" ++ escape ++ "[2J" ++ pic.replace "\n" "\r\n")
  else emit 1 (pic ++ (if pic.endsWith "\n" then "" else "\n"))

def editWith (a : Services) (s : Session) (path : String) : Journal Unit := letI := scriptMonad; do
  if s.console.input.isNone && ((envVar s.env "EDITOR").getD "").trimAscii.isEmpty then
    throw "opening an editor without a terminal requires an explicit EDITOR"
  let _ ← liftS (restore s.console)
  let r ← liftS (free (a.editor s.env path))
  activate s.console
  check r

def confirmed (a : Services) (what : String) : Journal Bool := letI := scriptMonad; do
  emit 2 ("Delete " ++ what ++ "? [y/N] ")
  let k ← execFree a.key
  emit 2 "\r\n"
  return k == "y" || k == "Y"

def reload (a : Services) (s : Session) : Journal Session := letI := scriptMonad; do
  let files ← filesFor s.config
  let logs ← check (Vault.entries a.codec s.config files)
  let notes ← loadNotes s.config
  let view := {s.view with noteIndex := min s.view.noteIndex (notes.length - 1)}
  return {s with files, logs, notes, view}

def newNote (a : Services) (s : Session) : Journal Session := letI := scriptMonad; do
  let dir := scratchDir s.config
  mkdirs dir
  let ns := s.notes.map Note.name
  let next := ((List.range (ns.length + 1)).find? fun i =>
    !ns.contains ("note-" ++ toString (i+1) ++ ".md")).getD ns.length + 1
  let name := "note-" ++ toString next ++ ".md"
  let path := joinPath dir name
  create path []
  let r ← liftS (editWith a s path).run
  if let .error msg := r then
    if (← optionalRead path) == some [] then unlink path
    throw msg
  let notes ← loadNotes s.config
  let idx := notes.findIdx fun n => n.name == name
  return {s with notes, view := {s.view with noteIndex := idx}}

def update (a : Services) (s : Session) : Journal (Session ⊕ UInt32) := letI := scriptMonad; do
  frame a s
  let k ← execFree a.key
  if k == "quit" then return .inr 0
  let (view, act) := a.handle s.config s.logs s.notes s.view k
  let s := {s with view}
  let fmt := s.config.nameFormat
  match act with
  | .quit => return .inr 0
  | .stay => return .inl s
  | .editDay =>
    let name := Calendar.formatDate fmt view.cursor
    if Calendar.parseDate fmt name != some view.cursor then
      throw ("cannot represent the selected day using filename format " ++ fmt)
    let template := bytes ("# " ++ Calendar.formatDate "%d. %m. %y." view.cursor ++ "\n\n")
    Vault.editDay a.codec s.config s.env view.cursor name template s.files (editWith a s)
    return .inl (← reload a s)
  | .deleteDay =>
    if let some f := s.files.find? (fun f => f.date == view.cursor) then
      if ← confirmed a f.name then
        let path := joinPath s.config.logDir f.name
        if (← read path) != f.data then throw (path ++ " changed; not deleting")
        unlink path
        return .inl (← reload a s)
    return .inl s
  | .newNote => return .inl (← newNote a s)
  | .editNote =>
    if let some note := s.notes[s.view.noteIndex]? then
      editWith a s (joinPath (scratchDir s.config) note.name)
      return .inl (← reload a s)
    return .inl (← newNote a s)
  | .deleteNote =>
    if let some note := s.notes[s.view.noteIndex]? then
      if ← confirmed a note.name then
        unlink (joinPath (scratchDir s.config) note.name)
        return .inl (← reload a s)
    return .inl s

def diagnostic (message : String) : Script (Session ⊕ UInt32) := letI := scriptMonad; do
  let safe := String.ofList (message.toList.map fun c => if c.toNat < 32 || c.toNat == 127 then ' ' else c)
  let _ ← issue (.output 2 (bytes ("caps-log: " ++ safe ++ "\n")))
  return .inr 1

def start (a : Services) : Script (Session ⊕ UInt32) := letI := scriptMonad; do
  match ← (init a).run with
  | .ok r => return r
  | .error m => diagnostic m

def next (a : Services) (s : Session) : Script (Session ⊕ UInt32) := letI := scriptMonad; do
  match ← (update a s).run with
  | .ok (.inl nextSession) => return .inl nextSession
  | .error msg =>
    restore s.console
    diagnostic msg
  | .ok (.inr code) =>
    restore s.console
    if s.config.gitEnabled then
      if let .error msg ← free (a.syncClose s.config s.env) then return ← diagnostic msg
    return .inr code

def app (a : Services) := drive (start a) (next a)

end CapsLog.Runner
