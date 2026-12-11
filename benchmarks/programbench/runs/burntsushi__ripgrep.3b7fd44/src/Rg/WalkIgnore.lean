import Rg.Types
import Rg.Log
import Rg.WalkFilters
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
namespace Rg.WalkIgnore
open Rg.Types Rg.WalkFilters LojitaCtx.Posix LojitaCtx.Io

def joinPath (a b : String) : String :=
  if a.isEmpty || a.endsWith "/" then a ++ b else a ++ "/" ++ b

-- Lexical coordinates for matching. Actual stat/open calls on the search
-- tree keep the spelling the user supplied, including symlink components.
def absolute (cwd path : String) : String :=
  let full := if path.startsWith "/" then path else joinPath cwd path
  let rev := (full.splitOn "/").foldl (init := []) fun acc k =>
    if k == "" || k == "." then acc else if k == ".." then acc.drop 1 else k :: acc
  "/" ++ String.intercalate "/" rev.reverse

def parents (abs : String) : List String :=
  if abs == "/" then [] else
  let names := ((abs.splitOn "/").filter (!·.isEmpty)).dropLast
  (names.foldl (init := ["/"]) fun acc k => joinPath (acc.headD "/") k :: acc).reverse

def statPath (path : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs

structure Settings where
  opts : Opts
  dot : Bool
  vcs : Bool
  exclude : Bool
  globalGit : Bool
  requireGit : Bool
  parentFiles : Bool
  foldCase : Bool
  messages : Bool
  extras : List String

private def vcsFlag (o : Opts) (flag : String) : Bool :=
  match o.pick [flag, "no-" ++ flag, "ignore-vcs", "no-ignore-vcs", "ignore", "no-ignore"] with
  | none => true
  | some (k,_) => k == flag || k == "ignore-vcs" || k == "ignore"

def settings (o : Opts) : Settings where
  opts := o
  dot := ignoreOn o "ignore-dot"
  vcs := ignoreOn o "ignore-vcs"
  exclude := vcsFlag o "ignore-exclude"
  globalGit := vcsFlag o "ignore-global"
  requireGit := o.on "require-git" true
  parentFiles := ignoreOn o "ignore-parent"
  foldCase := o.on "ignore-file-case-insensitive"
  messages := o.on "ignore-messages" true
  extras := if o.on "ignore-files" true then o.all "ignore-file" else []

inductive Content where
  | sheet (source : Source)
  | userConfig (home : String)
  | gitLink (directory : String)
  | commonDir (directory : String)

structure RequestFile where
  path : String
  base : String
  what : Content
  required : Bool := false

inductive Job where
  | visit (path abs : String) (readRules : Bool)
  | fetch (spec : RequestFile)

private def sheet (src : Source) (path base : String) (required : Bool := false) : Job :=
  .fetch ⟨path,base,.sheet src,required⟩

private def envString (key : String) : FreeSys CoreCaps String := do
  match ← FreeSys.call (.lookupEnv (b key)) hEnv with
  | .ok (some bs) => return str bs
  | _ => return ""

def initialJobs (cfg : Settings) (cwd : String) : FreeSys CoreCaps (List Job) := do
  let extra := cfg.extras.map (fun path => sheet .explicitFile path cwd true)
  if !cfg.globalGit then return extra
  let home ← envString "HOME"
  let xdg ← envString "XDG_CONFIG_HOME"
  let gcfg ← envString "GIT_CONFIG_GLOBAL"
  let cfgroot := if xdg.isEmpty && !home.isEmpty then joinPath home ".config" else xdg
  let base := if cfgroot.isEmpty then [] else [sheet .globalGit (joinPath cfgroot "git/ignore") cwd]
  let configs := if !gcfg.isEmpty then [gcfg] else
    (if cfgroot.isEmpty then [] else [joinPath cfgroot "git/config"]) ++
    (if home.isEmpty then [] else [joinPath home ".gitconfig"])
  return base ++ configs.map (fun p => .fetch ⟨p,cwd,.userConfig home,false⟩) ++ extra

structure Load where
  book : Book
  jobs : List Job
  errorsRev : List String := []

inductive State where
  | next (l : Load)
  | reading (l : Load) (f : RequestFile) (s : Option (Fd × ReadProgress))

private def inDirectory (cfg : Settings) (l : Load) (path abs : String) (readRules : Bool)
    (kind : Option FileKind) : Load := Id.run do
  let repo := kind == some .directory || kind == some .regular
  let bk := if repo then { l.book.enterRepo with
    globalGit := l.book.globalGit.map (fun s => {s with base := abs}) } else l.book
  let mut jobs := []
  if readRules then
    if cfg.dot then
      jobs := [sheet .plainDot (joinPath path ".ignore") abs, sheet .rgDot (joinPath path ".rgignore") abs]
    if cfg.vcs && (bk.inRepo || !cfg.requireGit) then
      jobs := sheet .git (joinPath path ".gitignore") abs :: jobs
    if cfg.exclude && repo then
      let dotgit := joinPath path ".git"
      let j := if kind == some .directory then sheet .exclude (joinPath dotgit "info/exclude") abs
               else Job.fetch ⟨dotgit,abs,.gitLink path,false⟩
      jobs := j :: jobs
  return { l with book := bk, jobs := jobs ++ l.jobs }

private def fileError (cfg : Settings) (l : Load) (f : RequestFile) (e : Errno) : Load :=
  if !cfg.messages || (!f.required && (e == .ENOENT || e == .ENOTDIR)) then l
  else { l with errorsRev := ("rg: " ++ f.path ++ ": " ++ errText e ++ "\n") :: l.errorsRev }

private def unquote (s : String) : String :=
  if s.length ≥ 2 && s.startsWith "\"" && s.endsWith "\"" then ((s.drop 1).dropEnd 1).toString else s

private def excludesFile? (data : String) : Option String := Id.run do
  let mut core := false
  let mut file := none
  for raw in data.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "[" then core := line.toLower == "[core]"
    else if core then
      match line.splitOn "=" with
      | k :: rest =>
        if k.trimAscii.toString.toLower == "excludesfile" && !rest.isEmpty then
          file := some (unquote (String.intercalate "=" rest).trimAscii.toString)
      | [] => pure ()
  return file

private def addData (cfg : Settings) (l : Load) (f : RequestFile) (bs : Bytes) : Load := Id.run do
  let data := str bs
  match f.what with
  | .sheet src =>
    let (s,es) := parseSheet f.base f.path data cfg.foldCase
    let log := if Rg.Log.enabled cfg.opts then Rg.Log.event cfg.opts (.openedIgnore f.path) ++
      Rg.Log.globInfo cfg.opts (s.patterns.map Pattern.original) else ""
    let history := if log.isEmpty then l.errorsRev else log :: l.errorsRev
    let report := match es with
      | [] => []
      | m :: ms => [m ++ String.join (ms.map (fun e => (e.dropPrefix "rg: ").toString))]
    return { l with book := l.book.put src s, errorsRev := (if cfg.messages then report else []) ++ history }
  | .userConfig home =>
    let some raw := excludesFile? data | return l
    let path := if raw.startsWith "~/" then joinPath home (raw.drop 2).toString else raw
    return {l with book := {l.book with globalGit := []}, jobs := sheet .globalGit path f.base :: l.jobs}
  | .gitLink parent =>
    let line := data.trimAscii.toString
    if !line.startsWith "gitdir:" then return l
    let target := (line.drop 7).trimAscii.toString
    if target.isEmpty then return l
    let dir := if target.startsWith "/" then target else joinPath parent target
    let common : Job := .fetch ⟨joinPath dir "commondir",f.base,.commonDir dir,false⟩
    return {l with jobs := sheet .exclude (joinPath dir "info/exclude") f.base :: common :: l.jobs}
  | .commonDir parent =>
    let target := data.trimAscii.toString
    if target.isEmpty then return l
    let dir := if target.startsWith "/" then target else joinPath parent target
    return {l with jobs := sheet .exclude (joinPath dir "info/exclude") f.base :: l.jobs}

private def startRead (cfg : Settings) (l : Load) (f : RequestFile) : FreeSys CoreCaps State := do
  match ← statPath f.path true with
  | .ok st =>
    if st.kind == .regular then return .reading l f none
    if f.required then return .next (fileError cfg l f (if st.kind == .directory then .EISDIR else .EIO))
    return .next l
  | .err .EINTR => return .next { l with jobs := .fetch f :: l.jobs }
  | .err e => return .next (fileError cfg l f e)
  | .wouldBlock _ => return .next (fileError cfg l f .EAGAIN)

def step (cfg : Settings) : State → FreeSys CoreCaps (State ⊕ (Book × List String))
  | .next l => do
    match l.jobs with
    | [] => return .inr (l.book,l.errorsRev)
    | j :: js =>
      let rest := {l with jobs := js}
      match j with
      | .fetch f => return .inl (← startRead cfg rest f)
      | .visit path abs readRules =>
        let marker ← if cfg.vcs || cfg.exclude || cfg.globalGit then statPath (joinPath path ".git") true
                     else pure (.err .ENOENT)
        if let .err .EINTR := marker then return .inl (.next l)
        let kind := match marker with | .ok st => some st.kind | _ => none
        return .inl (.next (inDirectory cfg rest path abs readRules kind))
  | .reading l f s => do
    match ← (FsLib.readFileAll hIo hFs (b f.path)).step s with
    | .inl t => return .inl (.reading l f t)
    | .inr (.ok bs) => return .inl (.next (addData cfg l f bs))
    | .inr (.err .EINTR) => return .inl (.next {l with jobs := .fetch f :: l.jobs})
    | .inr (.err e) => return .inl (.next (fileError cfg l f e))
    | .inr (.wouldBlock _) => return .inl (.next (fileError cfg l f .EAGAIN))

end Rg.WalkIgnore
