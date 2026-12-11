import FdFind.Types
import FdFind.IgnoreRules
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace FdFind.Ignore
open LojitaCtx.Posix LojitaCtx.Io FdFind.Types
open FdFind.IgnoreRules (Context Level Doc parseFile cleanAbs absolute ancestors)

abbrev Ctx := Context

-- A failed validation is a complete stderr diagnostic, including its final LF.
def validate (cfg : Config) : Option String := IgnoreRules.validate cfg

def skipped (globTest : String → String → Bool → Bool) (cfg : Config)
    (ctx : Ctx) (absPath name : String) (isDir : Bool) : Bool :=
  IgnoreRules.skipped globTest cfg ctx absPath name isDir

private def rooted (dir p : String) : String :=
  if p.startsWith "/" || p.isEmpty then p else joinPath dir p

private def envPath (rt : RunEnv) (key : String) : Option String :=
  (rt.var key).filter (!·.isEmpty)

private def xdgHome (rt : RunEnv) : Option String :=
  ((envPath rt "XDG_CONFIG_HOME").filter (·.startsWith "/")).orElse fun _ =>
    (envPath rt "HOME").map (joinPath · ".config")

private def reason (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .EIO => "Input/output error"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | .EMFILE => "Too many open files"
    | .EBADF => "Bad file descriptor"
    | .EINTR => "Interrupted system call"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EINVAL => "Invalid argument"
    | .ENXIO => "No such device or address"
    | _ => "Unknown error " ++ toString e.code
  msg ++ " (os error " ++ toString e.code ++ ")"

private def customWarning (s : String) : String :=
  "[fd error]: Malformed pattern in custom ignore file. " ++ s ++ ".\n"

-- Nonblocking open avoids hanging the walker on a fifo named .ignore.
-- Check the *opened descriptor* and close it here on every rejected acquisition.
private def acquire (path : String) : FreeSys CoreCaps (Ret Fd) := do
  match ← FreeSys.call
      (PolyOp.acquire (.openFile none (bytes path) {cloexec := true, nonblock := true} 0)).toSys hFs with
  | .ok fd =>
    let st ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
    let r : Ret Fd := match st with
      | .ok s => if s.kind == .regular then .ok fd else
                 .err (if s.kind == .directory then .EISDIR else .EINVAL)
      | .err e => .err e
      | .wouldBlock w => .wouldBlock w
    match r with
    | .ok _ => return r
    | _ =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return r
  | r => return r

private def readRegular (path : String) :=
  FsLib.withFd hIo (acquire path) fun fd =>
    (readAll hIo {fd}).map Prod.fst

-- The explicit work list avoids a growing tower of nested bind-state types.
-- Resolution of a gitfile/commondir can add new jobs but never re-adds itself.
inductive ReadAs where
  | rules (level : Level) (base : String) (reportAs : Option String)
  | gitfile (dir : String)
  | commondir (dir gitDir : String)
  | gitConfig
  deriving Inhabited, Repr

inductive Job where
  | visit (dir : String) (loadLocals : Bool)
  | read (path : String) (how : ReadAs)
  | globalGit
  deriving Inhabited, Repr

structure LoadState where
  ctx : Ctx
  jobs : List Job
  reader : Option (Fd × ReadProgress) := none
  warnings : String := ""
  globalPath : Option String := none
  home : Option String := none
  deriving Inhabited

private def ruleJob (level : Level) (dir filename : String) : Job :=
  .read (joinPath dir filename) (.rules level (cleanAbs dir) none)

private def useVcs (cfg : Config) := !cfg.noIgnore && !cfg.noIgnoreVcs

private def marker (cfg : Config) (dir : String) : FreeSys CoreCaps (Option FileKind) := do
  if !useVcs cfg then return none
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes (joinPath dir ".git")) true))).toSys hFs with
  | .ok st => return some st.kind
  | _ => return none

private def afterVisit (cfg : Config) (dir : String) (locals : Bool)
    (kind : Option FileKind) (s : LoadState) : LoadState := Id.run do
  let repoDir := kind == some .directory
  let repoFile := kind == some .regular
  let here := cleanAbs dir
  let ctx := if repoDir || repoFile then
      {s.ctx with repo := some here, vcs := [], info := []}
    else s.ctx
  if cfg.noIgnore || !locals then return {s with ctx}
  let vcs := if useVcs cfg && (cfg.noRequireGit || ctx.repo.isSome)
             then [ruleJob .vcs dir ".gitignore"] else []
  let info := if repoDir then [ruleJob .info dir ".git/info/exclude"]
              else if repoFile then [.read (joinPath dir ".git") (.gitfile dir)]
              else []
  let jobs := [ruleJob .fd dir ".fdignore", ruleJob .dot dir ".ignore"] ++
              vcs ++ info ++ s.jobs
  return {s with ctx, jobs}

private def contents? : Ret Bytes → Option String
  | .ok bs => String.fromUTF8? bs.toByteArray
  | _ => none

private def firstLine (txt : String) : String :=
  ((txt.splitOn "\n").head?.getD "").trimAscii.toString

private def configValue : List Char → Bool → List Char → String
  | [], _, rev => (String.ofList rev.reverse).trimAscii.toString
  | '"' :: rest, quoted, rev => configValue rest (!quoted) rev
  | '\\' :: c :: rest, q, rev =>
    let c := if c == 't' then '\t' else if c == 'n' then '\n' else c
    configValue rest q (c :: rev)
  | c :: rest, q, rev =>
    if !q && (c == ';' || c == '#') then (String.ofList rev.reverse).trimAscii.toString
    else configValue rest q (c :: rev)

-- Only the global Git setting which selects an ignore file is of interest.
private def configuredFile (txt : String) : Option String :=
  let (_, path) := (txt.splitOn "\n").foldl (fun (acc : Bool × Option String) raw =>
    let line := raw.trimAscii.toString
    if line.startsWith "[" then
      let hdr := (((line.drop 1).toString.splitOn "]").head?.getD "").trimAscii.toString
      (hdr.toLower == "core", acc.2)
    else if !acc.1 then acc else
      match line.splitOn "=" with
      | k :: v :: vs =>
        if k.trimAscii.toString.toLower == "excludesfile" then
          (true, some (configValue (String.intercalate "=" (v::vs)).toList false []))
        else acc
      | _ => acc) (false, none)
  path

private def expandHome (cwd : String) (home : Option String) (p : String) : String :=
  if p.startsWith "~/" then
    match home with
    | some h => rooted h (p.drop 2).toString
    | none => rooted cwd p
  else rooted cwd p

private def useDoc (s : LoadState) (level : Level) (base : String)
    (reportAs : Option String) (d : Doc) : LoadState :=
  let warnings := match reportAs with
    | none => s.warnings
    | some label =>
      if d.errors.length != 1 then s.warnings else
      let errs := d.errors.map fun (n, msg) => label ++ ": line " ++ toString n ++ ": " ++ msg
      s.warnings ++ customWarning (String.intercalate "\n" errs)
  {s with warnings, ctx := s.ctx.add level base d.rules}

private def loadRules (r : Ret Bytes) (s : LoadState) (level : Level) (base : String)
    (reportAs : Option String) : LoadState :=
  let failed := fun (msg : String) =>
    match reportAs with
    | some label => {s with warnings := s.warnings ++ customWarning (label ++ ": " ++ msg)}
    | none => s
  match r with
  | .ok raw =>
    match String.fromUTF8? raw.toByteArray with
    | some txt => useDoc s level base reportAs (parseFile txt)
    | none =>
      -- Preserve valid rules preceding a decoding error.
      let lines := (raw.splitOn (10 : UInt8)).map (fun l => String.fromUTF8? l.toByteArray)
      let good := (lines.takeWhile Option.isSome).filterMap id
      let doc := parseFile (String.intercalate "\n" good)
      useDoc s level base reportAs
        {doc with errors := doc.errors ++ [(good.length+1, "stream did not contain valid UTF-8")]}
  | .err .EISDIR => failed ("line 1: " ++ reason .EISDIR)
  | .err e => failed (reason e)
  | .wouldBlock _ => failed (reason .EAGAIN)

private def afterRead (how : ReadAs) (r : Ret Bytes) (s : LoadState) : LoadState :=
  match how with
  | .rules level base label => loadRules r s level base label
  | .gitConfig =>
    match (contents? r).bind configuredFile with
    | some p => {s with globalPath := if p.isEmpty then none else some (expandHome s.ctx.cwd s.home p)}
    | none => s
  | .gitfile dir =>
    let line := firstLine ((contents? r).getD "")
    if line.startsWith "gitdir:" then
      let p := (line.drop 7).trimAscii.toString
      if p.isEmpty then s else
      let gitDir := rooted dir p
      {s with jobs := .read (joinPath gitDir "commondir") (.commondir dir gitDir) :: s.jobs}
    else s
  | .commondir dir gitDir =>
    let p := firstLine ((contents? r).getD "")
    let common := if p.isEmpty then gitDir else rooted gitDir p
    {s with jobs := .read (joinPath common "info/exclude") (.rules .info (cleanAbs dir) none) :: s.jobs}

private def runJobs (cfg : Config) (init : LoadState) :
    PosixMachine CoreCaps LoadState (Ctx × String) :=
  ⟨init, fun s =>
    match s.jobs with
    | [] => pure (.inr (s.ctx, s.warnings))
    | job :: rest =>
      let next := {s with jobs := rest, reader := none}
      match job with
      | .visit dir locals => do
        let kind ← marker cfg dir
        return .inl (afterVisit cfg dir locals kind next)
      | .read path how =>
        ((readRegular path).step s.reader).bind fun
          | .inl rdr => pure (.inl {s with reader := rdr})
          | .inr r => pure (.inl (afterRead how r next))
      | .globalGit =>
        let extra := s.globalPath.toList.map (fun f => Job.read f (.rules .globalGit "" none))
        pure (.inl {next with jobs := extra ++ rest})⟩

private def globalJobs (cfg : Config) (rt : RunEnv) : List Job :=
  let fd := if cfg.noIgnore || cfg.noGlobalIgnoreFile then [] else
    (xdgHome rt).toList.map fun x => Job.read (joinPath x "fd/ignore") (.rules .globalFd "" none)
  let git := if !useVcs cfg then [] else
    let configs := match envPath rt "GIT_CONFIG_GLOBAL" with
      | some p => [rooted rt.cwd p]
      | none =>
        ((xdgHome rt).map (joinPath · "git/config")).toList ++
        ((envPath rt "HOME").map (joinPath · ".gitconfig")).toList
    (configs.map (Job.read · .gitConfig)) ++ [.globalGit]
  fd ++ git

-- Parent files only here. enterDir adds the root's own files once. Explicitly
-- supplied ignore files are read even in -I mode, relative to the effective cwd.
def prepare (cfg : Config) (rt : RunEnv) (absRoot : String) :
    PosixMachine CoreCaps LoadState (Ctx × String) :=
  let root := absolute rt.cwd absRoot
  let ctx : Ctx := {
    cwd := cleanAbs rt.cwd, root, overrideRoot := absolute rt.cwd (cfg.roots.head?.getD ".")
    excludes := (IgnoreRules.excludes cfg.excludes).toOption.getD []
  }
  let extra := cfg.ignoreFiles.map fun f => Job.read (rooted rt.cwd f) (.rules .custom "" (some f))
  let parents := if cfg.noIgnore || (cfg.noIgnoreParent && !useVcs cfg) then [] else
    (ancestors root).map (Job.visit · (!cfg.noIgnoreParent))
  runJobs cfg {
    ctx, jobs := globalJobs cfg rt ++ extra ++ parents
    home := envPath rt "HOME"
    globalPath := (xdgHome rt).map (joinPath · "git/ignore")
  }

-- The parent context is immutable. Sibling directories each start from the
-- same parent; rules found in one can never leak into the other.
def enterDir (cfg : Config) (ctx : Ctx) (absDir : String) :
    PosixMachine CoreCaps LoadState Ctx :=
  let jobs := if cfg.noIgnore then [] else [Job.visit absDir true]
  (runJobs cfg {ctx, jobs}).map Prod.fst

end FdFind.Ignore
