import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ag.Types
import Ag.Ignore
namespace Ag.Walk

open Ag.Types Ag.Ignore LojitaCtx.Posix LojitaCtx.Io

private def rootSpelling (s : String) : String :=
  if !s.endsWith "/" then s else
    let tail := s.toList.reverse.dropWhile (· == '/')
    if tail.isEmpty then "/" else String.ofList tail.reverse

private def under (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

-- Never resolve symlinks or ".." to obtain the printable path. Drop precisely
-- the first "./", without turning a relative ".//x" into an absolute "/x".
private def forDisplay (path : String) : String :=
  if path.startsWith "./" then String.ofList ((path.toList.drop 2).dropWhile (· == '/'))
  else path

private def reason : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | .EBADF => "Bad file descriptor"
  | .EMFILE => "Too many open files"
  | .EAGAIN => "Resource temporarily unavailable"
  | .ENXIO => "No such device or address"
  | .EINVAL => "Invalid argument"
  | .EIO => "Input/output error"
  | e => "Error " ++ toString e.code

-- Own every acquired descriptor until its first close. Check the opened
-- object, not just a previous lookup of its name.
private def checkedOpen (path : String) (flags : OpenFlags) (check : StatObs → Option Errno) :
    FreeSys CoreCaps (Ret Fd) := do
  match ← FreeSys.call (.openat none (bs path) flags 0) hFs with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok fd =>
    let r ← FreeSys.call (.fstat fd) hIo
    let result : Ret Fd := match r with
      | .err e => .err e
      | .wouldBlock w => .wouldBlock w
      | .ok st => match check st with | none => .ok fd | some e => .err e
    match result with
    | .ok _ => return result
    | _ =>
      let _ ← FreeSys.call (.close fd) hIo
      return result

private abbrev DirKey := Nat × Nat

private def key (st : StatObs) : DirKey := (st.dev, st.ino)

private def readDirectory (path : String) (follow : Bool) (expected : DirKey) :=
  FsLib.withFd hIo
    (checkedOpen path {directory := true, nofollow := !follow, cloexec := true} fun st =>
      if st.kind != .directory then some .ENOTDIR
      else if key st != expected then some .EIO else none)
    (fun fd => FsLib.readDirFd hFs fd)

private structure Source where
  path : String
  follow : Bool
  required : Bool := false

private def readSource (q : Source) :=
  FsLib.withFd hIo
    (checkedOpen q.path {nonblock := true, nofollow := !q.follow, cloexec := true} fun st =>
      if st.kind == .regular then none else some .EINVAL)
    (fun fd => (readAll hIo {fd}).map Prod.fst)

private structure Loaded where
  rules : List Rule := []
  errorsRev : List String := []

private structure LoadState where
  sources : List Source
  inner : Option (Fd × ReadProgress) := none
  loaded : Loaded := {}

private def loadStep (s : LoadState) : FreeSys CoreCaps (LoadState ⊕ Loaded) := do
  match s.sources with
  | [] => return .inr s.loaded
  | q :: rest =>
    match ← (readSource q).step s.inner with
    | .inl n => return .inl {s with inner := n}
    | .inr (.err .EINTR) => return .inl {s with inner := none}
    | .inr (.ok data) =>
      let rules := addLines s.loaded.rules ((str data).splitOn "\n")
      return .inl ⟨rest, none, {s.loaded with rules}⟩
    | .inr bad =>
      let why := match bad with | .err e => reason e | _ => reason .EAGAIN
      let es := if !q.required then s.loaded.errorsRev else
        ("ERR: Error opening ignore file " ++ q.path ++ ": " ++ why ++ "\n") :: s.loaded.errorsRev
      return .inl ⟨rest, none, {s.loaded with errorsRev := es}⟩

private def loadSources (sources : List Source) : PosixMachine CoreCaps LoadState Loaded :=
  ⟨{sources}, loadStep⟩

private def cfgExcludes (cfg : String) : Option String := Id.run do
  let mut core := false
  let mut found := none
  for raw in cfg.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.startsWith "[" then
      core := line.toLower == "[core]"
    else if core then
      match line.splitOn "=" with
      | k :: vs =>
        if k.trimAscii.toString.toLower == "excludesfile" then
          let val := (String.intercalate "=" vs).trimAscii.toString
          let val := if val.startsWith "\"" && val.endsWith "\"" then ((val.drop 1).dropEnd 1).toString else val
          if !val.isEmpty then found := some val
      | _ => pure ()
  return found

private def globalFiles (o : Options) (home : String) :=
  let setup : FreeSys CoreCaps String := do
    let .ok vars ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return under home ".config"
    let val := str (((vars.find? (fun kv => kv.1 == bs "XDG_CONFIG_HOME")).map Prod.snd).getD [])
    return if val.isEmpty then under home ".config" else val
  (PosixMachine.ofFree setup).bind fun xdg =>
    let readCfg := fun path => (readSource ⟨path,true,false⟩).map fun
      | .ok bytes => cfgExcludes (str bytes)
      | _ => none
    (readCfg (under xdg "git/config")).bind fun xc =>
    (readCfg (under home ".gitconfig")).bind fun hc =>
    (readCfg ".git/config").bind fun lc =>
      let choice := (lc.orElse (fun _ => hc)).orElse (fun _ => xc)
      let ignorePath := choice.getD (under xdg "git/ignore")
      let ignorePath := if ignorePath.startsWith "~/" then under home ((ignorePath.drop 2).toString) else ignorePath
      let ag : Source := ⟨under home ".agignore", true, false⟩
      loadSources (if !useAutomatic o then [] else if o.skipVcs then [ag] else [⟨ignorePath,true,false⟩,ag])

private def localSources (o : Options) (dir : String) (es : List DirEntry) : List Source :=
  if !useAutomatic o then [] else Id.run do
    let readable := fun (name : String) => es.any fun e => e.name == bs name &&
      (e.kind == .regular || (o.followLinks && e.kind == .symlink))
    let names := (if o.skipVcs then [] else [".hgignore", ".gitignore"]) ++ [".ignore"]
    let localFiles := names.filterMap fun name =>
      if readable name then some (Source.mk (under dir name) o.followLinks false) else none
    let gitDir := !o.skipVcs && es.any (fun e => e.name == bs ".git" && e.kind == .directory)
    if gitDir then return ⟨under dir ".git/info/exclude", o.followLinks, false⟩ :: localFiles
    return localFiles

private structure Scope where
  level : Nat
  rules : List Rule

private structure Node where
  path : String
  revParts : List String := []        -- relative to this argument, not cwd
  scopes : List Scope := []
  parents : List DirKey := []         -- only the branch leading to this name
  device : Option Nat := none

private def excluded (cli : List Rule) (n : Node) (dir : Bool) : Bool :=
  let rel := n.revParts.reverse
  let name := n.revParts.headD ""
  match decideRules cli rel name dir with
  | some skip => skip
  | none =>
    (n.scopes.findSome? fun sc => decideRules sc.rules (rel.drop sc.level) name dir).getD false

private def typeOK (extensions : List String) (name : String) : Bool :=
  extensions.isEmpty || extensions.any fun ext =>
    !ext.isEmpty && name.endsWith (if ext.startsWith "." then ext else "." ++ ext)

private inductive Job where
  | visit (n : Node)
  | scanDir (n : Node) (id : DirKey) (inner : Option (Fd × List DirEntry))
  | localRules (n : Node) (es : List DirEntry) (loader : LoadState)

private structure Cursor where
  todo : List Job
  filesRev : List Candidate := []
  errorsRev : List String := []

private def Cursor.addError (c : Cursor) (o : Options) (msg : String) : Cursor :=
  if o.silent then c else {c with errorsRev := msg :: c.errorsRev}

private def schedule (o : Options) (n : Node) (rules : List Rule) (es : List DirEntry)
    (tail : List Job) : List Job :=
  let scopes := if rules.isEmpty then n.scopes else ⟨n.revParts.length, rules⟩ :: n.scopes
  es.foldr (fun e jobs =>
    let name := str e.name
    if name.isEmpty || name == "." || name == ".." || name.toList.contains '/' ||
        (name.startsWith "." && !(o.unrestricted || o.hidden)) ||
        (e.kind == .symlink && !o.followLinks) then jobs
    else Job.visit {n with path := under n.path name, revParts := name :: n.revParts, scopes} :: jobs) tail

private def statError (o : Options) (c : Cursor) (n : Node) (e : Errno) : Cursor :=
  let msg := "ERR: Error stat()ing: " ++ n.path ++ "\n"
  let detail := if n.revParts.isEmpty then
    (if e == .ENOTDIR then "ERR: Skipping " ++ n.path ++ ": Error fstat()ing file.\n" else
       "ERR: Error opening directory " ++ n.path ++ ": " ++ reason e ++ "\n") else ""
  c.addError o (msg ++ detail)

private def classify (o : Options) (nameOK dirOK : String → Bool) (cli : List Rule)
    (c : Cursor) (n : Node) (st : StatObs) : Cursor := Id.run do
  let root := n.revParts.isEmpty
  if o.oneDevice && n.device.any (· != st.dev) then return c
  let isDir := st.kind == .directory
  if !root && useAutomatic o && !dirOK ("/" ++ String.intercalate "/" n.revParts.reverse) then return c
  if !root && excluded cli n isDir then return c
  if isDir then
    if !root && !o.recurse then return c
    if !root && n.revParts.length > o.depth then
      if o.depth == 25 then return c.addError o ("ERR: Skipping " ++ n.path ++ ". Use the --depth option to search deeper.\n")
      return c
    let id := key st
    if n.parents.contains id then
      return c.addError o ("ERR: Recursive directory loop: " ++ n.path ++ "\n")
    let d := {n with parents := id :: n.parents, device := some (n.device.getD st.dev)}
    return {c with todo := .scanDir d id none :: c.todo}
  if st.kind != .regular && !(root && st.kind == .fifo) then return c
  if root || (typeOK o.exts (n.revParts.headD "") && nameOK n.path) then
    return {c with filesRev := ⟨n.path, root, st.kind == .fifo⟩ :: c.filesRev}
  return c

private def walkStep (o : Options) (nameOK dirOK : String → Bool) (cli : List Rule)
    (state : Cursor) : FreeSys CoreCaps (Cursor ⊕ Listing) := do
  match state.todo with
  | [] => return .inr ⟨state.filesRev.reverse, String.join state.errorsRev.reverse⟩
  | job :: tail =>
    let c : Cursor := {state with todo := tail}
    match job with
    | .visit n =>
      match ← FreeSys.call (.fstatat none (bs n.path) (n.revParts.isEmpty || o.followLinks)) hFs with
      | .ok st => return .inl (classify o nameOK dirOK cli c n st)
      | .err .EINTR => return .inl state
      | .err e =>
        if !n.revParts.isEmpty && o.followLinks then
          if o.listNames then
            let take := !excluded cli n false && typeOK o.exts (n.revParts.headD "") && nameOK n.path
            return .inl (if take then {c with filesRev := ⟨n.path,false,false⟩ :: c.filesRev} else c)
          return .inl (c.addError o ("ERR: Skipping " ++ n.path ++ ": Error fstat()ing file.\n"))
        return .inl (statError o c n e)
      | .wouldBlock _ => return .inl (statError o c n .EAGAIN)
    | .scanDir n id sub =>
      match ← (readDirectory n.path (n.revParts.isEmpty || o.followLinks) id).step sub with
      | .inl next => return .inl {c with todo := .scanDir n id next :: tail}
      | .inr (.ok es) =>
        let sources := localSources o n.path es
        if sources.isEmpty then return .inl {c with todo := schedule o n [] es tail}
        return .inl {c with todo := .localRules n es {sources} :: tail}
      | .inr (.err .EINTR) => return .inl {c with todo := .scanDir n id none :: tail}
      | .inr bad =>
        let why := match bad with | .err e => reason e | _ => reason .EAGAIN
        return .inl (c.addError o ("ERR: Error opening directory " ++ n.path ++ ": " ++ why ++ "\n"))
    | .localRules n es loader =>
      match ← loadStep loader with
      | .inl next => return .inl {c with todo := .localRules n es next :: tail}
      | .inr done_ => return .inl {c with todo := schedule o n done_.rules es tail}

-- DFS preserves the order returned by getdents; a new root starts with just
-- the global rules. Name selection sees the full path *before* forDisplay.
def enumerate (o : Options) (nameOK dirOK : String → Bool) (home : String) :=
  (globalFiles o home).bind fun global =>
    let external := o.ignoreFile.toList.map fun path => Source.mk path true false
    (loadSources external).bind fun extra =>
      let cli := if useAutomatic o then addLines extra.rules o.ignore else []
      let roots := if o.paths.isEmpty then ["."] else o.paths
      let scopes := if global.rules.isEmpty then [] else [Scope.mk 0 global.rules]
      let todo := roots.map fun p => Job.visit {path := rootSpelling p, scopes}
      let err := if o.silent then [] else extra.errorsRev
      PosixMachine.mk (Δ := CoreCaps) ({todo, errorsRev := err} : Cursor) (walkStep o nameOK dirOK cli)

end Ag.Walk

