import Rip.Types
import Rip.Ignore
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Rip.Walk
open LojitaCtx.Posix
open LojitaCtx.Io
open Rip.Ignore

private def hFd : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def pathStat (p : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys hFs

private def fdStat (fd : Fd) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hFd

private def joinPath (a b : String) : String :=
  if a.isEmpty || a.endsWith "/" then a ++ b else a ++ "/" ++ b

/-- Path spelling is retained for syscalls and output. Components are used only for
    anchoring and inherited rule lookup, never to rewrite an argument before opening it. -/
private structure Site where
  path : String
  parts : List String

private def Site.child (d : Site) (name : String) : Site :=
  ⟨joinPath d.path name, d.parts ++ [name]⟩

private def rootSites (cwd p : String) : List Site × Site := Id.run do
  let whole := if p.startsWith "/" then p else joinPath cwd p
  let parts := ((whole.splitOn "/").foldl (fun rev s =>
    if s == "" || s == "." then rev
    else if s == ".." then rev.drop 1 else s :: rev) []).reverse
  let mut base : Site := ⟨if whole.startsWith "/" then "/" else ".", []⟩
  let mut parents := []
  for name in parts do
    parents := base :: parents
    base := base.child name
  return (parents.reverse, ⟨p, parts⟩)

private def errnoText (e : Errno) : String :=
  match e with
  | .ENOENT => "No such file or directory"
  | .EINTR => "Interrupted system call"
  | .EIO => "Input/output error"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EACCES => "Permission denied"
  | .EEXIST => "File exists"
  | .EXDEV => "Invalid cross-device link"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EINVAL => "Invalid argument"
  | .EMFILE => "Too many open files"
  | .ENOSPC => "No space left on device"
  | .ESPIPE => "Illegal seek"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ENAMETOOLONG => "File name too long"
  | .ENOTEMPTY => "Directory not empty"
  | .ELOOP => "Too many levels of symbolic links"
  | .ECONNREFUSED => "Connection refused"
  | .ETIMEDOUT => "Connection timed out"
  | .EPERM => "Operation not permitted"
  | .ENOTTY => "Inappropriate ioctl for device"
  | .ENXIO => "No such device or address"
  | .ERANGE => "Numerical result out of range"
  | .EOPNOTSUPP => "Operation not supported"
  | .ENOTCONN => "Transport endpoint is not connected"
  | .EISCONN => "Transport endpoint is already connected"
  | .ENOTSOCK => "Socket operation on non-socket"
  | .ESRCH => "No such process"
  | .ECHILD => "No child processes"
  | .ENOSYS => "Function not implemented"
  | .EADDRINUSE => "Address already in use"
  | .other n => "Unknown error " ++ toString n

def walkError (p : String) (e : Errno) : String :=
  p ++ ": " ++ errnoText e ++
    " (os error " ++ toString e.code ++ ")\n"

private def openConfig (p : String) : FreeSys CoreCaps (Ret Fd) := do
  match ← pathStat p false with
  | .ok st =>
    if st.kind != .regular then return .err .EINVAL
    FreeSys.call (PolyOp.acquire (.openFile none (bytes p)
      { nonblock := true, nofollow := true, cloexec := true } 0)).toSys hFs
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

private inductive Reader where
  | inspect
  | read (left : Nat) (chunksRev : List Bytes)

/-- Inspect the opened fd as well as the pathname. Only read a regular file, and only
    up to its sampled length. This covers a replaced ignore file or a growing pseudo-file. -/
private def configReader (fd : Fd) : PosixMachine CoreCaps Reader (Ret Bytes) :=
  ⟨.inspect, fun
    | .inspect => do
      match ← fdStat fd with
      | .ok st =>
        if st.kind == .regular then return .inl (.read st.size [])
        else return .inr (.err .EINVAL)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .read left rev => do
      if left == 0 then return .inr (.ok rev.reverse.flatten)
      let n := min left 65536
      match ← FreeSys.call (PolyOp.observe (.stream fd n none)).toSys hFd with
      | .ok buf =>
        let chunk := buf.data.toList.take n
        if chunk.isEmpty then return .inr (.ok rev.reverse.flatten)
        else return .inl (.read (left - chunk.length) (chunk :: rev))
      | .err .EINTR => return .inl (.read left rev)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)⟩

private def configFile (p : String) :=
  FsLib.withFd hFd (openConfig p) configReader

private def configText (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some text => text
  | none => String.intercalate "\n" ((bs.splitOn (10 : UInt8)).filterMap
      (fun line => String.fromUTF8? line.toByteArray))

private abbrev Configs := List (Source × String)

private inductive LocalState where
  | beginDir
  | next (scope : Scope) (pending : Configs)
  | reading (scope : Scope) (src : Source) (path : String) (rest : Configs)
      (rs : Option (Fd × Reader))

/-- One directory of the ignore stack. Missing configuration files are optional.
    Git-specific filters apply inside a repository; .ignore does not require Git. No .git config or scanned file contents are opened here. -/
private def directoryScope (d : Site) (inherited : Scope) :
    PosixMachine CoreCaps LocalState Scope :=
  ⟨.beginDir, fun
    | .beginDir => do
      let marker ← pathStat (joinPath d.path ".git") false
      if let .err .EINTR := marker then return .inl .beginDir
      let (repo, gitDir) : Bool × Bool := match marker with
        | .ok st => (st.kind == FileKind.directory || st.kind == FileKind.regular, st.kind == FileKind.directory)
        | _ => (false, false)
      let scope := if repo then inherited.newRepo else inherited
      let files : Configs := (if gitDir then [(Source.infoExclude, ".git/info/exclude")] else []) ++
        (if scope.inRepo then [(Source.gitIgnore, ".gitignore")] else []) ++
        [(Source.dotIgnore, ".ignore")]
      return .inl (.next scope files)
    | .next scope [] => pure (.inr scope)
    | .next scope ((src, name) :: rest) =>
      pure (.inl (.reading scope src (joinPath d.path name) rest none))
    | .reading scope src path rest rs => do
      match ← (configFile path).step rs with
      | .inl rs' => return .inl (.reading scope src path rest rs')
      | .inr (.ok bs) =>
        let isSecrets := match src with | .secrets => true | _ => false
        let p := parse (configText bs) isSecrets
        return .inl (.next (scope.add src d.parts.length p) rest)
      | .inr (.err .EINTR) => return .inl (.reading scope src path rest none)
      | .inr _ => return .inl (.next scope rest)⟩

/-- Default directory filtering, after resolving all ignore files. An explicit
    negation may unhide a file; nested .git metadata is not traversed. -/
private def visible (scope : Scope) (site : Site) (dir : Bool) : Bool :=
  let name := site.parts.getLastD ""
  name != ".git" && (scope.permit? site.parts dir).getD (!name.startsWith ".")

/-- Test strict explicit paths against rules on each ancestor as well as the leaf:
    excluding a directory prunes the whole subtree even for a basename rule. -/
private def strictlyIgnored (scope : Scope) (site : Site) (dir : Bool) : Bool := Id.run do
  let mut rev := []
  let mut count := 0
  let n := site.parts.length
  for p in site.parts do
    rev := p :: rev
    count := count + 1
    if scope.permit? rev.reverse (count < n || dir) == some false then return true
  return false

private def listDir (d : Site) (explicit : Bool) :=
  FsLib.withFd hFd (FreeSys.call (PolyOp.acquire (.openFile none (bytes d.path)
    { directory := true, nofollow := !explicit, cloexec := true } 0)).toSys hFs)
    (fun fd => FsLib.readDirFd hFs fd)

private inductive Job where
  | root (p : String)
  | parents (dirs : List Site) (root : Site) (kind : FileKind) (scope : Scope)
  | entry (site : Site) (scope : Scope)

private def childJobs (d : Site) (scope : Scope) (entries : List DirEntry) : List Job :=
  entries.filterMap fun entry => do
    if entry.kind != .regular && entry.kind != .directory then none else
      let name ← String.fromUTF8? entry.name.toByteArray
      if name.isEmpty || name == "." || name == ".." || name.contains '/' || name.contains (Char.ofNat 0)
        then none else
        let site := d.child name
        if visible scope site (entry.kind == .directory) then some (.entry site scope) else none

private inductive After where
  | parents (more : List Site) (root : Site) (kind : FileKind)
  | children (explicit : Bool)

private inductive Phase where
  | cwd
  | globalIgnore (s : Option (Fd × Reader))
  | next
  | load (site : Site) (scope : Scope) (after : After) (localState : LocalState)
  | listing (site : Site) (scope : Scope) (explicit : Bool) (s : Option (Fd × List DirEntry))

abbrev Result := List (String × List String) × String

private structure Work where
  cwd : String := "."
  jobs : List Job
  filesRev : List (String × List String) := []
  errorsRev : List String := []
  localRules : Parsed := {}
  parentCache : List (String × Scope) := []

structure State where
  private work : Work
  private phase : Phase

private abbrev Round := FreeSys CoreCaps (Sum State Result)

private def again (w : Work) (phase : Phase := .next) : Round :=
  pure (.inl ⟨w, phase⟩)

private def err (w : Work) (p : String) (e : Errno) : Round :=
  again { w with errorsRev := walkError p e :: w.errorsRev }

private def emit (w : Work) (p : String) (scope : Scope) : Round :=
  again { w with filesRev := (p, scope.values) :: w.filesRev }

private def enqueue (w : Work) (job : Job) : Round :=
  again { w with jobs := job :: w.jobs }

/-- An explicitly named pipe is only a readable candidate when it denotes stdin.
    Compare identities so descriptor aliases work without ever opening an arbitrary FIFO. -/
private def explicitKind (st : StatObs) : FreeSys CoreCaps (Ret Bool) := do
  if st.kind == .regular || st.kind == .directory then return .ok true
  if st.kind != .fifo then return .ok false
  match ← fdStat 0 with
  | .ok orig => return .ok (orig.kind == FileKind.fifo && orig.dev == st.dev && orig.ino == st.ino)
  | .err .EINTR => return .err .EINTR
  | _ => return .ok false

private def runJob (opts : Rip.Types.Opts) (w : Work) : Job → Round
  | .root p => do
    if p == "-" then return .inl ⟨w, .next⟩
    match ← pathStat p true with
    | .ok st =>
      match ← explicitKind st with
      | .ok true =>
        let (dirs, site) := rootSites w.cwd p
        enqueue w (.parents (if st.kind == .directory then dirs else []) site st.kind {})
      | .err .EINTR => enqueue w (.root p)
      | _ => again w
    | .err .EINTR => enqueue w (.root p)
    | .err e => err w p e
    | .wouldBlock _ => err w p .EAGAIN
  | .parents (d :: ds) root kind scope =>
    match w.parentCache.lookup d.path with
    | some cached => enqueue w (.parents ds root kind cached)
    | none => again w (.load d scope (.parents ds root kind) .beginDir)
  | .parents [] root kind scope =>
    let cwdParts := (rootSites "." w.cwd).2.parts
    let depth := if cwdParts.isPrefixOf root.parts then cwdParts.length else 0
    let custom := ({} : Scope).add .secrets depth w.localRules
    let scope := scope.add .secrets depth w.localRules
    if opts.strictIgnore && strictlyIgnored custom root (kind == .directory) then again w
    else if kind == .directory then again w (.load root scope (.children true) .beginDir)
    else emit w root.path scope
  | .entry site scope => do
    -- Dirent types are hints. Do not follow a replaced nested entry.
    match ← pathStat site.path false with
    | .ok st =>
      if !visible scope site (st.kind == .directory) then again w
      else if st.kind == .directory then again w (.load site scope (.children false) .beginDir)
      else if st.kind == .regular then emit w site.path scope else again w
    | .err .EINTR => enqueue w (.entry site scope)
    | .err e => err w site.path e
    | .wouldBlock _ => err w site.path .EAGAIN

private def round (opts : Rip.Types.Opts) (s : State) : Round :=
  let w := s.work
  match s.phase with
  | .cwd => do
    match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs with
    | .ok b => again { w with cwd := (String.fromUTF8? b.toByteArray).getD "." } (.globalIgnore none)
    | .err .EINTR => again w .cwd
    | _ => again w (.globalIgnore none)
  | .globalIgnore rs => do
    match ← (configFile ".secretsignore").step rs with
    | .inl rs' => again w (.globalIgnore rs')
    | .inr (.ok content) => again { w with localRules := parse (configText content) true }
    | .inr _ => again w
  | .next =>
    match w.jobs with
    | [] => pure (.inr (w.filesRev.reverse, String.join w.errorsRev.reverse))
    | job :: later => runJob opts { w with jobs := later } job
  | .load d inherited after ls => do
    match ← (directoryScope d inherited).step ls with
    | .inl ls' => again w (.load d inherited after ls')
    | .inr scope =>
      match after with
      | .parents more root kind =>
        enqueue { w with parentCache := (d.path, scope) :: w.parentCache } (.parents more root kind scope)
      | .children explicit => again w (.listing d scope explicit none)
  | .listing d scope explicit ds => do
    match ← (listDir d explicit).step ds with
    | .inl ds' => again w (.listing d scope explicit ds')
    | .inr (.ok es) => again { w with jobs := childJobs d scope es ++ w.jobs }
    | .inr (.err .EINTR) => again w (.listing d scope explicit none)
    | .inr (.err e) => err w d.path e
    | .inr (.wouldBlock _) => err w d.path .EAGAIN

/-- Depth first in argument and directory-entry order; each pair uses the same path
    for reading and printing. Only ignore files are opened for reading by this walk. -/
def collect (opts : Rip.Types.Opts) : PosixMachine CoreCaps State Result :=
  let roots := if opts.paths.isEmpty then ["."] else opts.paths
  ⟨⟨{ jobs := roots.map Job.root }, .cwd⟩, round opts⟩

end Rip.Walk
