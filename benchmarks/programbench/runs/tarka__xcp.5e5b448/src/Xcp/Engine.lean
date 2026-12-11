import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
import Xcp.Platform
import Xcp.Patterns
import Xcp.Plan
import Xcp.Files
import Xcp.Progress
import Xcp.Pool
namespace Xcp.Engine
open LojitaCtx.Posix Xcp.Types Xcp.Platform Xcp.Plan Xcp.Files

structure Visit where
  root : Root
  rel : String := ""
  rules : List IgnoreRule := []
  targetId : Option (Nat × Nat) := none
  deriving Inhabited

structure Batch where
  roots : List Root
  visits : List Visit := []
  count : Nat := 0
  size : Nat := 0
  frames : Nat := 0
  lastFrame : Nat := 0
  active : List Xcp.Pool.Active := []
  deriving Inhabited

inductive Action where
  | init (result : Result)
  | walk (b : Batch)
  | start (b : Batch) (job : Job) (backup : Option String)
  | copy (b : Batch) (t : Transfer) (r : Xcp.Files.Range) (others : List Fd)
  | flush (b : Batch)
  | fail (b : Batch) (error : String)

abbrev Next := Pending Action ⊕ UInt32

def go (a : Action) : Next := .inl (.run a)

def byBlock (c : Context) := c.o.driver == "parblock"
def walker (c : Context) : Nat := if byBlock c then 4 else 3
def walkDebug (c : Context) (s : String) := debugMsg c (walker c) "libxcp::operations" s
def thread (n : Nat) := "ThreadId(" ++ toString n ++ ")"

def message (c : Context) (job : Job) (kind : String) : F Unit := do
  let pre := if byBlock c then "Dispatch[" else "Worker["
  if !byBlock c then
    debugMsg c job.tid "libxcp::drivers::parfile" ("Received operation " ++ kind ++
      "(" ++ quoted job.src ++ ", " ++ quoted job.dst ++ ")")
  info c (pre ++ thread job.tid ++ "]: " ++ kind ++ " " ++ job.route)

def listChildren (b : Batch) (v : Visit) (src : String) : Next :=
  .inl (.listing (bytes src) none fun result =>
    match result with
    | .ok entries =>
      let more := entries.filterMap fun e =>
        let name := str e.name
        if name.isEmpty then none else some { v with rel := join v.rel name }
      .walk { b with visits := more ++ b.visits }
    | _ =>
      let reason := osError (fault result)
      .fail b ("IO error for operation on " ++ src ++ ": " ++ reason ++ "\n\nCaused by:\n    " ++ reason))

def dirError (c : Context) (e : Errno) : F Next := do
  let msg := "Error creating target directory: " ++ osError e
  logLine c "ERROR" msg
  return .inr (← output (failure ("Error during copy: " ++ msg)))

def directory (c : Context) (b : Batch) (v : Visit) (src dst : String) (link : Bool) : F Next := do
  walkDebug c ("Creating target directory " ++ quoted dst)
  let r ← createDirs dst
  if (asOpt r).isNone then dirError c (fault r)
  else if link && !v.rel.isEmpty then return go (.walk b)
  else
    let mut v := v
    if v.rel.isEmpty then
      if let .ok target ← stat dst then
        v := { v with targetId := some (target.dev, target.ino) }
    return listChildren b v src

def sourcePath (c : Context) (src : String) : F (Except Errno String) :=
  if c.o.dereference then resolve c.cwd src else pure (.ok src)

def visit (c : Context) (b : Batch) (v : Visit) : F Next := do
  let src := join v.root.src v.rel
  let dst := join v.root.dst v.rel
  let raw ← stat src false
  let .ok st := raw | return go (.fail b (osError (fault raw)))
  let rel := if !v.rel.isEmpty then v.rel else
    let top := (parts src).filter (· != ".")
    if !src.startsWith "/" && !src.endsWith "/" && top.length == 1 then top.headD "" else ""
  if Xcp.Patterns.ignored v.rules rel (st.kind == .directory) then
    return go (.walk b)
  walkDebug c ("Got tree entry Ok(DirEntry(" ++ quoted src ++ "))")
  let d ← stat dst
  if c.o.noClobber && (asOpt d).isSome then
    return .inr (← received c ("Destination Exists: Destination file exists and --no-clobber is set., " ++ dst))
  let resolved ← sourcePath c src
  if let .error e := resolved then return go (.fail b (osError e))
  let source := resolved.toOption.getD src
  let st' ← if c.o.dereference then stat source else pure raw
  let .ok attrs := st' | return go (.fail b (osError (fault st')))
  if attrs.kind == .directory then
    -- Never recurse through the new output directory, even via an alias.
    if v.targetId == some (attrs.dev, attrs.ino) && st.kind == .directory then
      return ← dirError c .ENAMETOOLONG
    return ← directory c b v src dst (st.kind == .symlink)
  let tid := if byBlock c then 3 else 4 + (b.count % max 1 c.o.workers)
  let job : Job := ⟨source, dst, tid⟩
  let b := { b with count := b.count + 1 }
  if attrs.kind == .symlink then
    let target ← readLink source
    let .ok target := target | return go (.fail b (osError (fault target)))
    message c { job with src := str target } "Symlink"
    let result ← graph (.symlink target none (bytes dst))
    if byBlock c && (asOpt result).isNone then
      logLine c "ERROR" ("Error symlinking: " ++ quoted (str target) ++ " -> " ++ quoted dst ++ "; aborting.")
      return .inr (← received c ("Error during copy: " ++ osError (fault result)))
    if v.rel.isEmpty && v.root.isDirectory then return listChildren b v src
    return go (.walk b)
  if attrs.kind != .regular then
    message c job "Special file"
    if attrs.kind != .fifo then return go (.fail b (osError .EPERM))
    if (asOpt d).isSome then
      let unlinked ← graph (.unlink none (bytes dst) false)
      if (asOpt unlinked).isNone then return go (.fail b (osError (fault unlinked)))
    let created ← graph (.mkfifo none (bytes dst) (attrs.mode % 4096))
    if (asOpt created).isNone then return go (.fail b (osError (fault created)))
    return go (.walk b)
  walkDebug c ("Send copy operation " ++ quoted source ++ " to " ++ quoted dst)
  if b.roots.isEmpty && b.visits.isEmpty then
    walkDebug c ("Walk-worker finished: " ++ thread (walker c))
  message c job "Copy"
  let now ← if c.width == 0 then pure 0 else clock
  if c.width != 0 then
    Xcp.Progress.draw c 0 (b.size + attrs.size) now (b.frames > 0)
  let b := { b with size := b.size + attrs.size, frames := b.frames + 1, lastFrame := now }
  if c.o.backup != "none" && (asOpt d).isSome then
    return .inl (.listing (bytes (parent dst)) none fun entries =>
      .start b job (backupName c.o dst (value entries [])))
  return go (.start b job none)

def start (c : Context) (b : Batch) (j : Job) (backup : Option String) : F Next := do
  match ← acquire c j backup with
  | .error e => return .inr (← reportCopy c j e)
  | .ok t =>
    if let some err ← reflink c t then
      let _ ← finish c t
      return .inr (← reportCopy c j err)
    if c.o.blockSize == 0 && !c.o.noProgress && (t.attrs.size > 0 || byBlock c) then
      let _ ← finish c t
      return .inr (← output (zeroBlockFailure (byBlock c)))
    let r := t.range c.o
    if byBlock c then
      let (localPart, ids) ← Xcp.Pool.partition c.o r
      return go (.copy b t localPart ids)
    if r.stop >= Xcp.Pool.grain && (!b.visits.isEmpty || !b.roots.isEmpty) &&
        b.active.length + 1 < Xcp.Pool.slots c.o then
      if let some child ← Xcp.Pool.spawn r then
        return go (.walk { b with active := ⟨t,child⟩ :: b.active })
    return go (.copy b t r [])

def pump (c : Context) (b : Batch) (t : Transfer) (r : Xcp.Files.Range) (ids : List Fd) : F Next := do
  match ← rangeStep r with
  | .inl r' =>
    if c.width > 0 then
      let now ← clock
      if now > b.lastFrame + 50000000 then
        let outstanding := b.active.foldl (fun n a => n + a.task.attrs.size) 0
        let progress := b.size - outstanding - t.attrs.size + r'.pos
        Xcp.Progress.draw c progress b.size now true
        return go (.copy {b with lastFrame := now} t r' ids)
    return go (.copy b t r' ids)
  | .inr result =>
    let result ← Xcp.Pool.joinBlocks ids result
    let status ← finish c t
    if (asOpt result).isNone then return .inr (← reportCopy c t.job (osError (fault result)))
    if (asOpt status).isNone then return .inr (← reportCopy c t.job (osError (fault status)))
    if !b.active.isEmpty && b.active.length + 1 >= Xcp.Pool.slots c.o then
      return go (.flush b)
    return go (.walk b)

def visitRoot (c : Context) (b : Batch) (root : Root) : F Next := do
  walkDebug c ("Target base is " ++ quoted root.dst)
  if c.o.gitignore then
    let p := join root.src ".gitignore"
    info c ("Using .gitignore file " ++ quoted p)
    if let .ok s ← stat p then
      if s.kind == .regular then
        debugMsg c (walker c) "ignore::gitignore" ("opened gitignore file: " ++ p)
        return .inl (.reading (bytes p) none fun result =>
          let rules := Xcp.Patterns.parseIgnore (str (value result []))
          .walk { b with visits := [{root, rules}] })
  return go (.walk { b with visits := [{root}] })

def workersDebug (c : Context) (starting : Bool) : F Unit := do
  if !byBlock c && c.o.verbose >= 2 then
    for i in [:min 512 c.o.workers] do
      let msg := if starting then "Starting copy worker " ++ thread (i+4)
        else "Copy worker " ++ thread (i+4) ++ " shutting down"
      debugMsg c (i+4) "libxcp::drivers::parfile" msg

-- Before a later traversal step can use a path owned by a worker,
-- rejoin the active batch. New inputs need not be independent of earlier outputs.
def needFlush (b : Batch) : Bool :=
  if b.active.isEmpty then false else
  match b.visits with
  | [] => match b.roots with
    | [] => true
    | root :: _ => b.active.any fun a =>
      norm a.task.job.dst == norm root.dst || norm a.task.job.dst == norm root.src
  | v :: _ => b.active.any (fun a =>
    norm a.task.job.dst == norm (join v.root.dst v.rel) ||
    norm a.task.job.dst == norm (join v.root.src v.rel))

def dispatch (c : Context) : Action → F Next
  | .init (.error out) => do return .inr (← output out)
  | .init (.ok roots) => do
    walkDebug c ("Starting walk worker " ++ thread (walker c))
    workersDebug c true
    return go (.walk { roots })
  | .fail _ e => do return .inr (← output (failure e))
  | .start b j bak => start c b j bak
  | .copy b t r ids => pump c b t r ids
  | .flush b => do
    if let some (job, err) ← Xcp.Pool.drain c b.active then
      return .inr (← reportCopy c job (osError err))
    return go (.walk {b with active := []})
  | .walk b => do
    if needFlush b then return go (.flush b)
    if let v :: vs := b.visits then
      return ← visit c { b with visits := vs } v
    if let r :: rs := b.roots then
      return ← visitRoot c { b with roots := rs } r
    if byBlock c then
      info c "Queuing complete"
      info c "Pool complete"
    workersDebug c false
    info c "Copy complete"
    if c.width > 0 then Xcp.Progress.draw c b.size b.size (← clock) (b.frames > 0)
    return .inr 0

def step (c : Context) (a : Action) : F Next := do
  let next ← dispatch c a
  if let .inr _ := next then
    let active := match a with
      | .walk b | .start b .. | .copy b .. | .fail b _ => b.active
      | .init _ | .flush _ => []
    let _ ← Xcp.Pool.drain c active
  return next

def run (c : Context) (plan : Result) := drive (.init plan) (step c)

end Xcp.Engine
