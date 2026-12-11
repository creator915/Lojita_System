import Scc.Types
import Scc.WalkRules
import Std.Data.HashSet.Basic
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace Scc.Walk

open Scc.Types Scc.WalkRules LojitaCtx.Posix LojitaCtx.Io

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def bytes (s : String) := s.toUTF8.data.toList
private def decode (bs : Bytes) := String.fromUTF8? bs.toByteArray

private def statAt (s : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes s) follow))).toSys hFs

private def readLink (s : String) : FreeSys CoreCaps (Ret Bytes) :=
  FreeSys.call (PolyOp.getAttr (.readlink none (bytes s))).toSys hFs

-- Consume ordinary components structurally. A symlink expansion transfers the
-- remaining components to the continuation, at the resolved containing directory.
private def scanParts (expand : String → List String → FreeSys CoreCaps (Option String))
    (base : String) : List String → FreeSys CoreCaps (Option String)
  | [] => pure (some base)
  | seg :: rest => do
    if seg == "." || seg.isEmpty then scanParts expand base rest
    else if seg == ".." then scanParts expand (clean (join base "..")) rest
    else
      let probe := join base seg
      let .ok info ← statAt probe false | return none
      if info.kind != .symlink then scanParts expand probe rest
      else
        let .ok bs ← readLink probe | return none
        let some dest := decode bs | return none
        expand (if dest.startsWith "/" then "/" else base) (dest.splitOn "/" ++ rest)

private def resolveParts : Nat → String → List String → FreeSys CoreCaps (Option String)
  | 0 => scanParts (fun _ _ => pure none)
  | n+1 => scanParts (resolveParts n)

private def linkDestination (s : String) :=
  resolveParts 40 (if s.startsWith "/" then "/" else ".") (s.splitOn "/")

-- A buffered read specialized for arbitrary binary input: do not re-frame the
-- previous chunks into lines at each syscall. Nonblocking open + fstat prevents
-- reading devices/FIFOs even if a directory entry changed since enumeration.
inductive ReadPhase where
  | inspect
  | chunks (info : StatObs) (rev : List Bytes)

private def readOpened (fd : Fd) : PosixMachine CoreCaps ReadPhase (Ret (StatObs × Bytes)) :=
  ⟨.inspect, fun
    | .inspect => do
      match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo with
      | .ok info => if info.kind == .regular then return .inl (.chunks info [])
                    else return .inr (.err .EINVAL)
      | .err .EINTR => return .inl .inspect
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .chunks info rev => do
      match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
      | .ok chunk =>
        if chunk.isEmpty then return .inr (.ok (info, rev.reverse.flatten))
        else return .inl (.chunks info (chunk.data.toList :: rev))
      | .err .EINTR => return .inl (.chunks info rev)
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)⟩

private def readFile (disk : String) (follow : Bool) :=
  FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none (bytes disk)
    {nofollow := !follow, nonblock := true, cloexec := true} 0)).toSys hFs) readOpened

structure Place where
  root : String
  disk : String
  location : String
  arg : Option String := none

private def Place.child (p : Place) (name : String) : Place :=
  ⟨p.root, join p.disk name, join p.location name, none⟩

structure Folder where
  place : Place
  rules : List Rule

structure Entry where
  name : String
  kind : FileKind

private def entry? (e : DirEntry) : Option Entry := do
  let name ← decode e.name
  if name.isEmpty || name == "." || name == ".." || name.contains '/' ||
      name.contains (Char.ofNat 0) then none else return ⟨name, e.kind⟩

inductive Job where
  | folder (d : Folder)
  | file (p : Place) (isLink : Bool)
  | expand (d : Folder) (sources : List Source) (entries : List Entry)
  | skipped (msg : String)

private def childJob (pol : Policy) (d : Folder) (e : Entry) : Option Job := Id.run do
  let p := d.place.child e.name
  let dir := e.kind == .directory
  if ignored d.rules p.location e.name dir || pol.skipsPattern p.location e.name then return none
  if dir then
    if pol.omitDir p.location then return none
    return some (.folder ⟨p, d.rules⟩)
  if e.kind == .symlink && !pol.links then
    return if pol.verbose then some (.skipped ("skipping symlink file: " ++ e.name)) else none
  if e.kind != .regular && e.kind != .symlink then
    return if pol.verbose then some (.skipped ("skipping non-regular file: " ++ e.name)) else none
  return some (.file p (e.kind == .symlink))

private def missing (arg : String) := "file or directory could not be read: " ++ arg ++ "\n"

private def rootJob (pol : Policy) (input : String) : FreeSys CoreCaps (Except String (Option Job)) := do
  let arg := clean input
  let .ok node ← statAt arg false | return .error (missing arg)
  let dest ← if node.kind == .symlink then statAt arg true else pure (.ok node)
  let .ok info := dest | return .error (missing arg)
  let p : Place := ⟨arg, arg, arg, some arg⟩
  if info.kind == .directory then return .ok (some (.folder ⟨p, []⟩))
  if node.kind == .symlink && !pol.links then
    return .ok (if pol.verbose then some (.skipped ("skipping symlink file: " ++ fname arg)) else none)
  if info.kind != .regular then
    return .ok (if pol.verbose then some (.skipped ("skipping non-regular file: " ++ fname arg)) else none)
  return .ok (some (.file p (node.kind == .symlink)))

inductive Load where
  | contents (p : Place) (symlink : String)
  | scope (d : Folder) (src : Source) (later : List Source) (entries : List Entry)

private def Load.disk : Load → String
  | .contents p _ => p.disk
  | .scope d src _ _ => join d.place.disk src.name

private def Load.follow : Load → Bool
  | .contents _ s => !s.isEmpty
  | .scope .. => false

structure Timing where
  path : String
  featureNs : Nat
  readNs : Nat
  processNs : Nat

structure Cursor (A : Type) where
  pending : List Job
  value : A
  prepareNs : Nat := 0
  beginRead : Nat := 0
  timings : List Timing := []
  seen : Std.HashSet String := {}
  messages : List (Bool × String) := []

inductive State (A : Type) where
  | roots (args : List String) (revJobs : List Job)
  | next (c : Cursor A)
  | listing (c : Cursor A) (d : Folder) (sub : Option (Fd × List DirEntry))
  | reading (c : Cursor A) (dest : Load) (sub : Option (Fd × ReadPhase))

abbrev Result (A : Type) := Except String (A × List (Bool × String) × List Timing)

private def errorText : Errno → String
  | .EACCES => "permission denied"
  | .ENOENT => "no such file or directory"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .ELOOP => "too many levels of symbolic links"
  | _ => "input/output error"

private def note {A : Type} (c : Cursor A) (msg : String) (err : Bool := false) : Cursor A :=
  {c with messages := (err,msg)::c.messages}

private def finishRead {A : Type} (pol : Policy) (consume : A → RawFile → A) (c : Cursor A) (dest : Load)
    (r : Ret (StatObs × Bytes)) : State A ⊕ Result A :=
  match dest with
  | .contents p link =>
    match r with
    | .ok (_, data) => .inl (.next { c with value := consume c.value ⟨p.location, link, data⟩ })
    | .err e =>
      let path := p.location
      let msg := "error reading: " ++ path ++ " error opening " ++ path ++ ": open " ++ path ++ ": " ++ errorText e
      .inl (.next (if pol.verbose then note c msg else c))
    | _ => .inl (.next c)
  | .scope d src later entries =>
    let rules := match r with
      | .ok (_, data) =>
        match decode data with
        | none => d.rules
        | some text => addRules src d.place.location text d.rules
      | _ => d.rules
    .inl (.next {c with pending := .expand {d with rules := rules} later entries :: c.pending})

private def filesFirst (jobs : List Job) : List Job :=
  let (files,dirs) := jobs.partition (fun j => match j with | .folder .. => false | _ => true)
  files ++ dirs

private def nanoseconds : FreeSys CoreCaps Nat := do
  let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) | return 0
  return n

private def advance {A : Type} (pol : Policy) (want : String → Bool) (c : Cursor A) : FreeSys CoreCaps (State A ⊕ Result A) := do
  let job :: tl := c.pending | return .inr (.ok (c.value, c.messages.reverse, c.timings.reverse))
  let c := {c with pending := tl}
  match job with
  | .folder d => return .inl (.listing c d none)
  | .skipped msg => return .inl (.next (note c msg))
  | .expand d (src :: later) entries => return .inl (.reading c (.scope d src later entries) none)
  | .expand d [] entries =>
    return .inl (.next {c with pending := filesFirst (entries.filterMap (childJob pol d)) ++ tl})
  | .file p isLink =>
    let symlink ← if isLink then linkDestination p.disk else pure (some "")
    let some link := symlink | do
      let .ok bs ← readLink p.disk | return .inl (.next c)
      let dest := (decode bs).getD ""
      let dest := if dest.startsWith "/" then clean dest else clean (join (parentOf p.disk) dest)
      return .inl (.next (note c ("lstat " ++ dest ++ ": no such file or directory") true))
    let key := if link.isEmpty then p.location else link
    if c.seen.contains key then
      return .inl (.next (if pol.verbose then note c ("skipping already processed file: " ++ key) else c))
    let c := {c with seen := c.seen.insert key}
    if isLink || pol.byteLimit.isSome then
      let .ok info ← statAt key true | return .inl (.next c)
      if info.kind != .regular then
        return .inl (.next (if pol.verbose then note c ("skipping non-regular file: " ++ p.location) else c))
      if pol.byteLimit.any (fun maxBytes => info.size >= maxBytes) then
        return .inl (.next (if pol.verbose then note c ("skipping large file due to byte size: " ++ p.location) else c))
    let start ← if pol.trace then nanoseconds else pure 0
    if !want p.location then return .inl (.next c)
    let ready ← if pol.trace then nanoseconds else pure 0
    return .inl (.reading {c with prepareNs := ready-start, beginRead := ready} (.contents p link) none)

private def stepWalk {A : Type} (pol : Policy) (init : A) (consume : A → RawFile → A)
    (want : String → Bool) : State A → FreeSys CoreCaps (State A ⊕ Result A)
  | .roots [] rev => pure (.inl (.next {pending := filesFirst rev.reverse, value := init}))
  | .roots (arg :: tl) rev => do
    match ← rootJob pol arg with
    | .error s => return .inr (.error s)
    | .ok (some job) => return .inl (.roots tl (job :: rev))
    | .ok none => return .inl (.roots tl rev)
  | .next c => advance pol want c
  | .listing c d sub => do
    match ← (FsLib.readDir hIo hFs (bytes d.place.disk)).step sub with
    | .inl n => return .inl (.listing c d n)
    | .inr (.ok es) =>
      let entries := es.filterMap entry?
      let sources := pol.sources.filter (fun src =>
        entries.any (fun e => e.kind == .regular && e.name == src.name))
      return .inl (.next {c with pending := .expand d sources entries :: c.pending})
    | .inr (.err .EINTR) => return .inl (.listing c d none)
    | .inr (.err e) => return .inl (.next (note c ("open " ++ d.place.disk ++ ": " ++ errorText e) true))
    | .inr _ => return .inl (.next c)
  | .reading c dest sub => do
    match ← (readFile dest.disk dest.follow).step sub with
    | .inl n => return .inl (.reading c dest n)
    | .inr (.err .EINTR) => return .inl (.reading c dest none)
    | .inr result =>
      if pol.trace then
        if let .contents p _ := dest then
          let endRead ← nanoseconds
          let out := finishRead pol consume c dest result
          let endProcess ← nanoseconds
          if let .inl (.next after) := out then
            let timing : Timing := ⟨p.location, c.prepareNs, endRead-c.beginRead, endProcess-endRead⟩
            return .inl (.next {after with timings := timing :: after.timings})
          return out
      return finishRead pol consume c dest result

def fold {A : Type} (cfg : Config) (init : A) (consume : A → RawFile → A) (want : String → Bool := fun _ => true) :=
  PosixMachine.mk (.roots (if cfg.paths.isEmpty then ["."] else cfg.paths) []) (stepWalk (policy cfg) init consume want)

def collect (cfg : Config) := (fold cfg ([] : List RawFile) (fun xs f => f::xs)).map (·.map (·.1.reverse))

end Scc.Walk

