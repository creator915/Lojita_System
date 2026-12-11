import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import Pig.Types
import Pig.Pipe
import Pig.Platform
import Pig.Zone
namespace Pig.Files
open LojitaCtx.Posix Pig.Types Pig.Platform

structure ProductData where
  data : ByteArray := ByteArray.empty
  storedName : String := ""
  stamp : Nat := 0
  listing : String := ""
  err : String := ""
  code : UInt32 := 0
  accepted : Bool := true

structure Codecs where
  streamOps : Pig.Zone.Info → Opts → Option String → Nat → Nat → Pig.Pipe.Ops
  encode : Pig.Zone.Info → Opts → ByteArray → Option String → Nat → Nat → Nat → ByteArray
  decode : Pig.Zone.Info → Opts → ByteArray → String → Nat → Bool → ProductData

structure Queue where
  cfg : Opts
  prog : String := "executable"
  zone : Pig.Zone.Info := {}
  pending : List (Option String)
  status : UInt32 := 0
  firstListing : Bool := true
  ttyIn : Bool := false
  ttyOut : Bool := false

structure Source where
  path : Option String
  obs : StatObs

def Source.label (s : Source) := s.path.getD "<stdin>"
def Source.mtime (s : Source) := s.obs.mtimeNs / 1000000000
def unpacking (cfg : Opts) := cfg.decompress || cfg.list || cfg.test

def suffix (cfg : Opts) : String :=
  cfg.suffix.getD (match cfg.format with | .gzip => ".gz" | .zlib => ".zz" | .zip => ".zip")

def suffixes := [".z", "-z", "_z", ".Z", ".gz", "-gz", ".zz", "-zz", ".zip", ".ZIP", ".tgz"]

def stripSuffix (path : String) : Option String := do
  let sfx ← suffixes.find? (fun s => path.length > s.length && path.endsWith s)
  let stem := (path.dropEnd sfx.length).toString
  return if sfx == ".tgz" then stem ++ ".tar" else stem

def lookupPath (name : String) : List String → Sys (Option (String × StatObs))
  | [] => pure none
  | sfx :: rest => do
    match ← stat (name ++ sfx) with
    | .ok st => return some (name ++ sfx, st)
    | _ => lookupPath name rest

def restorePath (src name : String) : String :=
  let dir := (src.dropEnd (baseName src).length).toString
  let base := baseName name
  if base.isEmpty || base == "." || base == ".." then (stripSuffix src).getD (src ++ ".out")
  else dir ++ base

inductive Step where
  | boot
  | next (q : Queue)
  | scan (q : Queue) (dir : String) (fd : Fd) (rev : List (Option String))
  | read (q : Queue) (s : Source) (fd : Fd) (input : ByteArray)
  | write (q : Queue) (s : Source) (result : ProductData) (dest : Option String) (fd cursor : Nat)
  | pump (q : Queue) (s : Source) (src : Fd) (dest : Option String) (dst : Fd) (pipe : Pig.Pipe.State)
  | halt (rc : UInt32)

def notice (q : Queue) (s : String) := diagnose q.cfg (named q.prog s)

def skip (q : Queue) (s : String) (rc : UInt32 := 1) : Sys Step := do
  notice q ("executable: skipping: " ++ s ++ "\n")
  return .next {q with status := max q.status rc}

def abortAt (q : Queue) (s : String) (rc : UInt32) : Sys Step := do
  notice q ("executable: abort: " ++ s ++ "\n")
  return .halt rc

def badIo (q : Queue) (name : String) (e : Errno) (isWrite := false) : Sys Step :=
  abortAt q ((if isWrite then "write" else "read") ++ " error on " ++ name ++ " (" ++ errorText e ++ ")") (UInt32.ofNat e.code)

def ttyRefusal (q : Queue) : Sys Step :=
  abortAt q "trying to write compressed data to a terminal (use -f to force)" 22

def file (q : Queue) (p : String) (st : StatObs) : Sys Step := do
  let cfg := q.cfg
  if st.kind == .directory then
    if !cfg.recursive then return ← skip q (p ++ " is a directory")
    let d ← FreeSys.call (PolyOp.acquire (.openFile none (bytes p) { directory := true, cloexec := true } 0)).toSys fsCap
    match d with
    | .ok fd => return .scan q (if p.endsWith "/" then p else p ++ "/") fd []
    | .err e => return ← badIo q p e
    | _ => return ← badIo q p .EAGAIN
  if st.kind != .symlink && st.kind != .regular && st.kind != .fifo then
    return ← skip q (p ++ " is a special file or device")
  if st.kind == .symlink && !cfg.force && !cfg.toStdout then
    return ← skip q (p ++ " is a symbolic link")
  if st.nlink > 1 && st.kind == .regular && !cfg.force && !cfg.toStdout && !cfg.keep && !cfg.test && !cfg.list then
    return ← skip q (p ++ " has " ++ toString (st.nlink - 1) ++ " other link" ++ (if st.nlink > 2 then "s" else ""))
  if !unpacking cfg && !cfg.force && p.endsWith (suffix cfg) then
    return ← skip q (p ++ " ends with " ++ suffix cfg) 0
  if cfg.decompress && !cfg.test && !cfg.list && !cfg.toStdout && (stripSuffix p).isNone then
    return ← skip q (p ++ " does not have compressed suffix")
  if cfg.toStdout && !unpacking cfg && !cfg.force && q.ttyOut then return ← ttyRefusal q
  match ← openRead p with
  | .ok fd => return .read q ⟨some p,st⟩ fd ByteArray.empty
  | .err e => badIo q p e
  | _ => badIo q p .EAGAIN

def nextFile (q : Queue) : Sys Step := do
  match q.pending with
  | [] => return .halt q.status
  | arg :: rest =>
    let q := { q with pending := rest }
    match arg with
    | none =>
      if !unpacking q.cfg && !q.cfg.force && q.ttyOut then return ← ttyRefusal q
      let r ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys fdCap
      let st := match r with
        | .ok obs => if obs.kind == .regular then obs else { obs with mtimeNs := 0 }
        | _ => default
      return .read q ⟨none, st⟩ 0 ByteArray.empty
    | some path =>
      let names := if unpacking q.cfg then "" :: suffixes else [""]
      match ← lookupPath path names with
      | some (p, st) => file q p st
      | none => skip q (path ++ " does not exist")

def scanRound (q : Queue) (dir : String) (fd : Fd) (rev : List (Option String)) : Sys Step := do
  let ds ← FreeSys.call (PolyOp.observe (.dirEntries fd 128)).toSys fsCap
  match ds with
  | .ok [] =>
    let _ ← close fd
    return .next {q with pending := rev.reverse ++ q.pending}
  | .ok es =>
    let list : List DirEntry := es
    let rev := list.foldl (fun acc e =>
      if e.name == [46] || e.name == [46,46] then acc
      else some (dir ++ string e.name) :: acc) rev
    return .scan q dir fd rev
  | .err .EINTR => return .scan q dir fd rev
  | .err e =>
    let _ ← close fd
    badIo q dir e
  | _ =>
    let _ ← close fd
    badIo q dir .EAGAIN

def handleResult (q : Queue) (r : ProductData) : Sys Step := do
  notice q r.err
  return .next { q with status := max q.status r.code }

def progress (q : Queue) (s : Source) (dest : String) : Sys Unit :=
  if q.cfg.verbosity >= 2 then msg 2 (s.label ++ " to " ++ dest ++ " ") else pure ()

def destFd (q : Queue) (path : String) : Sys (Ret Fd) := do
  let op ← openWrite path false
  match op with
  | .err .EEXIST =>
    let yes ← if q.cfg.force then pure true else
      if q.ttyIn && q.cfg.verbosity != 0 then do
        msg 2 (path ++ " exists -- overwrite (y/n)? ")
        match ← readFd 0 4096 with
        | .ok bs => pure ((bs.data.toList.dropWhile (fun c => c == 32 || c == 9 || c == 13)).head?.any (fun c => c == 121 || c == 89))
        | _ => pure false
      else pure false
    if !yes then return .err .EEXIST
    let _ ← unlink path
    openWrite path true
  | other => pure other

def save (q : Queue) (s : Source) (r : ProductData) : Sys Step := do
  if !r.accepted || q.cfg.list || q.cfg.test then
    if !r.listing.isEmpty && q.cfg.verbosity > 0 then msg 1 r.listing
    return ← handleResult {q with firstListing := q.firstListing && r.listing.isEmpty} r
  let some source := s.path | do
    progress q s "<stdout>"
    return .write q s r none 1 0
  if q.cfg.toStdout then
    progress q s "<stdout>"
    return .write q s r none 1 0
  let outPath := if !q.cfg.decompress then source ++ suffix q.cfg
    else if q.cfg.storeName.getD false && !r.storedName.isEmpty then restorePath source r.storedName
    else (stripSuffix source).getD (source ++ ".out")
  if outPath == source then return ← skip q (outPath ++ " exists")
  match ← destFd q outPath with
  | .ok fd =>
    progress q s outPath
    return .write q s r (some outPath) fd 0
  | .err .EEXIST => skip q (outPath ++ " exists")
  | .err e => badIo q outPath e true
  | _ => badIo q outPath .EAGAIN true

private def stopReading (s : Source) (fd : Fd) : Sys Unit := do
  if s.path.isSome then let _ ← close fd

private def startPipe (codec : Codecs) (q : Queue) (s : Source) (src : Fd) : Sys Step := do
  let dest := if q.cfg.toStdout then none else s.path.map (· ++ suffix q.cfg)
  let target ← match dest with
    | none => pure (.ok 1)
    | some p => destFd q p
  let .ok dst := target | do
    stopReading s src
    match target with
    | .err .EEXIST => skip q ((dest.getD "<stdout>") ++ " exists")
    | .err e => badIo q (dest.getD "<stdout>") e true
    | _ => badIo q (dest.getD "<stdout>") .EIO true
  let time ← if q.cfg.format == .zip then now else pure 0
  let ops := codec.streamOps q.zone q.cfg s.path s.mtime time
  progress q s (dest.getD "<stdout>")
  return .pump q s src dest dst (Pig.Pipe.init ops src dst)

private def pumpRound (q : Queue) (s : Source) (src : Fd) (dest : Option String) (dst : Fd)
    (st : Pig.Pipe.State) : Sys Step := do
  match ← Pig.Pipe.step st with
  | .inl st => return .pump q s src dest dst st
  | .inr result =>
    stopReading s src
    match result with
    | .ok () => return .write q s {} dest dst 0
    | .error (writing, e) =>
      if let some p := dest then
        let _ ← close dst
        let _ ← unlink p
      badIo q (if writing then dest.getD "<stdout>" else s.label) e writing

def readRound (codec : Codecs) (q : Queue) (s : Source) (fd : Fd) (buf : ByteArray) : Sys Step := do
  if !unpacking q.cfg && q.cfg.processes > 1 && !q.cfg.rsyncable then
    return ← startPipe codec q s fd
  match ← readFd fd 131072 with
  | .ok chunk =>
    if chunk.size != 0 then return .read q s fd (buf ++ chunk)
    if s.path.isSome then let _ ← close fd
    if unpacking q.cfg then
      let clock ← if q.cfg.list || q.cfg.storeTime.getD false then now else pure 0
      return ← save q s (codec.decode q.zone q.cfg buf s.label clock q.firstListing)
    let time ← if q.cfg.format == .zip then now else pure 0
    save q s {data := codec.encode q.zone q.cfg buf s.path s.mtime time s.obs.mode }
  | .err .EINTR => return .read q s fd buf
  | .err e =>
    if s.path.isSome then let _ ← close fd
    badIo q s.label e
  | _ =>
    if s.path.isSome then let _ ← close fd
    badIo q s.label .EAGAIN

def writeRound (q : Queue) (s : Source) (r : ProductData) (dest : Option String) (fd off : Nat) : Sys Step := do
  if off < r.data.size then
    match ← writeFd fd (r.data.extract off (min r.data.size (off+131072))) with
    | .ok 0 => return ← badIo q (dest.getD "<stdout>") .EIO true
    | .ok n => return .write q s r dest fd (off+n)
    | .err .EINTR => return .write q s r dest fd off
    | .err e => return ← badIo q (dest.getD "<stdout>") e true
    | _ => return ← badIo q (dest.getD "<stdout>") .EAGAIN true
  if let some path := dest then
    let success := r.code == 0 || r.err.startsWith "executable: warning: "
    if success then
      let attrs ← if s.obs.kind == .symlink then do
        match ← stat s.label true with
        | .ok obs => pure obs
        | _ => pure s.obs
        else pure s.obs
      let mtime := if q.cfg.decompress && q.cfg.storeTime.getD false && r.stamp != 0
        then r.stamp * 1000000000 else attrs.mtimeNs
      if attrs.kind == .regular then setMetadata fd path attrs mtime q.cfg.synchronous
    let _ ← close fd
    if !success then let _ ← unlink path
    else if !q.cfg.keep && !r.err.endsWith "entries after the first were ignored\n" then
      if let some input := s.path then let _ ← unlink input
  notice q r.err
  if q.cfg.verbosity >= 2 then msg 2 "\n"
  return .next { q with status := max q.status r.code }

def boot (parser : Opts → List String → String → String → Command) : Sys Step := do
  let settings ← options parser
  let ttyIn ← terminal 0
  let ttyOut ← terminal 1
  let cmd := match settings.cmd with
    | .run cfg _ => if settings.args.isEmpty && ttyIn && ttyOut && cfg.verbosity > 0 then
        parser cfg ["-h"] "" "" else settings.cmd
    | cmd => cmd
  match cmd with
  | .stop rc out err =>
    msg 1 out
    stopMsg settings.prog err
    return .halt rc
  | .run cfg files =>
    let zone ← if cfg.list || cfg.format == .zip || cfg.storeTime == some true then Pig.Zone.current else pure {}
    return .next {cfg, zone, prog := settings.prog, ttyIn, ttyOut, pending := if files.isEmpty then [none] else files}

def machine (parser : Opts → List String → String → String → Command) (codec : Codecs) : PosixMachine CoreCaps Step UInt32 :=
  ⟨.boot, fun
    | .boot => (boot parser).bind (fun st => pure (.inl st))
    | .next q => (nextFile q).bind (fun st => pure (.inl st))
    | .scan q dir fd rev => (scanRound q dir fd rev).bind (fun st => pure (.inl st))
    | .read q s fd buf => (readRound codec q s fd buf).bind (fun st => pure (.inl st))
    | .write q s r d fd off => (writeRound q s r d fd off).bind (fun st => pure (.inl st))
    | .pump q s src d dst st => (pumpRound q s src d dst st).bind (fun n => pure (.inl n))
    | .halt rc => pure (.inr rc)⟩
end Pig.Files
