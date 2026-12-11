import Dead.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Dead.Driver
open LojitaCtx.Posix LojitaCtx.Io
open Dead.Types

def hFs : Cap.fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hIo : Cap.fdIoCap ∈ CoreCaps := .head _
def hEnv : Cap.envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD "�"

def nameOf (p : String) : String :=
  ((p.splitOn "/").reverse.find? fun c => c != "" && c != ".").getD ""
def hiddenPath (p : String) : Bool :=
  let n := nameOf p
  n != ".." && n.startsWith "."
def childPath (p child : String) : String :=
  (if p.endsWith "/" then p else p ++ "/") ++ child

def errnoName : Errno → String
  | .ENOENT => "No such file or directory"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | .EINVAL => "Invalid argument"
  | .EEXIST => "File exists"
  | .ENOSPC => "No space left on device"
  | .EIO => "Input/output error"
  | .ENXIO => "No such device or address"
  | .EAGAIN => "Resource temporarily unavailable"
  | e => "Unknown error " ++ toString e.code

def errnoText (e : Errno) := errnoName e ++ " (os error " ++ toString e.code ++ ")"

def stat (p : String) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs

abbrev FileId := Nat × Nat

def exclusionIds : List String → FreeSys CoreCaps (List FileId)
  | [] => pure []
  | p :: ps => do
    let s ← stat p
    let ids ← exclusionIds ps
    match s with
    | .ok st => return (st.dev, st.ino) :: ids
    | _ => return ids

def inputs : FreeSys CoreCaps (List String × Bool) := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let args := match ar with | .ok xs => xs.map decode | _ => []
  let nc := match env with
    | .ok pairs => pairs.any (fun (k, _) => k == bytes "NO_COLOR")
    | _ => false
  return (args,nc)

def hTty : Cap.ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def cliColor (fd : Fd) : FreeSys CoreCaps Bool := do
  let en ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let vs := match en with | .ok v => v | _ => []
  let val := fun k => (vs.find? (fun p => p.1 == bytes k)).map fun p => decode p.2
  if (val "NO_COLOR").getD "" != "" then return false
  let force := (val "CLICOLOR_FORCE").getD ""
  if force != "" && force != "0" then return true
  if val "CLICOLOR" == some "0" then return false
  if (val "CLICOLOR").getD "" == "" && val "TERM" == some "dumb" then return false
  let term ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  return match term with | .ok b => b | _ => false

/-- The analysis is pure; all file and terminal interaction occurs in driveStep. -/
structure Reply where
  out : String := ""
  err : String := ""
  modified : Option String := none
  flagged : Bool := false
  editError : Option (String × String) := none
  deriving Inhabited

structure Hooks where
  process : String → String → Reply
  fileError : String → String → String → Reply

abbrev ListState := Option (Fd × List DirEntry)
abbrev InputState := Option (Fd × ReadProgress)
abbrev SaveState := Option (Fd × WriteProgress)

inductive Job where
  | root (path : String)
  | dir (path : String) (depth dev : Nat) (state : ListState)
  | read (path : String) (state : InputState)
  | save (path : String) (data : Bytes) (state : SaveState)
  | output (state : WriteProgress)
  | errorStop (location message : String)
  | quit (code : UInt32)

abbrev DriverState := List Job × Bool

def addOutput (fd : Fd) (s : String) (jobs : List Job) : List Job :=
  if s.isEmpty then jobs else .output (.ready {fd, remaining := bytes s}) :: jobs

def send (r : Reply) (path : String) (rest : List Job) : List Job :=
  let rest := match r.editError with | some (loc,msg) => [Job.errorStop loc msg] | none => rest
  let after := match r.modified with
    | none => rest
    | some s => .save path (bytes s) none :: rest
  addOutput 1 r.out (addOutput 2 r.err after)

def entries (opts : Options) (skip : List FileId) (p : String) (depth dev : Nat)
    (es : List DirEntry) : List Job :=
  es.filterMap fun e =>
    let name := decode e.name
    if (!opts.hidden && name.startsWith ".") || skip.contains (dev,e.ino) then none else
      let path := childPath p name
      match e.kind with
      | .directory => some (.dir path (depth+1) dev none)
      | .regular => if name.length > 4 && name.toLower.endsWith ".nix" then some (.read path none) else none
      | _ => none

def rustKind : Errno → String
  | .EACCES | .EPERM => "PermissionDenied"
  | .ENOENT => "NotFound"
  | .ENOTDIR => "NotADirectory"
  | .EISDIR => "IsADirectory"
  | .EROFS => "ReadOnlyFilesystem"
  | _ => "Uncategorized"

def panicEnd := "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
def panicAt (location s : String) : List Job :=
  [.errorStop location s]

def osDebug (e : Errno) :=
  "Os { code: " ++ toString e.code ++ ", kind: " ++ rustKind e ++ ", message: \"" ++ errnoName e ++ "\" }"

def driveStep (opts : Options) (skip : List FileId) (h : Hooks) :
    DriverState → FreeSys CoreCaps (DriverState ⊕ UInt32)
  | ([], found) => pure (.inr (if found && opts.fail then 1 else 0))
  | (j :: js,found) => do
    let more := fun jobs => Sum.inl (jobs, found)
    let errorJobs := fun action path msg => more (send (h.fileError action path msg) path js)
    match j with
    | .quit n => return .inr n
    | .errorStop loc msg =>
      let sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
      let pid := match sys with | .ok info => toString info.pid | _ => "?"
      return more <| addOutput 2 ("\nthread 'main' (" ++ pid ++ ") panicked at " ++ loc ++ ":\n" ++ msg ++ panicEnd) [.quit 101]
    | .root path =>
      match ← stat path with
      | .ok st =>
        if st.kind == .directory then
          if skip.contains (st.dev,st.ino) || (!opts.hidden && hiddenPath path) then return more js
          else return more (.dir path 0 st.dev none :: js)
        else return more (.read path none :: js)
      | .err e => return errorJobs "stating" path (errnoText e)
      | .wouldBlock _ => return errorJobs "stating" path (errnoText .EAGAIN)
    | .dir path depth dev state =>
      match ← (FsLib.readDir hIo hFs (bytes path)).step state with
      | .inl t => return more (.dir path depth dev t :: js)
      | .inr (.ok es) => return more (entries opts skip path depth dev es ++ js)
      | .inr (.err e) =>
        return more <| panicAt "/rustc/ded5c06cf21d2b93bffd5d884aa6e96934ee4234/library/core/src/ops/function.rs:166:5" <|
          "called `Result::unwrap()` on an `Err` value: Error { depth: " ++ toString depth ++ ", inner: Io { path: Some(" ++ path.quote ++ "), err: " ++ osDebug e ++ " } }"
      | .inr (.wouldBlock _) => return more js
    | .read path state =>
      match ← (FsLib.readFileAll hIo hFs (bytes path)).step state with
      | .inl t => return more (.read path t :: js)
      | .inr (.err e) => return errorJobs "reading" path (errnoText e)
      | .inr (.wouldBlock _) => return errorJobs "reading" path (errnoText .EAGAIN)
      | .inr (.ok bs) =>
        match String.fromUTF8? bs.toByteArray with
        | none => return errorJobs "reading" path "stream did not contain valid UTF-8"
        | some src =>
          let r := h.process path src
          return .inl (send r path js, found || r.flagged)
    | .save path bs state =>
      match ← (FsLib.writeFileTrunc hIo hFs (bytes path) bs).step state with
      | .inl t => return more (.save path bs t :: js)
      | .inr (.err e) => return more <| panicAt "src/main.rs:280:42" ("fs::write: " ++ osDebug e)
      | .inr _ => return more js
    | .output state =>
      match writeStep (Δ := CoreCaps) hIo state with
      | .done _ => return more js
      | .ask op cap k => return more (.output (k (← FreeSys.call op cap)) :: js)

def machine (opts : Options) (ids : List FileId) (h : Hooks) (jobs : List Job) :
    PosixMachine CoreCaps DriverState UInt32 :=
  ⟨(jobs,false), driveStep opts ids h⟩

end Dead.Driver
