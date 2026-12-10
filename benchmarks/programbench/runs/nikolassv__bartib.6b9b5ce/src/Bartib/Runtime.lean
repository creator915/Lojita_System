import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Bartib.Types
import Bartib.Zone
namespace Bartib.Runtime
open LojitaCtx.Posix LojitaCtx.Io Bartib.Types

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
private def defaults {α : Type} (res : Ret α) (otherwise : α) : α :=
  match res with | .ok v => v | _ => otherwise

private abbrev Env := List (Bytes × Bytes)
private def envOpt (env : Env) (k : String) : Option String :=
  (env.find? (fun p => p.1 == bytes k)).map fun p => str p.2

private def errnoText (e : Errno) : String :=
  let msg := match e with
  | .EPERM => "Operation not permitted"
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .EINTR => "Interrupted system call"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EXDEV => "Invalid cross-device link"
  | .EEXIST => "File exists"
  | .ENOSPC => "No space left on device"
  | .EROFS => "Read-only file system"
  | .ENXIO => "No such device or address"
  | .EINVAL => "Invalid argument"
  | .ELOOP => "Too many levels of symbolic links"
  | .EMFILE => "Too many open files"
  | .ENAMETOOLONG => "File name too long"
  | .EPIPE => "Broken pipe"
  | .other 8 => "Exec format error"
  | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

private def fileError (write : Bool) (path : String) (e : Errno) : String :=
  "Error: Could not " ++ (if write then "write to" else "read from") ++
  " file: " ++ path ++ "\n\nCaused by:\n    " ++ errnoText e ++ "\n"

private def programCandidates (env : Env) (name : String) : List String :=
  if name == "" then []
  else if name.contains '/' then [name] else
    let path := (envOpt env "PATH").getD "/bin:/usr/bin"
    (path.splitOn ":").map fun dir => if dir.isEmpty then name else dir ++ "/" ++ name

private def findProgram (paths : List String) (lastErr : Errno) :
    FreeSys CoreCaps (Except Errno Bytes) :=
  match paths with
  | [] => pure (.error lastErr)
  | p :: ps => do
    let b := bytes p
    let r ← FreeSys.call (PolyOp.getAttr (.access none b 1 false)).toSys hFs
    match r with
    | .ok () =>
      let s ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none b true))).toSys hFs
      match s with
      | .ok st =>
        if st.kind == .directory then findProgram ps .EACCES
        else return .ok b
      | .err e => findProgram ps e
      | .wouldBlock _ => findProgram ps lastErr
    | .err e => findProgram ps (if e == .ENOENT || e == .ENOTDIR then lastErr else e)
    | .wouldBlock _ => findProgram ps lastErr

private def runEditor (env : Env) (cmd : Cmd) (path : String) : FreeSys CoreCaps Result := do
  let some name := (cmd.opt "editor").orElse (fun _ => envOpt env "EDITOR") |
    return failure "Error: editor command is missing\n"
  let target ← findProgram (programCandidates env name) .ENOENT
  let .ok exe := target | return failure ("Error: " ++ errnoText (match target with | .error e => e | _ => .ENOENT) ++ "\n")
  let spec : SpawnSpec := {
    program := exe, argv := [bytes name, bytes path],
    fdMap := [(0,0),(1,1),(2,2)], newProcessGroup := false }
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  match child with
  | .ok pidfd =>
    let r ← FreeSys.call (PolyOp.observe (.childReap pidfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd pidfd)).toSys hIo
    match r with
    | .err e => return failure ("Error: " ++ errnoText e ++ "\n")
    | _ => return success ""
  | .err e => return failure ("Error: " ++ errnoText e ++ "\n")
  | _ => return failure ("Error: " ++ errnoText .EAGAIN ++ "\n")

private def readZone (path : Bytes) : FreeSys CoreCaps ByteArray := do
  let info ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys hFs
  let .ok st := info | return ByteArray.empty
  if st.kind != .regular || st.size > 1048576 then return ByteArray.empty
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys hFs |
    return ByteArray.empty
  let r ← FreeSys.call (PolyOp.observe (.stream fd st.size none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return defaults r ByteArray.empty

private def localNanos (env : Env) : FreeSys CoreCaps Int := do
  let now : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let ns := Int.ofNat (defaults now 0)
  let epoch := ns / 1000000000
  let tzName := (envOpt env "TZ").map (fun s => (s.dropPrefix ":").toString)
  if tzName == some "" then return ns
  let zpath := match tzName with
    | none => "/etc/localtime"
    | some name => if name.startsWith "/" then name else ((envOpt env "TZDIR").getD "/usr/share/zoneinfo") ++ "/" ++ name
  let zone ← readZone (bytes zpath)
  let off := (Bartib.Zone.offset zone epoch).getD (Bartib.Zone.fixedOffset (tzName.getD ""))
  return ns + off * 1000000000

abbrev CliParser := String → List String → Option String → Option String → Except Result Cmd
abbrev Dispatcher := Cmd → Log → Stamp → Result

structure Job where
  cmd : Cmd
  path : String
  now : Stamp
  notes : String

private def prepare (parseCli : CliParser) : FreeSys CoreCaps (Result ⊕ Job) := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let er ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := defaults er []
  let args := (defaults ar []).map str
  let arg0 ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let binName := (((str (defaults arg0 (bytes "executable"))).splitOn "/").getLast?).getD "executable"
  match parseCli binName args (envOpt env "BARTIB_FILE") (envOpt env "EDITOR") with
  | .error r => return .inl r
  | .ok cmd =>
    let some path := cmd.file | return .inl (failure
      "Error: Please specify a file with your activity log either as -f option or as BARTIB_FILE environment variable\n")
    if cmd.name == "edit" then return .inl (← runEditor env cmd path)
    let ns ← localNanos env
    let s := ns / 1000000000
    let c := { cmd with opts := ("_second",toString (s%60)) :: ("_subsecond",toString (ns % 1000000000)) :: cmd.opts }
    return .inr ⟨c,path,s/60,""⟩

private def readableText (bs : Bytes) : String :=
  match String.fromUTF8? bs.toByteArray with
  | some s => s
  | none =>
    let rec validPrefix (acc : String) : List Bytes → String
      | [] => acc
      | row :: more =>
        match String.fromUTF8? row.toByteArray with
        | none => acc
        | some line => validPrefix (acc ++ line ++ "\n") more
    validPrefix "" (bs.splitOn 10)

private def precisionWarning :=
  "WARNING: Bartib log encountered timestamps with minute precision.\nThis version of Bartib has been compiled with second precision\n"

private def runLog (parseLog : String → Log) (run : Dispatcher) (job : Job) (input : Ret Bytes) : Result := Id.run do
  let read? := match input with
    | .ok b => Except.ok b
    | .err .EISDIR => .ok []
    | .err e => if job.cmd.name == "start" then .ok [] else .error e
    | .wouldBlock _ => .error .EAGAIN
  match read? with
  | .ok b =>
    let log := parseLog (readableText b)
    let r := run job.cmd log job.now
    return {r with out := (r.out.dropPrefix job.notes).toString, err := String.join (List.replicate log.precisionWarnings precisionWarning) ++ r.err}
  | .error e => return failure (fileError false job.path e)

inductive Phase where
  | init
  | preamble (job : Job) (w : WriteProgress)
  | load (job : Job) (reader : Option (Fd × ReadProgress))
  | stdout (res : Result) (path : String) (w : WriteProgress)
  | stderr (res : Result) (path : String) (w : WriteProgress)
  | save (path : String) (data : Bytes) (code : UInt32) (st : Option (Fd × WriteProgress))

private def sendOut (res : Result) (path : String) : Phase :=
  .stdout res path (.ready ⟨1, bytes res.out, 0⟩)

private def sendErr (res : Result) (path : String) : Phase :=
  .stderr res path (.ready ⟨2, bytes res.err, 0⟩)

def machine (parseCli : CliParser) (parseLog : String → Log) (run : Dispatcher)
    (argNotes : Cmd → Stamp → String := fun _ _ => "")
    (earlyError : Cmd → Option (Nat → String) := fun _ => none) :
    PosixMachine CoreCaps Phase UInt32 :=
  ⟨.init, fun phase => do
    match phase with
    | .init =>
      match ← prepare parseCli with
      | .inl r => return .inl (sendOut r "")
      | .inr job =>
        let n := argNotes job.cmd job.now
        if let some diagnostic := earlyError job.cmd then
          let sr : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
          return .inl (sendOut {out := n, err := diagnostic (defaults sr {}).pid, code := 101} "")
        if n.isEmpty then return .inl (.load job none)
        return .inl (.preamble {job with notes := n} (.ready ⟨1, bytes n, 0⟩))
    | .preamble job w =>
      match ← (writeAll hIo ⟨1,[],0⟩).step w with
      | .inl w' => return .inl (.preamble job w')
      | .inr _ => return .inl (.load job none)
    | .load job st =>
      match ← (FsLib.readFileAll hIo hFs (bytes job.path)).step st with
      | .inl st' => return .inl (.load job st')
      | .inr raw => return .inl (sendOut (runLog parseLog run job raw) job.path)
    | .stdout res path w =>
      match ← (writeAll hIo ⟨1,[],0⟩).step w with
      | .inl w' => return .inl (.stdout res path w')
      | .inr _ => return .inl (sendErr res path)
    | .stderr res path w =>
      match ← (writeAll hIo ⟨2,[],0⟩).step w with
      | .inl w' => return .inl (.stderr res path w')
      | .inr _ => match res.write? with
        | some newText => return .inl (.save path (bytes newText) res.code none)
        | none => return .inr res.code
    | .save path data code st =>
      match ← (FsLib.writeFileTrunc hIo hFs (bytes path) data).step st with
      | .inl st' => return .inl (.save path data code st')
      | .inr (.ok ()) => return .inr code
      | .inr (.err e) => return .inl (sendErr (failure (fileError true path e)) path)
      | .inr (.wouldBlock _) => return .inl (sendErr (failure (fileError true path .EAGAIN)) path)⟩

end Bartib.Runtime
