import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Style.Types
namespace Style.Host

open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Style.Types

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def procCap : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def utf8 (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""
def cvt {α : Type} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

structure Invocation where
  bin : String
  argv : List String
  home : String
  search : List String
  tmp : String

def childPath (base name : String) : String :=
  if base.isEmpty then name else if base.endsWith "/" then base ++ name else base ++ "/" ++ name

def envValue (env : List (Bytes × Bytes)) (key : String) : Option String :=
  ((env.find? (fun e => e.1 == utf8 key)).map Prod.snd).map decode

def invocation : FreeSys CoreCaps Invocation := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
  let b ← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let env := match e with | .ok xs => xs | _ => []
  let argv := match a with | .ok xs => xs.map decode | _ => []
  let bin := match b with
    | .ok bs => ((decode bs).splitOn "/").getLast?.getD "executable"
    | _ => "executable"
  return {
    bin, argv
    home := (envValue env "HOME").getD ""
    tmp := (envValue env "TMPDIR").getD "/tmp"
    search := ((envValue env "PATH").getD "/usr/bin:/bin").splitOn ":" }

def firstExisting : List String → FreeSys CoreCaps (Option String)
  | [] => pure none
  | p :: ps => do
    match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (utf8 p) true))).toSys fsCap with
    | .ok _ => return some p
    | _ => firstExisting ps

def configPath (i : Invocation) (o : Options) : FreeSys CoreCaps (Option String) :=
  match o.toTheme with
  | some s => if !s.isEmpty then pure (some s) else fromConfig
  | none => fromConfig
where
  fromConfig := match o.config with
    | some c => pure (some c)
    | none => firstExisting [childPath i.home ".i3/config", childPath i.home ".config/i3/config"]

def osMessage (e : Errno) : String :=
  let desc := match e with
    | .ENOENT => "No such file or directory"
    | .EPERM => "Operation not permitted"
    | .EACCES => "Permission denied"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EEXIST => "File exists"
    | .EINVAL => "Invalid argument"
    | .ENAMETOOLONG => "File name too long"
    | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system"
    | .EPIPE => "Broken pipe"
    | .ELOOP => "Too many levels of symbolic links"
    | .other 8 => "Exec format error"
    | .EINTR => "Interrupted system call"
    | _ => "I/O error"
  desc ++ " (os error " ++ toString e.code ++ ")"

def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap
  return ()

def findCommand (name : String) (dirs : List String) (denied : Bool := false) :
    FreeSys CoreCaps (Except Errno String) :=
  match dirs with
  | [] => pure (.error (if denied then .EACCES else .ENOENT))
  | d :: more => do
    let f := childPath d name
    let x ← FreeSys.call (PolyOp.getAttr (.access none (utf8 f) 1 false)).toSys fsCap
    match x with
    | .ok _ =>
      match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (utf8 f) true))).toSys fsCap with
      | .ok s => if s.kind == .directory then findCommand name more true else return .ok f
      | _ => findCommand name more denied
    | .err .EACCES => findCommand name more true
    | _ => findCommand name more denied

/-- The validator is an argv-based process, not a shell command. A single pipe
    collects diagnostics; all acquired descriptors are closed on each path. -/
def startCommand (dirs : List String) (name : String) (args : List String) :
    FreeSys CoreCaps (Except Errno (Fd × Fd)) := do
  match ← findCommand name dirs with
  | .error e => return .error e
  | .ok path =>
    match cvt (← FreeSys.call (PolyOp.acquire
          (.openFile none (utf8 "/dev/null") {cloexec := true} 0)).toSys fsCap) with
    | .error e => return .error e
    | .ok input =>
      match cvt (← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys ioCap) with
      | .error e => closeFd input; return .error e
      | .ok (rd,wr) =>
        let spec : SpawnSpec := {
          program := utf8 path
          argv := (name :: args).map utf8
          fdMap := [(input,0), (wr,1), (wr,2)] }
        let result := cvt (← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap)
        closeFd wr
        closeFd input
        match result with
        | .ok child => return .ok (child,rd)
        | .error e => closeFd rd; return .error e

structure CmdOutput where
  passed : Bool
  text : String

def command (dirs : List String) (name : String) (args : List String) :=
  (PosixMachine.ofFree (startCommand dirs name args)).bind fun
    | .error e => PosixMachine.doneOr (.inl (.error e : Except Errno CmdOutput))
    | .ok (child, rd) => PosixMachine.doneOr <| .inr <|
      (readAll ioCap {fd := rd}).bind fun (res, _) => PosixMachine.ofFree do
        closeFd rd
        let r := cvt (← FreeSys.call (PolyOp.observe (.childReap child false)).toSys procCap)
        closeFd child
        match r, cvt res with
        | .ok (some cr), .ok data => return .ok {passed := cr.status == .exited 0, text := decode data}
        | .error e, _ | _, .error e => return .error e
        | _, _ => return .error .ECHILD

def validate (dirs : List String) (cfg : String) :=
  (command dirs "i3" ["-C","-c",cfg]).map fun r =>
    match r with
    | .ok cr => if cr.passed then none else some (
        "Invalid i3 config: " ++ cfg ++ "\n" ++ cr.text)
    | .error e => some ("Could not validate config with `i3 -C -c " ++ cfg ++
        "` (is i3 in the PATH?) " ++ osMessage e ++ "\n")

def readText (path : String) :=
  (FsLib.readFileAll ioCap fsCap (utf8 path)).map fun r =>
    match cvt r with
    | .ok bs => match String.fromUTF8? bs.toByteArray with
      | some s => Except.ok s
      | none => Except.error "stream did not contain valid UTF-8"
    | .error e => Except.error (osMessage e)

def writeText (path value : String) :=
  (FsLib.writeFileTrunc ioCap fsCap (utf8 path) (utf8 value)).map cvt

def errorResponse (s : String) : Response :=
  {stderr := if s.endsWith "\n" then s else s ++ "\n", code := 1}

def respond (r : Response) :=
  (writeAll ioCap {fd := 1, remaining := utf8 r.stdout}).bind fun (a, _) =>
  (writeAll ioCap {fd := 2, remaining := utf8 r.stderr}).map fun (b, _) =>
    match a, b with
    | .ok _, .ok _ => r.code
    | _, _ => 1

end Style.Host
