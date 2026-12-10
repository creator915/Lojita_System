import Tmd.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Tmd.Runtime
open Tmd.Types LojitaCtx.Posix LojitaCtx.Io

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string? (bs : Bytes) := String.fromUTF8? bs.toByteArray
def string (bs : Bytes) := (string? bs).getD ""

abbrev Env := List (String × String)
structure Invocation where
  args : List String
  env : Env
  prog : String
  stdoutTty : Bool
  stderrTty : Bool

def invocation : FreeSys CoreCaps Invocation := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let p ← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap
  let args := match a with | .ok bs => bs.map string | _ => []
  let env := match e with | .ok xs => xs.map (fun (k,v) => (string k,string v)) | _ => []
  let name := match p with | .ok bs => string bs | _ => "executable"
  let ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
  let so ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys ttyCap
  let se ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys ttyCap
  return {args,env,prog := name,stdoutTty := (match so with | .ok v => v | _ => false),stderrTty := (match se with | .ok v => v | _ => false)}

def getEnv (env : Env) (k : String) : String := (env.lookup k).getD ""

def dispatch {S T A : Type} (branch : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A) :
    PosixMachine CoreCaps (S ⊕ T) A := match branch with
  | .inl m => ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun | .inl s' => pure (.inl (.inl s')) | .inr a => pure (.inr a)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr s => (m.step s).bind fun | .inl s' => pure (.inl (.inr s')) | .inr a => pure (.inr a)
    | .inl _ => pure (.inl (.inr m.init))⟩

def emit (o : Out) :=
  (writeAll ioCap {fd := 1, remaining := bytes o.stdout}).andThen
  ((writeAll ioCap {fd := 2, remaining := bytes o.stderr}).map (fun _ => o.code))

def say (s : String) := writeAll ioCap {fd := 1, remaining := bytes s}

def diag (e : Errno) : String :=
  let desc := match e with
    | .ENOENT => "No such file or directory" | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory" | .EACCES => "Permission denied"
    | .ENAMETOOLONG => "File name too long" | .ELOOP => "Too many levels of symbolic links"
    | .EINTR => "Interrupted system call" | .EPERM => "Operation not permitted"
    | .EBADF => "Bad file descriptor" | .ENXIO => "No such device or address"
    | .EIO => "Input/output error" | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system" | _ => "I/O error"
  desc ++ " (os error "++toString e.code++")"

def normalize (s : String) : String :=
  if s.trimAsciiStart.startsWith "#" || s.contains "\n#" then s else "# Input\n\n"++s

structure Input where
  src : String
  original : String := ""
  file : Option String := none
  dir : Option String := none
  paths : List String := []

def ioError (msg : String) : Out := {stderr := "Error reading input: "++msg++"\n",code := 1}

def unpack (path : Option String) (r : Ret Bytes) : Except Out Input := do
  match r with
  | .ok bs =>
    if bs.isEmpty && path.isNone then throw (ioError "Empty input provided")
    let some s := string? bs | throw (ioError "I/O error: stream did not contain valid UTF-8")
    return {src := normalize s, original := s, file := path}
  | .err e => throw (ioError ("I/O error: "++diag e))
  | .wouldBlock _ => throw (ioError "I/O error: Resource temporarily unavailable (os error 11)")

def fromStdin := (readAll ioCap {fd := 0}).map (fun (r,_) => unpack none r)

def isMd (s : String) : Bool :=
  (s.endsWith ".md" && s != ".md") || (s.endsWith ".markdown" && s != ".markdown")

def joinPath (dir file : String) :=
  if dir.isEmpty then file else if dir.endsWith "/" then dir++file else dir++"/"++file

def dirContents (dir : String) := FsLib.readDir ioCap fsCap (bytes dir)

def noFiles : String := "No markdown files found in current directory.\n\nUsage: treemd [OPTIONS] <FILE>\n       treemd [OPTIONS] -\n       treemd [OPTIONS] .           # Open file picker\n       tree | treemd [OPTIONS]\n\nTip: Navigate to a directory with .md files, or specify a file path.\n\nFor shell completion setup, use:\n  treemd --setup-completions\n"

def fromDir (dir : String) (implicitDir : Bool) :=
  (dirContents dir).map fun r =>
    let names : List String := match r with
      | .ok es => es.filterMap (fun e =>
          let s := string e.name
          if e.kind != .directory && isMd s then some (joinPath dir s) else none)
      | _ => []
    if implicitDir && names.isEmpty then Except.error ({stderr := noFiles} : Out)
    else Except.ok ({src := "# Select a file\n\nPress Enter to select a markdown file.", dir := some dir, paths := names.mergeSort (· ≤ ·)} : Input)

def resolve (o : Opts) :=
  let path := o.files.head?.getD "."
  let classify : FreeSys CoreCaps Nat := do
    if o.files.isEmpty then
      let st ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys ioCap
      if let .ok s := st then
        if s.kind == .fifo then return 0
      return 1
    else if path == "-" then return 0
    else
      let st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys fsCap
      match st with
      | .ok s => return if s.kind == .directory then 1 else 2
      | _ => return 2
  (PosixMachine.ofFree classify).bind fun k =>
    dispatch (if k == 0 then .inl fromStdin else .inr <| dispatch <|
      if k == 1 then .inl (fromDir path o.files.isEmpty)
      else .inr ((FsLib.readFileAll ioCap fsCap (bytes path)).map (unpack (some path))))

end Tmd.Runtime

