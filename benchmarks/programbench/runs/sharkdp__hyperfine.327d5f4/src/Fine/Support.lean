import Fine.Types
import Fine.Script
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Fine.Support
open Fine.Types Fine.Script LojitaCtx.Posix LojitaCtx.Io

abbrev F := FreeSys CoreCaps
def fdCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD "�"
def args : F (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys envCap with
  | .ok a => return a.map str
  | _ => return []
def environ : F Env := do
  match ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap with
  | .ok a => return a.map (fun (k,v) => (str k,str v))
  | _ => return []
def clock : F Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys clockCap with
  | .ok n => return n
  | _ => return 0
def errText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .EISDIR => "Is a directory"
    | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system"
    | .ENAMETOOLONG => "File name too long"
    | .EPIPE => "Broken pipe"
    | .ELOOP => "Too many levels of symbolic links"
    | .EINVAL => "Invalid argument"
    | _ => "I/O error"
  msg ++ " (os error " ++ toString e.code ++ ")"
def closeFd (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys fdCap
  pure ()
def openOut (path : String) : F (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b path)
    { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o666)).toSys fsCap

def preflightExports : List (String × String) → F (Except String Unit)
  | [] => pure (.ok ())
  | (_,path)::rs => do
    if path != "-" then
      match ← openOut path with
      | .ok fd => closeFd fd
      | .err e => return .error ("Error: Could not create export file '" ++ path ++ "': " ++ errText e ++ "\n")
      | _ => return .error ("Error: Could not create export file '" ++ path ++ "'\n")
    preflightExports rs
def checkInput (path : String) : F (Option String) := do
  if path == "null" then return none
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys fsCap with
  | .ok _ => return none
  | _ => return some ("Error: The file '" ++ path ++ "' specified as '--input' does not exist\n")

-- Chunked output jobs; keep ownership of an export descriptor until its
-- final short write. Terminal/stdout jobs only borrow their descriptor.
inductive Out where
  | failed (msg : String)
  | display (fd : Fd) (text : String)
  | save (path text : String)
  | send (fd : Fd) (ownedFile : Option String) (progress : WriteProgress)

def advance (j : Out) (rest : List Out) : F (Except String (List Out)) := do
  match j with
  | .failed msg => return .error msg
  | .display fd txt =>
    if txt.isEmpty then return .ok rest
    return .ok (.send fd none (.ready {fd, remaining := b txt}) :: rest)
  | .save path txt =>
    match ← FreeSys.call (PolyOp.acquire (.openFile none (b path)
      { access := .writeOnly, cloexec := true } 0)).toSys fsCap with
    | .ok fd => return .ok (.send fd (some path) (.ready {fd, remaining := b txt}) :: rest)
    | .err e => return .error ("Error: " ++ errText e ++ "\n")
    | _ => return .error "Error: Could not write export file\n"
  | .send fd owned progress =>
    match writeStep fdCap progress with
    | .ask op h next =>
      let r ← FreeSys.call op h
      return .ok ((Out.send fd owned (next r)) :: rest)
    | .done (r, _) =>
      if owned.isSome then closeFd fd
      match r with
      | .err e => return .error ("Error: " ++ ((owned.map fun path => "Failed to export results to '" ++ path ++ "': ").getD "") ++ errText e ++ "\n")
      | _ => return .ok rest

def printExit (e : CliExit) : PosixMachine CoreCaps (List Out) UInt32 :=
  { init := [.display 1 e.stdout, .display 2 e.stderr]
    step := fun
      | [] => pure (.inr e.code)
      | j::js => do
        match ← advance j js with
        | .ok todo => return .inl todo
        | .error _ => return .inr 1 }

end Fine.Support
