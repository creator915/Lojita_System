import Rhit.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Rhit.Load
open Rhit.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

structure Runtime where
  args : List String
  tty : Bool
  width : Nat
  noColor : Bool
  colorErrors : Bool

def context : FreeSys CoreCaps Runtime := do
  let argRes ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let en ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tt ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let ws ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let env := match en with | .ok pairs => pairs | _ => []
  let lookup := fun k => str ((env.lookup (b k)).getD [])
  let noColor := !(lookup "NO_COLOR").isEmpty
  let tty := match tt with | .ok v => v | _ => false
  return {
    args := match argRes with | .ok args => args.map str | _ => []
    tty := match tt with | .ok v => v | _ => false
    width := match ws with | .ok v => if v.cols == 0 then 50 else v.cols | _ => 50
    noColor
    colorErrors := !noColor && ((!(lookup "CLICOLOR_FORCE").isEmpty && lookup "CLICOLOR_FORCE" != "0") ||
      (tty && lookup "TERM" != "dumb" && lookup "CLICOLOR" != "0"))
  }

def defaultPath : String := "/var/log/nginx"

def pathNotFound (path : String) : String :=
  (if path == defaultPath then
    "No nginx log found at default location, do you have nginx set up?\nIf necessary, provide the path to the log file(s) as argument.\nMore information with 'rhit --help'.\n"
   else "") ++ "Error: PathNotFound(" ++ rustQuote path ++ ")\n"

def osError (e : Errno) : String :=
  let (kind, msg) : String × String := match e with
    | .EACCES | .EPERM => ("PermissionDenied", "Permission denied")
    | .ENOENT => ("NotFound", "No such file or directory")
    | .EISDIR => ("IsADirectory", "Is a directory")
    | .ENOTDIR => ("NotADirectory", "Not a directory")
    | .ELOOP => ("FilesystemLoop", "Too many levels of symbolic links")
    | _ => ("Uncategorized", "Input/output error")
  "Error: Io(Os { code: " ++ toString e.code ++ ", kind: " ++ kind ++ ", message: " ++ rustQuote msg ++ " })\n"

def roots (c : Config) := if c.files.isEmpty then [defaultPath] else c.files

def joinPath (base child : String) :=
  base ++ (if base.endsWith "/" then "" else "/") ++ child

abbrev Pending := List (String × Bool)

inductive Walk where
  | next (todo : Pending) (foundRev : List String)
  | dir (path : String) (todo : Pending) (foundRev : List String) (ds : Option (Fd × List DirEntry))

def collectPaths (c : Config) : PosixMachine CoreCaps Walk (Except String (List String)) where
  init := .next ((roots c).map fun p => (p,true)) []
  step := fun
    | .next [] acc => pure (.inr (.ok acc.reverse))
    | .next ((p,explicit) :: todo) acc => do
      match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) true))).toSys hFs with
      | .ok st =>
        if st.kind == .directory then return .inl (.dir p todo acc none)
        let nm := ((p.splitOn "/").filter (!·.isEmpty)).getLast?.getD ""
        if explicit || c.noNameCheck || nm.contains "access.log" then return .inl (.next todo (p::acc))
        else return .inl (.next todo acc)
      | _ => return .inr (.error (pathNotFound p))
    | .dir p todo acc ds => do
      match ← (FsLib.readDir hIo hFs (b p)).step ds with
      | .inl ds' => return .inl (.dir p todo acc ds')
      | .inr (.ok es) =>
        let entries := es.map fun e => (joinPath p (str e.name), false)
        return .inl (.next (entries ++ todo) acc)
      | .inr (.err e) => return .inr (.error (osError e))
      | .inr _ => return .inr (.error (osError .EAGAIN))

structure Batch where
  firstDate : Nat
  hits : List Hit
  readError : Option String := none
  deriving Inhabited

def invalidUtf8 := "Error: Io(Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" })\n"
def noLogs := "Error: NoLogFileFound\n"

def dateKey (h : Hit) := h.year * 10000 + h.month * 100 + h.day

private def decodeLines (parse : String → Option Hit) (ls : List Bytes) : Except String (Option Batch) := do
  let mut tested := 0
  let mut found : Option Nat := none
  let mut rev : List Hit := []
  let mut err? : Option String := none
  for bs in ls do
    if found.isNone && tested == 3 then return none
    let some line := String.fromUTF8? bs.toByteArray | do
      if found.isNone then throw invalidUtf8
      err? := some invalidUtf8
      break
    tested := tested + 1
    if let some h := parse line then
      if found.isNone then found := some (dateKey h)
      rev := h :: rev
  return found.map (fun d => ⟨d,rev.reverse,err?⟩)

def decodeFile (decompress : Bytes → Except String (Bytes × Option String)) (parse : String → Option Hit)
    (p : String) (payload : ByteArray) : Except String (Option Batch) := do
  let name := (p.splitOn "/").getLast?.getD ""
  let (bs,lateError) ← if name != ".gz" && name.endsWith ".gz" then decompress payload.data.toList else pure (payload.data.toList,none)
  let lines := (({} : Framing).chunk bs).lines
  let batch ← decodeLines parse lines
  match batch,lateError with
  | some b,some e => return some {b with readError := b.readError.orElse (fun _ => some e)}
  | none,some e => if lines.length < 3 then throw e else return none
  | _,_ => return batch

def readPacked (p : String) :=
  FsLib.withFd (Δ := CoreCaps) hIo
    (FreeSys.call (PolyOp.acquire (.openFile none (b p) {cloexec := true} 0)).toSys hFs)
    (fun fd => { init := ByteArray.empty
                 step := fun acc => do
                   match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
                   | .ok (bs : ByteArray) =>
                     if bs.isEmpty then return .inr (.ok acc) else return .inl (acc ++ bs)
                   | .err .EINTR => return .inl acc
                   | .err e => return .inr (.err e)
                   | .wouldBlock w => return .inr (.wouldBlock w) })

structure LoadState where
  todo : List String
  rev : List Batch
  reader : Option (Fd × ByteArray)

def collectLogs (paths : List String) (decompress : Bytes → Except String (Bytes × Option String))
    (parse : String → Option Hit) : PosixMachine CoreCaps LoadState (Except String (List Batch)) where
  init := ⟨paths,[],none⟩
  step := fun s => do
    match s.todo with
    | [] =>
      if s.rev.isEmpty then return .inr (.error noLogs)
      return .inr (.ok (s.rev.reverse.mergeSort fun a b => a.firstDate ≤ b.firstDate))
    | p::ps =>
      match ← (readPacked p).step s.reader with
      | .inl rs => return .inl {s with reader := rs}
      | .inr (.err e) => return .inr (.error (osError e))
      | .inr (.wouldBlock _) => return .inr (.error (osError .EAGAIN))
      | .inr (.ok bs) =>
        match decodeFile decompress parse p bs with
        | .error msg => return .inr (.error msg)
        | .ok none => return .inl ⟨ps,s.rev,none⟩
        | .ok (some batch) => return .inl ⟨ps,batch::s.rev,none⟩

end Rhit.Load
