import FdFind.Types
import FdFind.Flow
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace FdFind.Runtime
open FdFind.Types FdFind.Flow LojitaCtx.Posix LojitaCtx.Io

def argv : FreeSys CoreCaps (List String) := do
  let .ok xs ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return []
  return xs.map str

def stat (path : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) follow))).toSys hFs

def isDirectory (path : String) : FreeSys CoreCaps Bool := do
  let .ok st ← stat path true | return false
  return st.kind == FileKind.directory

def errorText (e : Errno) : String :=
  let msg := match e with
    | .EACCES => "Permission denied" | .EPERM => "Operation not permitted"
    | .ENOENT => "No such file or directory" | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory" | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links" | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error" | .EROFS => "Read-only file system"
    | .EMFILE => "Too many open files" | _ => "I/O error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def setupBase : Option String → FreeSys CoreCaps (Option String)
  | none => pure none
  | some path => do
    if !(← isDirectory path) then
      return some ("[fd error]: The '--base-directory' path '" ++ path ++ "' is not a directory.\n")
    match ← FreeSys.call (PolyOp.setAttr (.chdir (.path (bytes path)))).toSys hFs with
    | .ok _ => return none
    | .err e => return some ("[fd error]: Could not set '" ++ path ++ "' as the current working directory: " ++ errorText e ++ "\n")
    | .wouldBlock _ => return some "[fd error]: Could not change directory\n"

def hostname (env : List (String × String)) : FreeSys CoreCaps String := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/proc/sys/kernel/hostname") {cloexec := true} 0)).toSys hFs
    | return (((env.find? (fun p => p.1 == "HOSTNAME")).map Prod.snd).getD "")
  let s ← FreeSys.call (PolyOp.observe (.stream fd 1024 none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return match s with | .ok bs => (str bs.data.toList).trimAscii.toString | _ => ""

def environment : FreeSys CoreCaps RunEnv := do
  let ed ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tm ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let env := match ed with | .ok xs => xs.map (fun e => (str e.1, str e.2)) | _ => []
  let host ← hostname env
  return {cwd := match wd with | .ok p => str p | _ => "."
          env := env
          hostname := host
          nowNs := match tm with | .ok t => t | _ => 0
          tty := match tty with | .ok b => b | _ => false }

def absoluteFrom (cwd path : String) : String :=
  if path.startsWith "/" then path
  else if path == "." || path.startsWith "./" then
    joinPath cwd (String.intercalate "/" ((path.splitOn "/").dropWhile (fun s => s == "." || s.isEmpty)))
  else joinPath cwd path

def canonicalDir (path : String) : FreeSys CoreCaps String := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {directory := true, cloexec := true} 0)).toSys hFs | return path
  let link ← FreeSys.call (PolyOp.getAttr (.readlink none (bytes ("/proc/self/fd/" ++ Nat.repr fd)))).toSys hFs
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return match link with | .ok bs => str bs | _ => path

structure Root where
  raw : String
  abs : String
  st : StatObs
  deriving Inhabited

structure Roots where
  valid : List Root := []
  warnings : String := ""
  deriving Inhabited

def findRoots (cfg : Config) (rt : RunEnv) : FreeSys CoreCaps Roots := do
  let paths := if cfg.roots.isEmpty then ["."] else cfg.roots
  let mut result : Roots := {}
  for path in paths do
    let inf ← stat path true
    match inf with
    | .ok st =>
      if st.kind == .directory then
        let abs := absoluteFrom rt.cwd path
        let abs ← if cfg.absolute then canonicalDir abs else pure abs
        let raw := if cfg.absolute then abs else path
        result := {result with valid := ⟨raw, abs, st⟩ :: result.valid }
      else
        result := {result with warnings := result.warnings ++ "[fd error]: Search path '" ++ path ++ "' is not a directory.\n"}
    | _ => result := {result with warnings := result.warnings ++ "[fd error]: Search path '" ++ path ++ "' is not a directory.\n"}
  return {result with valid := result.valid.reverse }

def misplacedDirectory (cfg : Config) : FreeSys CoreCaps (Option String) := do
  if cfg.fullPath || !cfg.pattern.contains '/' then return none
  if !(← isDirectory cfg.pattern) then return none
  let p := cfg.pattern
  return some ("[fd error]: The search pattern '" ++ p ++ "' contains a path-separation character ('/') and will not lead to any search results.\n\nIf you want to search for all files inside the '" ++ p ++ "' directory, use a match-all pattern:\n\n  fd . '" ++ p ++ "'\n\nInstead, if you want your pattern to match the full file path, use:\n\n  fd --full-path '" ++ p ++ "'\n")

def emit (fd : Nat) (s : String) :=
  writeAll hIo { fd := fd, remaining := bytes s }

def message (m : Message) :=
  (emit 1 m.out).andThen ((emit 2 m.err).map (fun _ => m.code))

def uiParams (fd : Nat) : FreeSys CoreCaps (Nat × Bool) := do
  let ed ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env : List (String × String) := match ed with
    | .ok xs => xs.map (fun e => (str e.1, str e.2)) | _ => []
  let get := fun (k : String) => ((env.find? (fun e => e.1 == k)).map Prod.snd).getD ""
  let r ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  let tty := match r with | .ok b => b | _ => false
  let sz ← FreeSys.call (PolyOp.getAttr (.ttyWinsize fd)).toSys hTty
  let cols : Nat := match sz with | .ok z => z.cols | _ => 0
  let n := ((get "COLUMNS").toNat?.filter (· != 0)).getD (if cols == 0 then 100 else cols)
  let force := get "CLICOLOR_FORCE"
  let color := (get "NO_COLOR").isEmpty && ((!force.isEmpty && force != "0") ||
               (tty && get "TERM" != "dumb" && get "CLICOLOR" != "0"))
  return (min 100 n, color)

def styledMessage (style : Message → Nat → Bool → Message) (m : Message) :=
  thenM (liftF (uiParams (if m.code == 0 then 1 else 2))) fun (width, colored) =>
    message (style m width colored)

end FdFind.Runtime
