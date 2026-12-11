import Eth.Types
import Eth.Request
import Eth.Driver
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Eth.Runtime
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Eth.Request Eth.Driver

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def asText (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map fun b => Char.ofNat b.toNat))

def errorText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EMFILE => "Too many open files"
    | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error"
    | .EBADF => "Bad file descriptor"
    | .ENXIO => "No such device or address"
    | .EINVAL => "Invalid argument"
    | _ => "Unknown error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def fileResult : Ret Bytes → Except String Bytes
  | .ok bs => .ok bs
  | .err .EISDIR =>
    let m := errorText .EISDIR
    .error ("Serialization error: " ++ m ++ "\n\nCaused by:\n    " ++ m)
  | .err e => .error (errorText e)
  | .wouldBlock _ => .error "Resource temporarily unavailable (os error 11)"

def ansi (color s : String) : String :=
  let esc := String.singleton (Char.ofNat 27)
  esc ++ "[" ++ color ++ "m" ++ s ++ esc ++ "[0m"

def colorQuoted (s color : String) : String :=
  let endings := ["' which wasn't expected, or isn't valid in this context", "' wasn't recognized",
    "' requires a value but none was supplied", "' requires 2 values, but 1 was provided",
    "' was provided more than once, but cannot be used multiple times"]
  match endings.find? (fun tail => s.endsWith tail) with
  | some tail =>
    match (s.dropEnd tail.length).toString.splitOn "'" with
    | pre :: vs@(_ :: _) => pre ++ "'" ++ ansi color (String.intercalate "'" vs) ++ tail
    | _ => s
  | none =>
    match s.splitOn "'" with
    | a :: b :: c :: cs => a ++ "'" ++ ansi color b ++ "'" ++ String.intercalate "'" (c :: cs)
    | _ => s

def colorLine (helpUsage : Bool) (s : String) : String :=
  if s.startsWith "error:" then
    let m := colorQuoted ((s.drop 6).toString) "33"
    ansi "1;31" "error:" ++ ((m.replace " requires 2 values" (" requires " ++ ansi "33" "2" ++ " values")).replace "but 1 was provided" ("but " ++ ansi "33" "1" ++ " was provided"))
  else if s.startsWith "    <" then "    " ++ ansi "1;31" ((s.drop 4).toString)
  else if s.startsWith "\tDid you mean '--" || s.startsWith "\tDid you mean '" then colorQuoted s "32"
  else if s.startsWith "\tDid you mean --" then
    "\tDid you mean " ++ ansi "32" "--" ++ ansi "32" (((s.drop "\tDid you mean --".length).dropEnd 1).toString) ++ "?"
  else if s.startsWith "If you believe " then s.replace " -- " (" " ++ ansi "32" "--" ++ " ")
  else if s == "For more information try --help" then "For more information try " ++ ansi "32" "--help"
  else if helpUsage && s == "USAGE:" then ansi "33" s
  else s

def colorize (s : String) : String :=
  if s.startsWith "error:" then
    String.intercalate "\n" ((s.splitOn "\n").map (colorLine (s.contains "USAGE:\n\t")))
  else s

def getCLI (parse : List String → Cmd) : FreeSys CoreCaps (Cmd × Bool) := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let args := match ar with | .ok xs => xs.map asText | _ => []
  let cmd := parse args
  match cmd with
  | .emit _ _ err =>
    if err.startsWith "error:" then
      let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty | return (cmd, false)
      let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let dumb := match env with
        | .ok es => es.any (fun (k,v) => k == bytes "TERM" && v == bytes "dumb")
        | _ => false
      return (cmd, !dumb)
    else return (cmd, false)
  | _ => return (cmd, false)

def loadAbi (cmd : Cmd) :=
  PosixMachine.doneOr (Δ := CoreCaps) (A := Except String Bytes) <|
    match cmd.path? with
    | some path => .inr ((FsLib.readFileAll hIo hFs (bytes path)).map fileResult)
    | none => .inl (.ok [])

def display (o : Output) (color : Bool) :=
  let err := if color then colorize o.err else o.err
  (writeAll hIo { fd := 1, remaining := bytes o.out }).andThen
    ((writeAll hIo { fd := 2, remaining := bytes err }).map (fun _ => o.status))

def machine (parse : List String → Cmd) (lib : Library) :=
  (PosixMachine.ofFree (getCLI parse)).bind fun (cmd, color) =>
    ((loadAbi cmd).map (fun abi => run lib cmd abi)).bind fun o => display o color

end Eth.Runtime
