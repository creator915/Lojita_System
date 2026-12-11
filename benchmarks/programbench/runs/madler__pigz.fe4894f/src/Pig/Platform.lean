import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import Pig.Types
namespace Pig.Platform
open LojitaCtx.Posix Pig.Types

abbrev Sys := FreeSys CoreCaps
def fdCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def clockCap : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD (String.ofList (b.map fun c => Char.ofNat c.toNat))
def stat (s : String) (follow := false) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes s) follow))).toSys fsCap
def openRead (s : String) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes s) {cloexec := true} 0)).toSys fsCap
def openWrite (s : String) (overwrite : Bool) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes s)
    {access := .writeOnly, create := true, trunc := overwrite, excl := !overwrite, nofollow := true, cloexec := true} 0o600)).toSys fsCap
def close (fd : Fd) : Sys (Ret Unit) := FreeSys.call (PolyOp.release (.fd fd)).toSys fdCap
def unlink (s : String) : Sys (Ret Unit) :=
  FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes s) false))).toSys fsCap
def readFd (fd len : Nat) : Sys (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd len none)).toSys fdCap
def writeFd (fd : Nat) (b : ByteArray) : Sys (Ret Nat) :=
  FreeSys.call (PolyOp.mutate (.stream fd b none)).toSys fdCap
def writeMsgAux (fd : Nat) (b : ByteArray) (off : Nat) : Nat → Sys Unit
  | 0 => pure ()
  | fuel + 1 => do
    if off >= b.size then return ()
    match ← writeFd fd (b.extract off b.size) with
    | .ok 0 => pure ()
    | .ok n => writeMsgAux fd b (off+n) fuel
    | .err .EINTR => writeMsgAux fd b off fuel
    | _ => pure ()
def msg (fd : Nat) (s : String) := writeMsgAux fd s.toUTF8 0 (s.utf8ByteSize + 3)
def diagnose (cfg : Opts) (s : String) : Sys Unit :=
  if cfg.verbosity > 0 then msg 2 s else pure ()
def now : Sys Nat := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys clockCap | return 0
  return Nat.div ns 1000000000
def terminal (fd : Fd) : Sys Bool := do
  let .ok yes ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys ttyCap | return false
  return yes
def setMetadata (fd : Fd) (path : String) (obs : StatObs) (mtime : Nat) (sync : Bool) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.fd fd) (obs.mode % 0o1000))).toSys (by exact fsCap)
  let _ ← FreeSys.call (PolyOp.setAttr (.utimes none (some (bytes path)) (.ns obs.atimeNs) (.ns mtime) false)).toSys fsCap
  if sync then
    let _ ← FreeSys.call (PolyOp.mutate (.sync fd false)).toSys fsCap
    pure ()
def errorText : Errno → String
  | .ENOENT => "No such file or directory" | .EIO => "Input/output error"
  | .EACCES => "Permission denied" | .EPERM => "Operation not permitted"
  | .EISDIR => "Is a directory" | .ENOTDIR => "Not a directory"
  | .EEXIST => "File exists" | .EROFS => "Read-only file system"
  | .ENAMETOOLONG => "File name too long" | .EPIPE => "Broken pipe"
  | .ENOSPC => "No space left on device" | .ELOOP => "Too many levels of symbolic links"
  | .EINVAL => "Invalid argument" | .EBADF => "Bad file descriptor"
  | e => "Error " ++ toString e.code
structure Settings where
  args : List String
  cmd : Command
  prog : String

def options (parser : Opts → List String → String → String → Command) : Sys Settings := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys envCap | return ⟨[], .stop 1 "" "", "executable"⟩
  let nm ← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap
  let base := match nm with | .ok bs => baseName (string bs) | _ => "executable"
  let prog := if ["pigz","unpigz","pigzcat","gunzip","gzip","zcat"].contains base then base else "executable"
  let cat := prog == "pigzcat" || prog == "zcat"
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys envCap
  let procs := match info with | .ok i => (i : SysInfo).cpuCount | _ => 0
  let initial : Opts := { processes := if procs == 0 then 8 else procs,
                          decompress := cat || prog == "unpigz" || prog == "gunzip", toStdout := cat }
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let entries := match env with | .ok es => es | _ => []
  let lookup := fun (k : String) => (entries.lookup (bytes k)).map string |>.getD ""
  let argv := args.map string
  return ⟨argv, parser initial argv (lookup "GZIP") (lookup "PIGZ"), prog⟩

def named (prog s : String) : String :=
  if prog != "executable" && s.startsWith "executable: " then prog ++ (s.drop 10).toString else s

def stopMsg (prog err : String) : Sys Unit :=
  let s := named prog err
  let marker := prog ++ ": abort: invalid option: -"
  let b := if s.startsWith marker && (s.toUTF8[marker.utf8ByteSize]?).any (· >= 128) then
      (s.toUTF8.extract 0 (marker.utf8ByteSize+1)).push 10
    else s.toUTF8
  writeMsgAux 2 b 0 (b.size+3)

end Pig.Platform
