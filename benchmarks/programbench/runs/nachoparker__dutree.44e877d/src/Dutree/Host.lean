import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Dutree.Host
open LojitaCtx.Posix

def fs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def fdIo : .fdIoCap ∈ CoreCaps := .head _
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def tty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD "�"

def stat (path : Bytes) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none path follow))).toSys fs

def readLink (path : Bytes) : FreeSys CoreCaps (Ret Bytes) :=
  FreeSys.call (PolyOp.getAttr (.readlink none path)).toSys fs

def closeFd (fd : Fd) := FreeSys.call (PolyOp.release (.fd fd)).toSys fdIo

def existsPath (path : Bytes) : FreeSys CoreCaps Bool := do
  match ← stat path true with
  | .ok _ => return true
  | _ => return false

def firstMissing : List String → FreeSys CoreCaps (Option String)
  | [] => pure none
  | p :: ps => do
    if ← existsPath (bytes p) then firstMissing ps else return some p

structure Context where
  argv0 : String
  args : List String
  cwd : String
  lsColors : String
  width : Nat
  pid : Nat

def context : FreeSys CoreCaps Context := do
  let a0 ← FreeSys.call (PolyOp.getAttr .argv0).toSys envCap
  let av ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys fs
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let sz ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys tty
  let proc ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys envCap
  return {
    argv0 := match a0 with | .ok s => decode s | _ => "dutree"
    args := match av with | .ok ss => ss.map decode | _ => []
    cwd := match wd with | .ok p => decode p | _ => "."
    lsColors := match ev with
      | .ok es => ((es.find? fun e => e.1 == bytes "LS_COLORS").map (fun e => decode e.2)).getD ""
      | _ => ""
    width := match sz with | .ok w => if w.cols == 0 then 80 else w.cols | _ => 80
    pid := match proc with | .ok s => s.pid | _ => 0
  }

end Dutree.Host
