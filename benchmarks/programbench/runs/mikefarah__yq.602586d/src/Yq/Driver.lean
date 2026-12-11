import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Yq.Types
namespace Yq.Driver
open LojitaCtx.Posix LojitaCtx.Io Yq.Types

inductive Source where
  | standard | file (path : String) | info (path : String)
  deriving BEq, Inhabited

inductive Problem where
  | demand (src : Source)
  | fail (msg : String)

abbrev Calc := Except Problem
abbrev ReadBack := Except String String

structure Inputs where
  args : List String
  env : Settings
  ttyIn : Bool
  ttyOut : Bool
  timeNs : Nat := 0
  reads : List (Source × ReadBack) := []
  deriving Inhabited

structure Sink where
  path : String
  data : String
  dirs : Bool := false
  deriving Inhabited

structure Output where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  saves : List Sink := []
  deriving Inhabited

def getRead (w : Inputs) (src : Source) : Calc ReadBack :=
  match w.reads.find? (fun (s,_) => s == src) with
  | none => .error (.demand src)
  | some (_,r) => .ok r
def fetch (w : Inputs) (src : Source) : Calc String := do
  match ← getRead w src with
  | .ok s => return s
  | .error msg => throw (.fail msg)
def errorOut (msg : String) : Output := {code := 1, err := "Error: " ++ msg ++ "\n"}

def b (s : String) : Bytes := s.toUTF8.data.toList
def st (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def errText : Errno → String
  | .ENOENT => "no such file or directory" | .EISDIR => "is a directory"
  | .EACCES | .EPERM => "permission denied" | .ELOOP => "too many levels of symbolic links"
  | .ENOTDIR => "not a directory" | .EROFS => "read-only file system"
  | .ENOSPC => "no space left on device" | .EPIPE => "broken pipe"
  | .ENAMETOOLONG => "file name too long" | _ => "input/output error"

def readResult (path : String) : Ret Bytes → ReadBack
  | .ok bytes =>
    match String.fromUTF8? bytes.toByteArray with
    | some s => .ok s
    | none => .error ("bad file '" ++ path ++ "': yaml: invalid leading UTF-8 octet")
  | .err e => .error ((if e == .EISDIR then "read " else "open ") ++ path ++ ": " ++ errText e)
  | .wouldBlock _ => .error ("read " ++ path ++ ": resource temporarily unavailable")

inductive RunState where
  | start
  | decide (w : Inputs)
  | stdin (w : Inputs) (progress : ReadProgress)
  | file (w : Inputs) (p : String) (progress : Option (Fd × ReadProgress))
  | drain (o : Output) (pending : List Sink)
  | save (o : Output) (item : Sink) (rest : List Sink) (progress : Option (Fd × WriteProgress))
  | stdout (o : Output) (progress : WriteProgress)
  | stderr (code : UInt32) (progress : WriteProgress)

def initial : FreeSys CoreCaps Inputs := do
  let tm ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let en ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let i ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  let o ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  return {
    timeNs := match tm with | .ok ns => ns | _ => 0
    args := match ar with | .ok as => as.map st | _ => []
    env := match en with | .ok kv => kv.map fun (k,v) => (st k,st v) | _ => []
    ttyIn := match i with | .ok x => x | _ => false
    ttyOut := match o with | .ok x => x | _ => false
  }

def stdoutSt (o : Output) : RunState :=
  .stdout o (writeAll hIo {fd := 1, remaining := b o.out}).init
def stderrSt (o : Output) : RunState :=
  .stderr o.code (writeAll hIo {fd := 2, remaining := b o.err}).init

def machine (plan : Inputs → Calc Output) : PosixMachine CoreCaps RunState UInt32 :=
  { init := .start
    step := fun
      | .start => do return .inl (.decide (← initial))
      | .decide w => do
        match plan w with
        | .ok o => return .inl (.drain o o.saves)
        | .error (.fail msg) => return .inl (stderrSt (errorOut msg))
        | .error (.demand .standard) => return .inl (.stdin w (readAll hIo {fd := 0}).init)
        | .error (.demand (.file p)) => return .inl (.file w p none)
        | .error (.demand (.info p)) =>
          let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) true))).toSys hFs
          let k : ReadBack := match r with
            | .ok s => .ok (if s.kind == .directory then "directory" else "file")
            | .err e => .error (errText e)
            | _ => .error "stat failed"
          return .inl (.decide {w with reads := (.info p,k) :: w.reads})
      | .stdin w s => do
        match ← (readAll hIo {fd := 0}).step s with
        | .inl t => return .inl (.stdin w t)
        | .inr (r,_) => return .inl (.decide {w with reads := (.standard, readResult "-" r) :: w.reads})
      | .file w p s => do
        match ← (FsLib.readFileAll hIo hFs (b p)).step s with
        | .inl t => return .inl (.file w p t)
        | .inr r => return .inl (.decide {w with reads := (.file p, readResult p r) :: w.reads})
      | .drain o [] => pure (.inl (stdoutSt o))
      | .drain o (item::rest) => do
        if item.dirs then
          let (dir,_) := FsLib.parentAndName (b item.path)
          let _ ← (FsLib.mkdirP hFs dir).step ()
        return .inl (.save o item rest none)
      | .save o item rest s => do
        match ← (FsLib.writeFileTrunc hIo hFs (b item.path) (b item.data)).step s with
        | .inl t => return .inl (.save o item rest t)
        | .inr (.ok _) => return .inl (.drain o rest)
        | .inr (.err e) => return .inl (stderrSt (errorOut ("open " ++ item.path ++ ": " ++ errText e)))
        | _ => return .inl (stderrSt (errorOut ("write " ++ item.path ++ ": write failed")))
      | .stdout o s => do
        match ← (writeAll hIo {fd := 1, remaining := []}).step s with
        | .inl t => return .inl (.stdout o t)
        | .inr (.ok _,_) => return .inl (stderrSt o)
        | _ => return .inr 1
      | .stderr code s => do
        match ← (writeAll hIo {fd := 2, remaining := []}).step s with
        | .inl t => return .inl (.stderr code t)
        | .inr _ => return .inr code }

end Yq.Driver
