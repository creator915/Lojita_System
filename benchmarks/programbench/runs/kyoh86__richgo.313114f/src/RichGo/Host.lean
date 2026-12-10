import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import RichGo.Types
namespace RichGo.Host
open LojitaCtx.Posix LojitaCtx.Io RichGo.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

abbrev Action := FreeSys CoreCaps
abbrev Machine := PosixMachine CoreCaps
abbrev Parser := Config → String → Except String Config

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

def retOr {A : Type} (r : Ret A) (alt : A) : A :=
  match r with | .ok a => a | _ => alt

-- Store the second machine's transition function once, at the point of selection.
def follow {S T A B : Type} (p : Machine S A) (make : A → Machine T B) :
    Machine (S ⊕ ((T → Action (T ⊕ B)) × T)) B :=
  ⟨.inl p.init, fun
    | .inl s => do
      match ← p.step s with
      | .inl s' => return .inl (.inl s')
      | .inr a =>
        let q := make a
        return .inl (.inr (q.step,q.init))
    | .inr (step,t) => do
      match ← step t with
      | .inl t' => return .inl (.inr (step,t'))
      | .inr b => return .inr b⟩

def output (fd : Fd) (bs : Bytes) := writeAll hIo {fd, remaining := bs}

structure Setup where
  args : List Bytes
  env : List (Bytes × Bytes)
  cwd : String
  ttyOut : Bool
  ttyErr : Bool

def setup : Action Setup := do
  let args := retOr (← FreeSys.call (PolyOp.getAttr .args).toSys hEnv) []
  let env := retOr (← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv) []
  let cwd := retOr (← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs) [46]
  let a := retOr (← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty) false
  let b := retOr (← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty) false
  return ⟨args, env, str cwd, a, b⟩

def Setup.var (s : Setup) (name : String) : String :=
  str (((s.env.lookup (bytes name))).getD [])

def cleanPath (p : String) : String := Id.run do
  let abs := p.startsWith "/"
  let mut segs : List String := []
  for x in p.splitOn "/" do
    if !x.isEmpty && x != "." then
      if x == ".." then
        match segs with
        | [] | ".." :: _ => if !abs then segs := x :: segs
        | _ :: xs => segs := xs
      else segs := x :: segs
  let mid := String.intercalate "/" segs.reverse
  return if abs then "/" ++ mid else if mid.isEmpty then "." else mid

def configPaths (s : Setup) : List String :=
  let dirs := if s.var "RICHGO_LOCAL" == "1" then [s.cwd] else
    [s.cwd,s.var "GOPATH",s.var "GOROOT",s.var "HOME"]
  (dirs.filter (!·.isEmpty)).flatMap fun d =>
    [".richstyle", ".richstyle.yaml", ".richstyle.yml"].map fun f => cleanPath (d ++ "/" ++ f)

def pad2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

-- Gregorian calendar, proleptic UTC, for the standard logger's prefix.
def timestamp (ns : Nat) : String :=
  let sec := ns / 1000000000
  let day := sec / 86400 + 719468
  let era := day / 146097
  let doe := day % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (yoe*365 + yoe/4 - yoe/100)
  let mp := (5*doy + 2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  let y := era*400 + yoe + (if m ≤ 2 then 1 else 0)
  toString y ++ "/" ++ pad2 m ++ "/" ++ pad2 d ++ " " ++ pad2 (sec/3600%24) ++ ":" ++
    pad2 (sec/60%60) ++ ":" ++ pad2 (sec%60)

def errText : Errno → String
  | .EISDIR => "is a directory"
  | .ENOTDIR => "not a directory"
  | .ENOENT => "no such file or directory"
  | .EACCES => "permission denied"
  | .EPERM => "operation not permitted"
  | .EPIPE => "broken pipe"
  | .ELOOP => "too many levels of symbolic links"
  | .EMFILE => "too many open files"
  | .ENAMETOOLONG => "file name too long"
  | .EINVAL => "invalid argument"
  | .other 8 => "exec format error"
  | e => "errno " ++ toString e.code

abbrev ReadState := Option (Fd × ReadProgress)

inductive LoadState where
  | nextFile (files : List String) (cfg : Config)
  | reading (name : String) (files : List String) (cfg : Config) (s : ReadState)
  | logging (files : List String) (cfg : Config) (w : WriteProgress)

def logError (files : List String) (cfg : Config) (msg : String) : Action (LoadState ⊕ Config) := do
  let t ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  return .inl (.logging files cfg (.ready { fd := 2, remaining := bytes (timestamp (retOr t 0) ++ " " ++ msg ++ "\n") }))

def loadConfig (parse : Parser) (files : List String) : Machine LoadState Config :=
  ⟨.nextFile files {}, fun
    | .nextFile [] cfg => pure (.inr cfg)
    | .nextFile (p::ps) cfg => pure (.inl (.reading p ps cfg none))
    | .logging ps cfg w =>
      match writeStep hIo w with
      | .done _ => pure (.inl (.nextFile ps cfg))
      | .ask op h next => .step op h fun r => pure (.inl (.logging ps cfg (next r)))
    | .reading p ps cfg s => do
      let next := .inl (.nextFile ps cfg)
      match ← (FsLib.readFileAll hIo hFs (bytes p)).step s with
      | .inl s' => return .inl (.reading p ps cfg s')
      | .inr (.ok data) =>
        match parse {cfg with removals := []} (str data) with
        | .ok cfg' => return .inl (.nextFile ps {cfg' with removals := cfg.removals ++ cfg'.removals})
        | .error msg => logError ps cfg ("error unmarshaling yaml from " ++ p ++ " :  " ++ msg)
      | .inr (.err .ENOENT) => return next
      | .inr (.err e) => logError ps cfg ("error reading from " ++ p ++ " :  " ++
          (if e == .EISDIR then "read " else "open ") ++ p ++ ": " ++ errText e)
      | .inr (.wouldBlock _) => return next⟩

end RichGo.Host
