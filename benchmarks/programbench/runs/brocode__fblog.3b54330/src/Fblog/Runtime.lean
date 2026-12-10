import Fblog.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
namespace Fblog.Runtime

open Fblog.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) := s.toUTF8.data.toList
def decode (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""

structure Plan where
  file : String
  config : Option String
  mergeOpts : Opts → Opts

structure Handlers where
  parseArgs : List String → Except (UInt32 × String × String) Plan
  parseConfig : String → Except String Opts
  check : Opts → Option (String × String)
  checkFormats : Opts → Option (String × String)
  prepare : Opts → String → Emission

structure Source where
  fd : Fd
  owned : Bool
  line : String → Emission

structure Batch where
  lines : List Bytes := []
  tailRev : Bytes := []
  eof : Bool := false

inductive Resume where
  | batch (src : Source) (fr : Batch)
  | finish (code : UInt32)

inductive Phase where
  | start
  | configPath (p : Plan) (required : Bool) (paths : List String)
  | configData (p : Plan) (fd : Fd) (acc : ByteArray)
  | input (p : Plan) (settings : Opts)
  | batch (src : Source) (fr : Batch)
  | write (fd : Fd) (data : Bytes) (err : Bytes) (after : Resume)
  | finish (code : UInt32)

def afterState : Resume → Phase
  | .batch src fr => .batch src fr
  | .finish rc => .finish rc

def emit (outS errS : String) (r : Resume) :=
  if !outS.isEmpty then Phase.write 1 (bytes outS) (bytes errS) r
  else if !errS.isEmpty then Phase.write 2 (bytes errS) [] r
  else afterState r

abbrev Round := FreeSys CoreCaps (Sum Phase UInt32)

def panicMsg (pid : Nat) (place msg : String) : String :=
  "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ place ++ ":\n" ++ msg ++
  "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"

def panicRound (whereAt message : String) (before : String := "") : Round := do
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let pid := match info with | .ok i => i.pid | _ => 1
  return .inl (emit "" (before ++ panicMsg pid whereAt message) (.finish 101))

def envStr (env : List (Bytes × Bytes)) (k : String) : Option String :=
  ((env.find? fun (a,_) => a == bytes k).map fun (_,v) => decode v).filter (!·.isEmpty)

def configPaths (env : List (Bytes × Bytes)) : List String :=
  let home := envStr env "HOME"
  let xdg := (envStr env "XDG_CONFIG_HOME").filter (·.startsWith "/")
  let dir := xdg.or (home.map (· ++ "/.config"))
  match dir with
  | none => []
  | some base => [base ++ "/fblog/fblog.toml", base ++ "/fblog.toml"]

def closeFd (fd : Fd) : FreeSys CoreCaps (Ret Unit) :=
  FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

def endSource (s : Source) (rc : UInt32 := 0) : Round := do
  if s.owned then let _ ← closeFd s.fd
  return .inr rc

def openInput (path : String) : FreeSys CoreCaps (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs

def batchStep (s : Source) (b : Batch) : Round := do
  match b.lines with
  | row :: rest =>
    let next := Resume.batch s {b with lines := rest}
    let payload := match row.reverse with
      | 10 :: 13 :: bs => bs.reverse
      | 10 :: bs => bs.reverse
      | _ => row
    match String.fromUTF8? payload.toByteArray with
    | some line =>
      let msg := s.line line
      if let some (loc,why) := msg.fatal then
        if s.owned then let _ ← closeFd s.fd
        let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
        let pid := match info with | .ok i => i.pid | _ => 1
        return .inl (emit msg.out (msg.err ++ panicMsg pid loc why) (.finish 101))
      return .inl (emit msg.out msg.err next)
    | none =>
      let esc := String.singleton (Char.ofNat 27)
      return .inl (emit (esc ++ "[1;31m??? >" ++ esc ++ "[0m Could not read line: stream did not contain valid UTF-8\n") "" next)
  | [] =>
    if b.eof then return ← endSource s
    match ← FreeSys.call (PolyOp.observe (.stream s.fd 32768 none)).toSys hIo with
    | .err .EINTR => return .inl (.batch s b)
    | .ok bs =>
      if bs.isEmpty then
        let lastLine := if b.tailRev.isEmpty then [] else [b.tailRev.reverse]
        return .inl (.batch s ⟨lastLine, [], true⟩)
      let frame := (Framing.mk [] b.tailRev).chunk bs.data.toList
      return .inl (.batch s ⟨frame.completeRev.reverse, frame.tailRev, false⟩)
    | _ => return ← endSource s 1

def step (h : Handlers) : Phase → Round
  | .start => do
    let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match r with | .ok argv => argv.map decode | _ => []
    match h.parseArgs args with
    | .error (rc,out,err) => return .inl (emit out err (.finish rc))
    | .ok p =>
      if let some file := p.config then return .inl (.configPath p true [file])
      let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let paths := match env with | .ok es => configPaths es | _ => []
      return .inl (.configPath p false paths)
  | .configPath p required paths => do
    match paths with
    | [] => if required then return ← panicRound "src/main.rs:35:50" "Could not load config file."
            else return .inl (.input p (p.mergeOpts {}))
    | f :: rest =>
      match ← openInput f with
      | .ok fd => return .inl (.configData p fd ByteArray.empty)
      | .err .EINTR => return .inl (.configPath p required paths)
      | _ => return .inl (.configPath p required rest)
  | .configData p fd acc => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 16384 none)).toSys hIo with
    | .ok b =>
      if !b.isEmpty then return .inl (.configData p fd (ByteArray.append acc b))
      let _ ← closeFd fd
      match (String.fromUTF8? acc).map h.parseConfig with
      | some (.ok cfg) => return .inl (.input p (p.mergeOpts cfg))
      | err =>
        let pre := match err with | some (.error m) => m | _ => ""
        return ← panicRound "src/main.rs:35:50" "Could not load config file." pre
    | .err .EINTR => return .inl (.configData p fd acc)
    | _ =>
      let _ ← closeFd fd
      return ← panicRound "src/main.rs:35:50" "Could not load config file."
  | .input p o => do
    let clockRes : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
    let o := match clockRes with | .ok ns => {o with nowMillis := (ns : Nat) / 1000000} | _ => o
    if let some (loc,msg) := h.check o then return ← panicRound loc msg
    if p.file == "-" then
      if let some (loc,msg) := h.checkFormats o then return ← panicRound loc msg
      return .inl (.batch ⟨0,false,h.prepare o⟩ {})
    match ← openInput p.file with
    | .ok fd =>
      if let some (loc,msg) := h.checkFormats o then
        let _ ← closeFd fd
        return ← panicRound loc msg
      return .inl (.batch ⟨fd,true,h.prepare o⟩ {})
    | .err .EINTR => return .inl (.input p o)
    | _ => return ← panicRound "src/main.rs:105:68" ("Can't open file: " ++ p.file)
  | .batch s fr => batchStep s fr
  | .write fd data err r => do
    match ← FreeSys.call (PolyOp.mutate (.stream fd data.toByteArray none)).toSys hIo with
    | .ok count =>
      let n : Nat := count
      if n == 0 || n > data.length then return .inr 1
      if n < data.length then return .inl (.write fd (data.drop n) err r)
      if err.isEmpty then return .inl (afterState r)
      else return .inl (.write 2 err [] r)
    | .err .EINTR => return .inl (.write fd data err r)
    | _ => return .inr 1
  | .finish rc => pure (.inr rc)

def run (h : Handlers) : PosixMachine CoreCaps Phase UInt32 := ⟨.start, step h⟩

end Fblog.Runtime
