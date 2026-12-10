import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import Tuc.Types
import Tuc.Help
import Tuc.Cli
namespace Tuc.Runtime
open LojitaCtx.Posix Tuc.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

structure Driver (S : Type) where
  parse : List String → Except String Action
  configure : Config → Except String Config
  start : Config → S
  feed : Config → S → B → S × Result
  finish : Config → S → Result
  finished : S → Bool := fun _ => false

inductive Next (S : Type) where
  | more (c : Config) (fd : Fd) (s : S) (buf : ByteArray)
  | halt (held : Option Fd) (code : UInt32)

inductive Phase (S : Type) where
  | init
  | next (k : Next S)
  | output (fd : Fd) (bs : ByteArray) (diagnostic : String) (k : Next S)
  | message (msg : String) (k : Next S)

def render (r : Result) (k : Next S) : Phase S :=
  if !r.out.isEmpty then .output 1 r.out.toByteArray r.err k
  else if !r.err.isEmpty then .message r.err k
  else .next k

private def preflight (d : Driver S) (cfg : Config) : FreeSys CoreCaps (Phase S) := do
  let fail := fun (msg : String) => Phase.message (S := S) ("tuc: runtime error. " ++ msg ++ "\n") (.halt none 1)
  if let some path := cfg.path then
    let quoted := Tuc.Cli.debugArg path
    let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (utf path) true))).toSys hFs
      | return fail ("The file " ++ quoted ++ " does not exist")
    if st.kind != .regular then return fail ("The path " ++ quoted ++ " is not a file")
  let cfg ← match d.configure cfg with
    | .ok c => pure (Except.ok c)
    | .error msg => pure (Except.error msg)
  match cfg with
  | .error msg => return .message msg (.halt none 1)
  | .ok c =>
    let some path := c.path | return .next (.more c 0 (d.start c) ByteArray.empty)
    let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf path) {cloexec := true} 0)).toSys hFs
      | return fail ("Could not open file " ++ Tuc.Cli.debugArg path)
    return .next (.more c fd (d.start c) ByteArray.empty)

private def closeIf (fd : Option Fd) : FreeSys CoreCaps Unit := do
  if let some f := fd then
    let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys hIo
    pure ()

private def held : Next S → Option Fd
  | .halt f _ => f
  | .more c f _ _ => if c.path.isSome then some f else none

def machine (d : Driver S) : PosixMachine CoreCaps (Phase S) UInt32 := ⟨.init, fun
  | .init => do
    let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .inr 1
    if args.isEmpty then return .inl (render {out := utf Tuc.Help.brief} (.halt none 0))
    match d.parse (args.map str) with
    | .error msg => return .inl (.message msg (.halt none (if msg.startsWith "\nthread 'main'" then 134 else 1)))
    | .ok .help => return .inl (render {out := utf Tuc.Help.full} (.halt none 0))
    | .ok .version => return .inl (render {out := utf "tuc 1.3.0\n"} (.halt none 0))
    | .ok (.run cfg) => return .inl (← preflight d cfg)
  | .next (.halt f rc) => do
    closeIf f
    return .inr rc
  | .next (.more c fd s buf) => do
    let h := if c.path.isSome then some fd else none
    let size := c.fixedMem.elim 65536 fun kb => max 1 (min (kb * 1024) 1048576)
    let reply ← FreeSys.call (PolyOp.observe (.stream fd size none)).toSys hIo
    match reply with
    | .ok b =>
      if b.isEmpty then
        let r := d.finish c s
        return .inl (render (if r.code == 134 then r else {r with out := buf.data.toList ++ r.out}) (.halt h r.code))
      let (s',r) := d.feed c s b.data.toList
      if r.code != 0 || d.finished s' then
        let r := if r.code == 134 then r else {r with out := buf.data.toList ++ r.out}
        return .inl (render r (.halt h r.code))
      let buf := buf ++ r.out.toByteArray
      if buf.size < 8192 then return .inl (.next (.more c fd s' buf))
      return .inl (.output 1 buf "" (.more c fd s' ByteArray.empty))
    | .err .EINTR => return .inl (.next (.more c fd s buf))
    | .wouldBlock _ | .err .EAGAIN =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := 1}] none false)).toSys hIo
      return .inl (.next (.more c fd s buf))
    | .err _ => return .inl (.message "Error: input read failed\n" (.halt h 1))
  | .message msg k => do
    let t ← if msg.startsWith "\nthread 'main' (PID)" then do
      let .ok sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | pure msg
      pure (msg.replace "(PID)" ("(" ++ toString sys.pid ++ ")"))
      else pure msg
    return .inl (.output 2 (t.toUTF8) "" k)
  | .output fd data diag k => do
    let reply : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd data none)).toSys hIo
    match reply with
    | .ok n =>
      if n == 0 then return .inl (.next (.halt (held k) 1))
      if n < data.size then return .inl (.output fd (data.extract n data.size) diag k)
      if !diag.isEmpty then return .inl (.message diag k)
      return .inl (.next k)
    | .err .EINTR => return .inl (.output fd data diag k)
    | .err .EAGAIN | .wouldBlock _ =>
      let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := 4}] none false)).toSys hIo
      return .inl (.output fd data diag k)
    | _ => return .inl (.next (.halt (held k) 1))⟩

end Tuc.Runtime
