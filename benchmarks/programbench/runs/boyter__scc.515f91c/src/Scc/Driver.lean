import Scc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Scc.Driver
open LojitaCtx.Posix Scc.Types

def ioc : .fdIoCap ∈ CoreCaps := .head _
def fsc : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envc : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def clockc : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def unbytes (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

inductive Sink where
  | fd (dest : Fd)
  | file (path : String) (mode : Nat)
  | reportFile (path fmt : String)

abbrev Output := Sink × String

inductive EmitState where
  | todo (ls : List Output)
  | writing (ls : List Output) (fd : Fd) (close : Bool) (data : ByteArray) (offset : Nat)

def endWrite (ls : List Output) (fd : Fd) (close : Bool) : FreeSys CoreCaps EmitState := do
  if close then
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioc
    return .todo ls
  return .todo ls

def emit (outs : List Output) (code : UInt32 := 0) : PosixMachine CoreCaps EmitState UInt32 :=
  ⟨.todo outs, fun
    | .todo [] => pure (.inr code)
    | .todo ((.fd fd,s)::ls) => pure (.inl (.writing ls fd false s.toUTF8 0))
    | .todo ((.file path mode,s)::ls) => do
      let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
        {access := .writeOnly, create := true, trunc := true, cloexec := true} mode)).toSys fsc
      match r with
      | .ok fd => return .inl (.writing ls fd true s.toUTF8 0)
      | .err .EINTR => return .inl (.todo ((.file path mode,s)::ls))
      | _ => return .inl (.todo ls)
    | .todo ((.reportFile path fmt,s)::ls) => do
      let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
        { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o600)).toSys fsc
      match r with
      | .ok fd => return .inl (.writing ls fd true s.toUTF8 0)
      | .err .EINTR => return .inl (.todo ((.reportFile path fmt,s)::ls))
      | .err e =>
        let why := match e with
          | .ENOENT => "no such file or directory" | .EISDIR => "is a directory"
          | .ENOTDIR => "not a directory" | .EROFS => "read-only file system"
          | .EACCES => "permission denied" | _ => "input/output error"
        let msg := path ++ " unable to be written to for format " ++ fmt ++ ": open " ++ path ++ ": " ++ why
        return .inl (.writing ls 1 false msg.toUTF8 0)
      | _ => return .inl (.todo ls)
    | .writing ls fd close data offset => do
      if offset >= data.size then return .inl (← endWrite ls fd close)
      let chunk := data.extract offset (min (offset+65536) data.size)
      let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys ioc
      match r with
      | .ok n => if n > 0 then return .inl (.writing ls fd close data (offset+n))
                 else return .inl (← endWrite ls fd close)
      | .err .EINTR => return .inl (.writing ls fd close data offset)
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := fd, events := 4 }] none false)).toSys ioc
        return .inl (.writing ls fd close data offset)
      | _ => return .inl (← endWrite ls fd close)⟩

def choose {S T A : Type} : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A →
    PosixMachine CoreCaps (S ⊕ T) A
  | .inl m => ⟨.inl m.init,fun
    | .inl s => Functor.map (Sum.map Sum.inl id) (m.step s)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init,fun
    | .inr t => Functor.map (Sum.map Sum.inr id) (m.step t)
    | .inl _ => pure (.inl (.inr m.init))⟩

def argsFree : FreeSys CoreCaps (List String) := do
  let .ok argv ← FreeSys.call (PolyOp.getAttr .args).toSys envc | return []
  return argv.map unbytes

def realtimeFree : FreeSys CoreCaps Nat := do
  let .ok ns ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys clockc | return 0
  return ns

end Scc.Driver
