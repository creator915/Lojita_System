import Scc.Types
import Scc.McpJson
import Scc.McpProtocol
import Scc.McpReport
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Utf8
namespace Scc.Mcp

open Scc.Types Scc.McpJson Scc.McpProtocol Scc.McpReport
open LojitaCtx.Posix LojitaCtx.Io

abbrev Analysis := Except String (List FileStat)

-- The unread carry and the exact worker continuation survive intervening
-- syscalls. Responses are written completely before accepting the next call.
inductive ServeState (S : Type) where
  | reading (cursor : ReadProgress)
  | resolving (reader : BufReader) (id : Value) (o : Options)
  | checking (reader : BufReader) (id : Value) (o : Options) (cwd path : String)
  | working (reader : BufReader) (id : Value) (o : Options) (t : Target)
      (step : S → FreeSys CoreCaps (S ⊕ Analysis)) (state : S)
  | writing (reader : BufReader) (cursor : WriteProgress)

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

private def enqueue {S : Type} (reader : BufReader) (reply : Value) : ServeState S :=
  .writing reader (.ready { fd := 1, remaining := ((render reply).push '\n').toUTF8.data.toList })

private def reason : Errno → String
  | .ENOENT => "no such file or directory"
  | .ENOTDIR => "not a directory"
  | .EACCES => "permission denied"
  | .EPERM => "operation not permitted"
  | .EIO => "input/output error"
  | .EINVAL => "invalid argument"
  | .ELOOP => "too many levels of symbolic links"
  | .ENAMETOOLONG => "file name too long"
  | e => "errno " ++ toString e.code

private def inaccessible {S : Type} (reader : BufReader) (id : Value) (path msg : String) : ServeState S :=
  enqueue reader (toolReply id ("path cannot be accessed: " ++ path ++ ": stat " ++ path ++ ": " ++ msg) true)

private def waitReady {S : Type} (fd events : Nat) (retry : ServeState S) :
    FreeSys CoreCaps (ServeState S ⊕ UInt32) := do
  let res ← FreeSys.call (PolyOp.await (.poll [{fd, events}] none false)).toSys ioCap
  match res with
  | .ok _ | .wouldBlock _ | .err .EINTR => return .inl retry
  | .err _ => return .inr 1

-- The transcript specifies the LOCOMO input switches but contains no LOCOMO
-- result. Keep its pricing/field schema injectable rather than inventing one.
abbrev LocomoEstimator := String → List FileStat → Option Value

private def stepServer {S : Type} (analyze : Config → PosixMachine CoreCaps S Analysis)
    (estimate : LocomoEstimator) :
    ServeState S → FreeSys CoreCaps (ServeState S ⊕ UInt32)
  | .reading cursor =>
    match readStep ioCap .line cursor with
    | .ask op h k => .step op h (fun reply => .pure (.inl (.reading (k reply))))
    | .done (.ok none, _) => .pure (.inr 0)
    | .done (.ok (some line), reader) =>
      match plan line with
      | .silent => .pure (.inl (.reading (.ready reader)))
      | .send reply => .pure (.inl (enqueue reader reply))
      | .analyze id o => .pure (.inl (.resolving reader id o))
    | .done (.wouldBlock _, reader) | .done (.err .EAGAIN, reader) =>
      waitReady reader.fd 1 (.reading (.ready reader))
    | .done (.err _, _) => .pure (.inr 1)
  | .resolving reader id o => do
    if o.path.startsWith "/" then return .inl (.checking reader id o "/" (absolutePath "/" o.path))
    let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap
    match cwd with
    | .ok bs =>
      let base := LojitaCtx.Utf8.decodeLossy bs
      return .inl (.checking reader id o base (absolutePath base o.path))
    | .err .EINTR => return .inl (.resolving reader id o)
    | .err e => return .inl (enqueue reader (toolReply id ("getwd: " ++ reason e) true))
    | .wouldBlock _ => return .inl (enqueue reader (toolReply id "getwd: resource temporarily unavailable" true))
  | .checking reader id o cwd path => do
    let bs := path.toUTF8.data.toList
    if bs.contains 0 then return .inl (inaccessible reader id path "invalid argument")
    let found ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none bs true))).toSys fsCap
    match found with
    | .ok entry =>
      let t : Target := { cwd, path, directory := entry.kind == .directory }
      let worker := analyze (o.config path)
      return .inl (.working reader id o t worker.step worker.init)
    | .err .EINTR => return .inl (.checking reader id o cwd path)
    | .err e => return .inl (inaccessible reader id path (reason e))
    | .wouldBlock _ => return .inl (inaccessible reader id path "resource temporarily unavailable")
  | .working reader id o t advance state =>
    (advance state).bind fun
      | .inl next => .pure (.inl (.working reader id o t advance next))
      | .inr (.error msg) => .pure (.inl (enqueue reader (toolReply id msg true)))
      | .inr (.ok files) =>
        let model := if o.locomo then estimate o.preset files else none
        .pure (.inl (enqueue reader (toolReply id (render (report o t files model) true))))
  | .writing reader cursor =>
    match writeStep ioCap cursor with
    | .ask op h k => .step op h (fun reply => .pure (.inl (.writing reader (k reply))))
    | .done (.ok (), _) => .pure (.inl (.reading (.ready reader)))
    | .done (.wouldBlock _, w) | .done (.err .EAGAIN, w) =>
      waitReady w.fd 4 (.writing reader (.ready w))
    | .done (.err _, _) => .pure (.inr 1)

def serveWithLocomo {S : Type} (analyze : Config → PosixMachine CoreCaps S Analysis)
    (estimate : LocomoEstimator) : PosixMachine CoreCaps (ServeState S) UInt32 :=
  { init := .reading (.ready { fd := 0 }), step := stepServer analyze estimate }

def serve {S : Type} (analyze : Config → PosixMachine CoreCaps S (Except String (List FileStat))) :
    PosixMachine CoreCaps (ServeState S) UInt32 :=
  serveWithLocomo analyze (fun _ _ => none)

end Scc.Mcp

