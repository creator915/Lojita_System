import Rg.Types
import Rg.Charset
import Rg.Labels
import Rg.InputCodec
import Rg.InputRules
import Rg.InputProcess
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Rg.Input
open LojitaCtx.Posix Rg.Types

def decode (o : Opts) (data : Bytes) : Bytes := Rg.Charset.decode Rg.InputCodec.decode o data

def validate (o : Opts) : Except String Unit := do
  if let some s := (o.all "encoding").find? (fun n => (Rg.Labels.lookup n).isNone) then
    throw ("rg: error parsing flag --encoding: grep config error: unknown encoding: " ++ s ++ "\n")
  Rg.InputRules.validate o

-- Keep packed chunks until EOF. This does not repeatedly scan a growing file
-- for line boundaries, and the common auto/no-BOM decoder is an identity.
inductive FileState where
  | opening
  | loading (fd : Fd) (chunks : List ByteArray)

private def finishChunks (xs : List ByteArray) : Bytes :=
  xs.foldl (fun acc chunk => chunk.data.foldr List.cons acc) []

private def fileError (path : String) (e : Errno) : String :=
  "rg: " ++ path ++ ": " ++ errText e ++ "\n"

private def finish (path : String) (fd : Fd) (r : Except String Bytes) :
    FreeSys CoreCaps (Sum FileState (Except String Bytes)) := do
  if path != "-" then
    let closed ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match closed, r with
    | .err e, .ok _ => return .inr (.error (fileError path e))
    | _, _ => pure ()
  return .inr r

def readFile (path : String) : PosixMachine CoreCaps FileState (Except String Bytes) :=
  ⟨if path == "-" then .loading 0 [] else .opening, fun
    | .opening => do
      match ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs with
      | .ok fd => return .inl (.loading fd [])
      | .err .EINTR => return .inl .opening
      | .err e => return .inr (.error (fileError path e))
      | .wouldBlock _ => return .inr (.error (fileError path .EAGAIN))
    | s@(.loading fd chunks) => do
      match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
      | .ok chunk =>
        if chunk.isEmpty then finish path fd (.ok (finishChunks chunks))
        else return .inl (.loading fd (chunk :: chunks))
      | .err .EINTR => return .inl s
      | .wouldBlock _ | .err .EAGAIN =>
        match ← FreeSys.call (PolyOp.await (.poll [⟨fd,1⟩] none false)).toSys hIo with
        | .err .EINTR => return .inl s
        | .err e => finish path fd (.error (fileError path e))
        | _ => return .inl s
      | .err e => finish path fd (.error (fileError path e))⟩

abbrev ReadState := FileState ⊕ (Rg.InputRules.Filter × Rg.InputProcess.State)

def readBoth (o : Opts) (path : String) : PosixMachine CoreCaps ReadState (Except String (Bytes × String)) :=
  let init : ReadState := match Rg.InputRules.select o path with
    | none => .inl (readFile path).init
    | some f => .inr (f,(Rg.InputProcess.runBoth path f).init)
  ⟨init,fun
    | .inl s => (readFile path).step s >>= fun
      | .inl n => pure (.inl (.inl n))
      | .inr r => pure (.inr (r.map (fun bs => (decode o bs,""))))
    | .inr (f,s) => (Rg.InputProcess.runBoth path f).step s >>= fun
      | .inl n => pure (.inl (.inr (f,n)))
      | .inr (.error e) => if !f.pre && e.contains "could not start:" then pure (.inl (.inl (readFile path).init))
        else pure (.inr (.error e))
      | .inr (.ok (bs,e)) => pure (.inr (.ok (decode o bs,e)))⟩

def read (o : Opts) (path : String) : PosixMachine CoreCaps ReadState (Except String Bytes) := (readBoth o path).map fun
  | .ok (bs,e) => if e.isEmpty then .ok bs else .error e
  | .error e => .error e

end Rg.Input
