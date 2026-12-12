import LojitaCtx.Oracle.PosixFunctor
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Wrap.Types
namespace Wrap.Driver
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Wrap.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""

-- Retain the next step function as well as its state, so constructing
-- a source index is never repeated at each subsequent syscall.
def next {A B S T : Type} (m : PosixMachine CoreCaps S A)
    (k : A → PosixMachine CoreCaps T B) :
    PosixMachine CoreCaps (S ⊕ PosixMachine CoreCaps T B) B :=
  ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun
      | .inl s' => pure (.inl (.inl s'))
      | .inr a => pure (.inl (.inr (k a)))
    | .inr n => (n.step n.init).bind fun
      | .inl t => pure (.inl (.inr {n with init := t}))
      | .inr b => pure (.inr b)⟩

def arguments : FreeSys CoreCaps (List String × List (String × String)) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],[])
  let .ok env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return (args.map str,[])
  return (args.map str,env.map fun (k,v) => (str k,str v))

def output (o : Output) :=
  (writeAll hIo {fd := 1, remaining := bytes o.stdout}).andThen
    ((writeAll hIo {fd := 2, remaining := bytes o.stderr}).map fun _ => o.code)

def readText (path : String) :=
  (FsLib.readFileAll hIo hFs (bytes path)).map fun
    | .ok b => some (str b)
    | _ => none

def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def startGo (args : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (pFd,cFd) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return none
  let .ok nullFd ← FreeSys.call
      (PolyOp.acquire (.openFile none (bytes "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
    | closeFd pFd
      closeFd cFd
      return none
  let spec : SpawnSpec := {
    program := bytes "/usr/local/go/bin/go"
    argv := ("go" :: args).map bytes
    fdMap := [(nullFd,0), (cFd,1), (cFd,2)]
    newProcessGroup := true }
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd nullFd
  closeFd cFd
  match child with
  | .ok fd => return some (fd,pFd)
  | _ =>
    closeFd pFd
    return none

structure Command where
  code : Nat := 1
  out : String := ""
  cpu : Nat := 0
  memory : Nat := 0

def clock : FreeSys CoreCaps Nat := do
  let .ok now ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return 0
  return now

def runGo (args : List String) :=
  next (PosixMachine.ofFree (startGo args)) fun
    | none => PosixMachine.doneOr (.inl {out := "go: cannot start Go toolchain\n" : Command})
    | some (fd,sock) => PosixMachine.doneOr <| .inr <|
      next (readAll hIo {fd := sock, chunkSize := 65536}) fun (r,_) =>
        let out := match r with | .ok b => str b | _ => ""
        PosixMachine.ofFree (A := Command) do
          closeFd sock
          let exit ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc
          closeFd fd
          match exit with
          | .ok (some info) =>
            let code := match info.status with | .exited c => c | _ => 1
            return {code,out,cpu := info.userNs + info.sysNs,memory := info.maxRssKb * 1024}
          | _ => return {out}

end Wrap.Driver
