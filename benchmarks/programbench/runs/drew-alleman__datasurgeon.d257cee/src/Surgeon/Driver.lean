import Surgeon.Runtime
import Surgeon.Types
import Surgeon.Engine
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Surgeon.Driver
open LojitaCtx.Posix LojitaCtx.Io Surgeon.Runtime Surgeon.Engine Surgeon.Types

/-- Install the continuation's compiled plan once, rather than reconstructing
its scanner tables on each I/O round. -/
def thenOnce {S T A B : Type} (m : PosixMachine CoreCaps S A) (k : A → PosixMachine CoreCaps T B) :
    PosixMachine CoreCaps (S ⊕ ((T → FreeSys CoreCaps (T ⊕ B)) × T)) B :=
  ⟨.inl m.init, fun
    | .inl s => do
      match ← m.step s with
      | .inl s' => return .inl (.inl s')
      | .inr a =>
        let next := k a
        return .inl (.inr (next.step, next.init))
    | .inr (step,t) => do
      match ← step t with
      | .inl t' => return .inl (.inr (step,t'))
      | .inr b => return .inr b⟩

def choose {S T A : Type} : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A →
    PosixMachine CoreCaps (S ⊕ T) A
  | .inl m =>
    ⟨.inl m.init, fun
      | .inl s => m.step s >>= fun
        | .inl s' => pure (.inl (.inl s'))
        | .inr a => pure (.inr a)
      | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m =>
    ⟨.inr m.init, fun
      | .inr t => m.step t >>= fun
        | .inl t' => pure (.inl (.inr t'))
        | .inr a => pure (.inr a)
      | .inl _ => pure (.inl (.inr m.init))⟩

structure Boot where
  args : List String
  registry : String
  start : Nat
  pid : Nat
  order : Array UInt8

def boot : FreeSys CoreCaps Boot := do
  let argsR ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let envR ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let idR ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let args := match argsR with | .ok xs => xs.map decode | _ => []
  let home := match envR with
    | .ok kv => ((kv.find? fun pair => pair.1 == bytes "HOME").map fun pair => decode pair.2).getD "/root"
    | _ => "/root"
  let pid := match idR with | .ok x => x.pid | _ => 1
  let seed ← FreeSys.call (PolyOp.observe (.entropy 128)).toSys hClock
  let order := match seed with | .ok bs => bs.data | _ => #[]
  return ⟨args, childPath home ".DataSurgeon/plugins.json", ← nowNs, pid, order⟩

abbrev RuleSpec := String × String × String

structure Services (S : Type) where
  startup : String → Option String → String
  rules : Option String → List RuleSpec
  parse : List String → List String → Except Surgeon.Types.Answer Config
  manage : Config → String → Option String → PosixMachine CoreCaps S Surgeon.Types.Answer
  prepare : Config → List RuleSpec → Nat → Except Surgeon.Types.Answer Plan
  mask : String → String

-- Category iteration order is selected once per process, not once per line.
def orderRules (order : Array UInt8) (ds : List Detector) : List Detector :=
  if ds.length < 2 || order.isEmpty then ds else
    let pairs := ds.zipIdx.map fun (d,i) =>
      ((order[2*i]?.getD 0).toNat * 256 + (order[2*i+1]?.getD 0).toNat, d)
    (pairs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.snd

def execute {S : Type} (svc : Services S) (b : Boot) (raw : Option String) :=
  let rules := svc.rules raw
  let pick : Except Surgeon.Types.Answer (Config ⊕ (Config × Plan)) := do
    let c ← svc.parse (rules.map Prod.fst).eraseDups b.args
    if c.on "list" || !c.remove.isEmpty || !c.add.isEmpty || !c.update.isEmpty then
      return .inl c
    else
      let p ← svc.prepare c rules b.pid
      return .inr (c,{p with detectors := orderRules b.order p.detectors})
  let action := choose <| match pick with
    | .error a => .inl (PosixMachine.ofFree (pure a))
    | .ok (.inl c) => .inr (choose (.inl (svc.manage c b.registry raw)))
    | .ok (.inr (c,p)) => .inr (choose (.inr (run c p svc.mask b.start)))
  thenOnce action printAnswer

-- Stop at the registry size limit even for a descriptor whose length
-- changes during the read. Keep only complete input for JSON decoding.
def registryReader (fd : Fd) : PosixMachine CoreCaps (Nat × List Bytes) (Ret String) :=
  ⟨(0,[]), fun (count,blocks) => do
    let r ← FreeSys.call (PolyOp.observe (.stream fd 16384 none)).toSys hIo
    match r with
    | .ok bs =>
      if bs.isEmpty then
        return .inr (.ok (decode blocks.reverse.flatten))
      else if count + bs.size > 1024*1024 then return .inr (.ok "")
      else return .inl (count + bs.size, bs.data.toList :: blocks)
    | .err .EINTR => return .inl (count,blocks)
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

def readRegistry (path : String) :=
  FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    {cloexec := true, nonblock := true} 0)).toSys hFs) registryReader

def appWith {S : Type} (svc : Services S) :=
  thenOnce (PosixMachine.ofFree boot) fun b =>
    thenOnce (readRegistry b.registry) fun registry =>
      let raw := match registry with | .ok s => some s | _ => none
      let banner := svc.startup b.registry raw
      (writeAll hIo {fd := 1, remaining := bytes banner}).andThen (execute svc b raw)

end Surgeon.Driver
