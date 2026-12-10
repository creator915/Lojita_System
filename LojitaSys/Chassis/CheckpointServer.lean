import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.WireFunctor
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import Ownership.PosixLaws
import Ownership.PosixFunctor
import LojitaSys.Chassis.BoundedIo

namespace LojitaSys.Chassis.CheckpointServer
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.Prog Ownership.PosixFunctor
open LojitaSys.Chassis.BoundedIo

private def hIoC    : .fdIoCap   ∈ CoreCaps := .head _
private def hFsC    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNetC   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClockC : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hProcC  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def toBytesC (s : String) : Bytes := s.toUTF8.data.toList

private def hexCharByte (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

def bytesToHex (bs : Bytes) : Bytes :=
  bs.foldr (fun b acc => hexCharByte (b.toNat / 16) :: hexCharByte (b.toNat % 16) :: acc) []

private def joinPathC (dir seg : Bytes) : Bytes :=
  if dir.isEmpty then seg
  else if dir.getLast? == some 47 then dir ++ seg
  else dir ++ [47] ++ seg

/- ## 1. 128-bit `.dat` Cryptographic Key Minting (`PolyOp.observe (.entropy 16)`) -/

/-- Pair of 128-bit `.dat` keys separating worker progress reporting from host-only auditing. -/
structure CheckpointKeys where
  reportKey : Bytes
  auditKey  : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Mint a 128-bit (16-byte) random key via `PolyOp.observe (.entropy 16)`, encoded as 32-hex ASCII bytes. -/
def mintKey128Free : FreeSys CoreCaps (Except Errno Bytes) := do
  let res : Ret ByteArray ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClockC
  match res with
  | .ok arr =>
    let raw := arr.data.toList
    if raw.length == 16 then
      return .ok (bytesToHex raw)
    else
      return .error .EIO
  | .err e => return .error e
  | .wouldBlock _ => return .error .EAGAIN

/-- Mint distinct 128-bit `reportKey` (worker-scoped) and `auditKey` (parent-only). -/
def mintCheckpointKeysFree : FreeSys CoreCaps (Except Errno CheckpointKeys) := do
  match ← mintKey128Free with
  | .error e => return .error e
  | .ok rKey =>
    match ← mintKey128Free with
    | .error e => return .error e
    | .ok aKey =>
      if rKey == aKey then
        return .error .EAGAIN
      else
        return .ok { reportKey := rKey, auditKey := aKey }

/- ## 2. `Ownership.Spec` `LoopServer` Blueprint & Separation Theorems -/

/-- Request/reply wire signature (`ValTy.credReq .bytes (.sum .bytes .unit)`):
    - `(tok, .inl entry)` : append checkpoint entry (requires `reportKey`);
    - `(tok, .inr ())`    : read accumulated checkpoint log (requires `auditKey`). -/
abbrev checkpointSig : WireSig where
  req := .credReq .bytes (.sum .bytes .unit)
  rep := .res .bytes

/-- Single-owned static directory shape for the checkpoint `LoopServer` ($s \longrightarrow s$). -/
abbrev checkpointResSt : ResSt :=
  .dir [(toBytesC "log", .file .bytes)]

def checkpointServiceId : IslandId :=
  toBytesC "checkpoint_srv"

def defaultCheckpointPolicy : ActivationPolicy :=
  .lazySocket (some 200)

private def unauthorizedBytes : Bytes := toBytesC "UNAUTHORIZED"
private def okBytes           : Bytes := toBytesC "OK"

/-- Pure coalgebraic handler for the checkpoint `LoopServer`. -/
def checkpointCoalg (keys : CheckpointKeys) : LoopServerCoalg checkpointResSt checkpointSig where
  onCall st req :=
    let curLog : Bytes := st.1
    match req with
    | (tok, .inl entry) =>
      if tok == keys.reportKey then
        let nextLog := curLog ++ entry ++ [10]
        (.inr okBytes, (nextLog, PUnit.unit))
      else
        (.inl unauthorizedBytes, (curLog, PUnit.unit))
    | (tok, .inr ()) =>
      if tok == keys.auditKey then
        (.inr curLog, (curLog, PUnit.unit))
      else
        (.inl unauthorizedBytes, (curLog, PUnit.unit))

def checkpointServer (keys : CheckpointKeys) (initLog : Bytes := []) :
    LoopServer checkpointResSt checkpointSig :=
  (checkpointCoalg keys).unfold (initLog, PUnit.unit)

/-- Separation theorem 1: a worker holding only `reportKey` cannot read the audit log. -/
theorem checkpoint_report_cannot_audit (keys : CheckpointKeys)
    (hNe : keys.reportKey ≠ keys.auditKey) (st : ResModel checkpointResSt) :
    ((checkpointCoalg keys).onCall st (keys.reportKey, .inr ())).1 = .inl unauthorizedBytes := by
  dsimp only [checkpointCoalg]
  have hFalse : (keys.reportKey == keys.auditKey) = false := beq_false_of_ne hNe
  rw [hFalse]
  rfl

/-- Separation theorem 2: `auditKey` cannot mutate the checkpoint log. -/
theorem checkpoint_audit_cannot_report (keys : CheckpointKeys)
    (hNe : keys.reportKey ≠ keys.auditKey) (st : ResModel checkpointResSt) (entry : Bytes) :
    (checkpointCoalg keys).onCall st (keys.auditKey, .inl entry) =
      (.inl unauthorizedBytes, (st.1, PUnit.unit)) := by
  dsimp only [checkpointCoalg]
  have hFalse : (keys.auditKey == keys.reportKey) = false := beq_false_of_ne (Ne.symm hNe)
  rw [hFalse]
  rfl

/-- Lazy-activation bisimulation cell (`lazy:200` vs `alwaysOn`). -/
def checkpointLazyBisimCell (keys : CheckpointKeys) (q : checkpointSig.req.Denote) :
    VirtualCell
      (stepStateMap ((checkpointCoalg keys).toLazyCoalg true) q)
      (stepStateMap (checkpointCoalg keys).toServerCoalg q)
      (.single (relPro (LazyEagerRel (s := checkpointResSt))))
      (relPro (LazyEagerRel (s := checkpointResSt))) :=
  lazyEagerBisimCell (checkpointCoalg keys) true q

/-- Observational equivalence: `lazy:200` sleep/wake is indistinguishable from `alwaysOn`. -/
theorem checkpoint_lazy_alwaysOn_equiv (keys : CheckpointKeys)
    (slot : LazySlot checkpointResSt) :
    ((checkpointCoalg keys).toLazyCoalg true).unfold slot =
      (checkpointCoalg keys).toServerCoalg.unfold slot.diskView :=
  lazy_alwaysOn_equiv (checkpointCoalg keys) true slot

/- ## 3. Frozen-IO `Ownership.PosixFunctor` Socket Activation Runtime -/

private def natToAsciiC (n : Nat) : Bytes :=
  (toString n).toUTF8.data.toList

private def fnv1a64Hex (bs : Bytes) : Bytes :=
  let h : UInt64 := bs.foldl (fun acc b => (acc ^^^ UInt64.ofNat b.toNat) * 1099511628211) 14695981039346656037
  let bytes8 : Bytes := [
    UInt8.ofNat (h >>> 56).toNat, UInt8.ofNat (h >>> 48).toNat,
    UInt8.ofNat (h >>> 40).toNat, UInt8.ofNat (h >>> 32).toNat,
    UInt8.ofNat (h >>> 24).toNat, UInt8.ofNat (h >>> 16).toNat,
    UInt8.ofNat (h >>> 8).toNat,  UInt8.ofNat h.toNat
  ]
  bytesToHex bytes8

/-- Build a `PosixIslandConfig` mounting the `checkpoint_srv` `LoopServer` with policy table
    (defaulting to `lazy:200` when absent from `activation.conf`).
    Uses `<dir>/checkpoint.sock` when within Linux's 108-byte `AF_UNIX` `sun_path` limit,
    otherwise falls back to a short 30-byte `/tmp/ljc_<hash>.sock` (unlinked on unmount)
    while keeping persisted `log` strictly inside `<dir>/log`. -/
def mkCheckpointIslandConfig (serverBin : Bytes) (policyTbl : ActivationPolicyTable)
    (keys : CheckpointKeys) (parentPipeReadFd? : Option Fd := none) : PosixIslandConfig where
  mkWorkerSpec id dirP peerFd :=
    { program := serverBin
      argv    := [serverBin, id]
      cwd     := some dirP
      fdMap   := [(peerFd, 3)]
      newProcessGroup := true }
  mkServerSpec _ dirP listenFd idleMs? :=
    let msArg : Bytes :=
      match idleMs? with
      | none    => toBytesC "0"
      | some ms => natToAsciiC ms
    let logPath := joinPathC dirP (toBytesC "log")
    let (extraArgs, extraFds) : List Bytes × List (Fd × Fd) :=
      match parentPipeReadFd? with
      | some pfd => ([toBytesC "--parent-fd", toBytesC "4"], [(pfd, 4)])
      | none     => ([], [])
    { program := serverBin
      argv    := [serverBin, toBytesC "--serve-checkpoint", msArg, logPath, keys.reportKey, keys.auditKey] ++ extraArgs
      cwd     := some dirP
      fdMap   := (listenFd, 3) :: extraFds
      newProcessGroup := true }
  sharedSockPath _ dirP :=
    let cand := joinPathC dirP (toBytesC "checkpoint.sock")
    if cand.length ≤ 100 then cand
    else toBytesC "/tmp/ljc_" ++ fnv1a64Hex (dirP ++ keys.reportKey) ++ toBytesC ".sock"
  policyTable   := policyTbl
  defaultPolicy := defaultCheckpointPolicy

/-- Logically mount the checkpoint `LoopServer` under external `ActivationPolicyTable`
    (`lazy:200` creates only the `AF_UNIX` listening socket with `0` child processes). -/
def mountCheckpointServerFree (cfg : PosixIslandConfig) (dirPath : Bytes) :
    FreeSys CoreCaps (Except Errno LiveServerHandle) :=
  mountLocalServerFree hIoC hFsC hNetC hProcC cfg checkpointServiceId dirPath

/-- Wait for an incoming checkpoint/audit connection on `listenFd` and lazily spawn the server. -/
def wakeCheckpointOnIncomingMachine (cfg : PosixIslandConfig) (srvH : LiveServerHandle)
    (timeoutMs : Option Nat) :=
  lazyActivateOnIncomingMachine hIoC hProcC cfg srvH timeoutMs

/-- Worker-side checkpoint report RPC authenticated by `reportKey` (bounded 15s timeout, deadlock-free). -/
def reportCheckpointMachine (sockPath reportKey entry : Bytes) (timeoutMs : Nat := 15000) :=
  callUnixSharedBoundedMachine sockPath checkpointSig (reportKey, .inl entry) timeoutMs

/-- Parent-side checkpoint audit RPC authenticated by `auditKey` (bounded 10s timeout, deadlock-free). -/
def auditCheckpointMachine (sockPath auditKey : Bytes) (timeoutMs : Nat := 10000) :=
  callUnixSharedBoundedMachine sockPath checkpointSig (auditKey, .inr ()) timeoutMs

/-- Unmount the checkpoint `LoopServer`, reaping any active server process and removing its socket. -/
def unmountCheckpointServerFree (srvH : LiveServerHandle) : FreeSys CoreCaps (Except Errno Bytes) :=
  unmountLocalServerFree hIoC hFsC hProcC srvH

/-- Server-side idle-aware, non-blocking accept loop (`serveOneBoundedMachine`):
    immune to client reset-before-accept, mid-frame client stalls (3s I/O bound), and
    parent `SIGKILL` orphans (via optional `parentPipeFd?`). -/
def serveCheckpointLoopMachine (listenFd : Fd) (idleTimeoutMs : Option Nat)
    (logPath : Bytes) (keys : CheckpointKeys) (parentPipeFd? : Option Fd := none) :=
  (readTypedFileMachine hIoC hFsC logPath .bytes).bind fun (rRes, initLog) =>
    let startLog : Bytes :=
      match rRes with
      | .ok _    => initLog
      | .error _ => []
    (PosixMachine.loop startLog fun curLog =>
      (serveOneBoundedMachine listenFd parentPipeFd? idleTimeoutMs 3000 checkpointSig
        (curLog, PUnit.unit) (checkpointCoalg keys).onCall).bind fun stepRes =>
        PosixMachine.doneOr (A := Bytes ⊕ Bytes) <|
          match stepRes with
          | .ok (some nextSt) =>
            if nextSt.1 != curLog then
              .inr <|
                (writeTypedFileMachine hIoC hFsC logPath .bytes nextSt.1).map fun _ =>
                  Sum.inl nextSt.1
            else
              .inl (Sum.inl nextSt.1)
          | .ok none          => .inl (Sum.inr curLog)
          | .error _          => .inl (Sum.inr curLog)
    ).bind fun finalLog =>
      (writeTypedFileMachine hIoC hFsC logPath .bytes finalLog).bind fun wRes =>
        PosixMachine.ofFree (A := UInt32) do
          let _ ← FreeSys.call (PolyOp.release (.fd listenFd)).toSys hIoC
          if let some pfd := parentPipeFd? then
            let _ ← FreeSys.call (PolyOp.release (.fd pfd)).toSys hIoC
          match wRes with
          | .ok ()   => return (0 : UInt32)
          | .error _ => return (13 : UInt32)

end LojitaSys.Chassis.CheckpointServer
