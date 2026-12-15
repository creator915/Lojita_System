import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Base
import Ownership.Spec
import Ownership.PosixFunctor
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Component.Spec
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.AsyncJobs
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Component.Spec LojitaSys.Chassis.JsonRpc
open LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs LojitaSys.Chassis.CheckpointServer
open LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

private def utf8 (s : String) : Bytes :=
  s.toUTF8.data.toList

private def loopM {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def boxMachine {Δ : List Cap} {S T A : Type}
    (wrap : S → T) (unwrap : T → S) (m : PosixMachine Δ S A) : PosixMachine Δ T A where
  init := wrap m.init
  step := fun t => (m.step (unwrap t)).bind fun
    | .inl s' => .pure (.inl (wrap s'))
    | .inr a  => .pure (.inr a)

private abbrev stateOf {Δ : List Cap} {S A : Type} (_ : PosixMachine Δ S A) : Type := S

private def sanitizeSingleLine (bs : Bytes) : Bytes :=
  bs.map fun b =>
    if b == 10 || b == 13 || b == 0 then 32 else b

private def sanitizeIdToken (bs : Bytes) : Bytes :=
  let cleaned := bs.filter fun b =>
    (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95 || b == 45
  let trimmed := cleaned.take 24
  if trimmed.isEmpty then utf8 "job" else trimmed

private def jobsDirOf (hostNodeDir : Bytes) : Bytes :=
  joinPath hostNodeDir (utf8 ".node/jobs")

private def jobFileOf (hostNodeDir jobId : Bytes) : Bytes :=
  joinPath (jobsDirOf hostNodeDir) (jobId ++ utf8 ".kv")

private def getCurrentPidFree : FreeSys CoreCaps Nat := do
  let r : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  match r with
  | .ok si => return si.pid
  | _      => return 0

private def readClockNsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns
  | _      => return 0

/- ## 1. Persistent Async Job Handle Record (`.node/jobs/<jobId>.kv`) -/

/-- Persistent handle metadata for a live or finished asynchronous child job.
    When `status == "running"` and `hostPid == currentPid`, `childFd` (`pidfd`) and
    `ipcFd` (`socketPair` peer) are live OS descriptors held open in this MCP server process. -/
structure AsyncJobRecord where
  jobId             : Bytes
  hostPid           : Nat        := 0
  status            : Bytes      := []
  taskKey           : Bytes      := []
  branchName        : Bytes      := []
  branchMode        : Bytes      := []
  childRole         : Bytes      := []
  targetClosure     : Bytes      := []
  closureDir        : Bytes      := []
  workDir           : Bytes      := []
  isTempEmpty       : Bool       := false
  backend           : Bytes      := []
  sessionMode       : Bytes      := []
  specFile          : Bytes      := []
  specGoalConst     : Bytes      := []
  witness           : Bytes      := []
  deps              : List Bytes := []
  mathSysMod        : Bytes      := []
  mathSysDecl       : Bytes      := []
  worldPreludeFiles : List Bytes := []
  childFd           : Fd         := 0
  ipcFd             : Fd         := 0
  ckptSock          : Bytes      := []
  ckptReportKey     : Bytes      := []
  ckptAuditKey      : Bytes      := []
  ckptListenFd      : Fd         := 0
  ckptChildFd       : Fd         := 0
  ckptPipeWFd       : Fd         := 0
  ckptRestarts      : Nat        := 0
  startMs           : Nat        := 0
  deadlineMs        : Nat        := 0
  endMs             : Nat        := 0
  outcomeSummary    : Bytes      := []
  deriving Repr, DecidableEq, Inhabited

def isJobRunning (r : AsyncJobRecord) : Bool :=
  r.status == utf8 "running"

def isJobLiveHere (myPid : Nat) (r : AsyncJobRecord) : Bool :=
  isJobRunning r && r.hostPid == myPid && r.childFd > 2 && r.ipcFd > 2

def formatAsyncJobRecord (r : AsyncJobRecord) : Bytes :=
  let kv (k : String) (v : Bytes) : Bytes :=
    utf8 (k ++ "=") ++ sanitizeSingleLine v ++ [10]
  let base :=
    kv "job_id"        r.jobId ++
    kv "host_pid"      (natToBytes r.hostPid) ++
    kv "status"        r.status ++
    kv "task_key"      r.taskKey ++
    kv "branch_name"   r.branchName ++
    kv "branch_mode"   r.branchMode ++
    kv "child_role"    r.childRole ++
    kv "closure"       r.targetClosure ++
    kv "closure_dir"   r.closureDir ++
    kv "work_dir"      r.workDir ++
    kv "is_temp_empty" (if r.isTempEmpty then utf8 "1" else utf8 "0") ++
    kv "backend"       r.backend ++
    kv "session_mode"  r.sessionMode ++
    kv "spec_file"     r.specFile ++
    kv "spec_goal"     r.specGoalConst ++
    kv "witness"       r.witness ++
    kv "math_sys_mod"  r.mathSysMod ++
    kv "math_sys_decl" r.mathSysDecl ++
    kv "child_fd"      (natToBytes r.childFd) ++
    kv "ipc_fd"        (natToBytes r.ipcFd) ++
    kv "ckpt_sock"     r.ckptSock ++
    kv "ckpt_report_key" r.ckptReportKey ++
    kv "ckpt_audit_key" r.ckptAuditKey ++
    kv "ckpt_listen_fd" (natToBytes r.ckptListenFd) ++
    kv "ckpt_child_fd" (natToBytes r.ckptChildFd) ++
    kv "ckpt_pipe_w_fd" (natToBytes r.ckptPipeWFd) ++
    kv "ckpt_restarts" (natToBytes r.ckptRestarts) ++
    kv "start_ms"      (natToBytes r.startMs) ++
    kv "deadline_ms"   (natToBytes r.deadlineMs) ++
    kv "end_ms"        (natToBytes r.endMs) ++
    kv "summary"       r.outcomeSummary
  let depLines := r.deps.foldl (fun acc d => acc ++ kv "dep" d) []
  let preLines := r.worldPreludeFiles.foldl (fun acc p => acc ++ kv "prelude" p) []
  base ++ depLines ++ preLines

def parseAsyncJobRecord (raw : Bytes) : Option AsyncJobRecord :=
  let kvs := parseKvLines raw
  match lookupKv "job_id" kvs with
  | none => none
  | some jid =>
    if jid.isEmpty then none
    else
      let natField (k : String) : Nat :=
        match lookupKv k kvs >>= JsonRpc.parseNatBytes with
        | some n => n
        | none   => 0
      some {
        jobId             := jid
        hostPid           := natField "host_pid"
        status            := (lookupKv "status" kvs).getD (utf8 "failed")
        taskKey           := (lookupKv "task_key" kvs).getD []
        branchName        := (lookupKv "branch_name" kvs).getD []
        branchMode        := (lookupKv "branch_mode" kvs).getD (utf8 "solve")
        childRole         := (lookupKv "child_role" kvs).getD []
        targetClosure     := (lookupKv "closure" kvs).getD []
        closureDir        := (lookupKv "closure_dir" kvs).getD []
        workDir           := (lookupKv "work_dir" kvs).getD []
        isTempEmpty       := (lookupKv "is_temp_empty" kvs).getD [] == utf8 "1"
        backend           := (lookupKv "backend" kvs).getD []
        sessionMode       := (lookupKv "session_mode" kvs).getD (utf8 "fresh")
        specFile          := (lookupKv "spec_file" kvs).getD []
        specGoalConst     := (lookupKv "spec_goal" kvs).getD []
        witness           := (lookupKv "witness" kvs).getD []
        deps              := lookupAllKv "dep" kvs
        mathSysMod        := (lookupKv "math_sys_mod" kvs).getD []
        mathSysDecl       := (lookupKv "math_sys_decl" kvs).getD []
        worldPreludeFiles := lookupAllKv "prelude" kvs
        childFd           := natField "child_fd"
        ipcFd             := natField "ipc_fd"
        ckptSock          := (lookupKv "ckpt_sock" kvs).getD []
        ckptReportKey     := (lookupKv "ckpt_report_key" kvs).getD []
        ckptAuditKey      := (lookupKv "ckpt_audit_key" kvs).getD []
        ckptListenFd      := natField "ckpt_listen_fd"
        ckptChildFd       := natField "ckpt_child_fd"
        ckptPipeWFd       := natField "ckpt_pipe_w_fd"
        ckptRestarts      := natField "ckpt_restarts"
        startMs           := natField "start_ms"
        deadlineMs        := natField "deadline_ms"
        endMs             := natField "end_ms"
        outcomeSummary    := (lookupKv "summary" kvs).getD []
      }

private def saveAsyncJobMachine (hostNodeDir : Bytes) (rec : AsyncJobRecord) :=
  (PosixMachine.ofFree (mkdirIfMissingFree (jobsDirOf hostNodeDir))).bind fun _ =>
    writeFileAtomicMachine (jobFileOf hostNodeDir rec.jobId) (formatAsyncJobRecord rec)

private def loadAllAsyncJobsMachine (hostNodeDir : Bytes) :=
  let jDir := jobsDirOf hostNodeDir
  (FsLib.readDir hIo hFs jDir).bind fun dirRes =>
    PosixMachine.doneOr (A := List AsyncJobRecord) <|
      match dirRes with
      | .err _ | .wouldBlock _ => .inl []
      | .ok entries =>
        let kvFiles := entries.filterMap fun e =>
          if endsWithBytes (utf8 ".kv") e.name then some (joinPath jDir e.name) else none
        .inr <|
          loopM (kvFiles, ([] : List AsyncJobRecord)) fun (rem, acc) =>
            PosixMachine.doneOr (A := (List Bytes × List AsyncJobRecord) ⊕ List AsyncJobRecord) <|
              match rem with
              | [] => .inl (.inr acc.reverse)
              | p :: ps =>
                .inr <|
                  (readFileBytesMachine p).map fun rRes =>
                    match rRes with
                    | .ok raw =>
                      match parseAsyncJobRecord raw with
                      | some rec => .inl (ps, rec :: acc)
                      | none     => .inl (ps, acc)
                    | .error _ => .inl (ps, acc)

private def reconcileStaleJobsMachine (hostNodeDir : Bytes) (myPid nowMs : Nat)
    (jobs : List AsyncJobRecord) :=
  loopM (jobs, ([] : List AsyncJobRecord)) fun (rem, acc) =>
    PosixMachine.doneOr (A := (List AsyncJobRecord × List AsyncJobRecord) ⊕ List AsyncJobRecord) <|
      match rem with
      | [] => .inl (.inr acc.reverse)
      | j :: rest =>
        if isJobRunning j && !isJobLiveHere myPid j then
          let stale : AsyncJobRecord := {
            j with
            status         := utf8 "orphaned"
            childFd        := 0
            ipcFd          := 0
            ckptListenFd   := 0
            ckptChildFd    := 0
            endMs          := nowMs
            outcomeSummary := utf8 "PREVIOUS_HOST_PID_EXITED"
          }
          .inr <| (saveAsyncJobMachine hostNodeDir stale).map fun _ => .inl (rest, stale :: acc)
        else
          .inl (.inl (rest, j :: acc))

private def loadAndReconcileJobsMachine (hostNodeDir : Bytes) :=
  (PosixMachine.ofFree (A := Nat × Nat) do
    let pid ← getCurrentPidFree
    let nowMs ← readClockMsFree
    return (pid, nowMs)
  ).bind fun (myPid, nowMs) =>
    (loadAllAsyncJobsMachine hostNodeDir).bind fun jobs =>
      (reconcileStaleJobsMachine hostNodeDir myPid nowMs jobs).map fun clean =>
        (myPid, nowMs, clean)

/- ## 2. Live Non-Blocking Telemetry for Running Jobs -/

private def statSizeFree (path : Bytes) : FreeSys CoreCaps Nat := do
  let r : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys hFs
  match r with
  | .ok st => return st.size
  | _      => return 0

private def countDirFilesFree (dirPath : Bytes) : FreeSys CoreCaps Nat := do
  let flags : OpenFlags := { access := .readOnly, directory := true, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none dirPath flags 0)).toSys hFs with
  | .ok fd =>
    let r : Ret (List DirEntry) ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys hFs
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match r with
    | .ok es =>
      let keep := es.filter fun e => e.name != [46] && e.name != [46, 46]
      return keep.length
    | _ => return 0
  | _ => return 0

private def readFileTailLineFree (path : Bytes) (maxTail : Nat := 1024) : FreeSys CoreCaps (Nat × Bytes) := do
  let sz ← statSizeFree path
  if sz == 0 then
    return (0, [])
  else
    let flags : OpenFlags := { access := .readOnly, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs with
    | .ok fd =>
      let off := if sz > maxTail then sz - maxTail else 0
      let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd maxTail (some off))).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      match r with
      | .ok ba =>
        let lines := (splitByte 10 ba.data.toList).filter fun l => !(trimBytes l).isEmpty
        let lastLine := match lines.reverse with | l :: _ => (sanitizeSingleLine (trimBytes l)).take 160 | [] => []
        return (sz, lastLine)
      | _ => return (sz, [])
    | _ => return (sz, [])

private def inspectRunningTelemetryFree (rec : AsyncJobRecord) (nowMs : Nat) :
    FreeSys CoreCaps Bytes := do
  let elapsed := if nowMs >= rec.startMs then nowMs - rec.startMs else 0
  let deadlinePart :=
    if rec.deadlineMs == 0 then utf8 " hardDeadline=none"
    else
      let rem := if rec.deadlineMs >= nowMs then rec.deadlineMs - nowMs else 0
      utf8 " remainingMs=" ++ natToBytes rem
  let srcCnt ← countDirFilesFree (joinPath rec.workDir (utf8 "src"))
  let ledgerSz ← statSizeFree (joinPath rec.workDir (utf8 ".node/ledger"))
  let (evSz0, evTail0) ← readFileTailLineFree (joinPath rec.workDir (utf8 ".node/codex_events.jsonl"))
  let (evSz, evTail) ←
    if evSz0 > 0 then pure (evSz0, evTail0)
    else readFileTailLineFree (joinPath rec.workDir (utf8 ".node/agy_events.jsonl"))
  let (logSz, logTail) ←
    if evSz == 0 then readFileTailLineFree (joinPath rec.workDir (utf8 ".node/last.log")) 512
    else pure (0, [])
  let ckptPart :=
    if !rec.ckptSock.isEmpty && !rec.ckptAuditKey.isEmpty then
      utf8 " checkpointSock=" ++ rec.ckptSock ++ utf8 " auditKey=" ++ rec.ckptAuditKey
    else []
  let tailPart :=
    if !evTail.isEmpty then utf8 " lastEvent=" ++ evTail
    else if !logTail.isEmpty then utf8 " lastLog=" ++ logTail
    else []
  let out :=
    utf8 "elapsedMs=" ++ natToBytes elapsed ++
    deadlinePart ++
    utf8 " srcFiles=" ++ natToBytes srcCnt ++
    utf8 " ledgerBytes=" ++ natToBytes ledgerSz ++
    (if evSz > 0 then utf8 " eventsBytes=" ++ natToBytes evSz else utf8 " logBytes=" ++ natToBytes logSz) ++
    ckptPart ++
    tailPart
  return out

private def formatJobLine (rec : AsyncJobRecord) (extra : Bytes := []) : Bytes :=
  let kindTag := if rec.isTempEmpty then utf8 "empty" else utf8 "persist"
  let base :=
    utf8 "JOB " ++ rec.jobId ++
    utf8 " status=" ++ upperAsciiBytes rec.status ++
    utf8 " taskKey=" ++ rec.taskKey ++
    utf8 " branch=" ++ rec.branchName ++
    utf8 " mode=" ++ rec.branchMode ++
    utf8 " role=" ++ rec.childRole ++
    utf8 " kind=" ++ kindTag
  let sumPart := if rec.outcomeSummary.isEmpty then [] else utf8 " | " ++ rec.outcomeSummary
  let extPart := if extra.isEmpty then [] else utf8 " | " ++ extra
  base ++ sumPart ++ extPart

/- ## 3. Reconstruct `LiveSysBranch`, Abort, Finalize, and Same-`taskKey` Preemption -/

private def toLiveSysBranch (rec : AsyncJobRecord) : LiveSysBranch :=
  let rm : RoleManifest := {
    roleId            := rec.childRole
    allowedScopeKinds := []
    allowedChildRoles := []
    mathSysId         := []
    mathSysMod        := rec.mathSysMod
    mathSysDecl       := rec.mathSysDecl
    worldPreludeFiles := rec.worldPreludeFiles
    defaultBackend    := rec.backend
    defaultTimeoutMs  := 600000
  }
  let bSpec : SysBranchSpec := {
    name          := rec.branchName
    role          := rec.branchMode
    childRole     := rec.childRole
    closureHash   := rec.targetClosure
    kind          := if rec.isTempEmpty then utf8 "empty" else utf8 "persist"
    dir           := rec.workDir
    mode          := rec.sessionMode
    backend       := rec.backend
    specFile      := rec.specFile
    specGoalConst := rec.specGoalConst
    witness       := rec.witness
    deps          := rec.deps
  }
  let rb : ResolvedBranch := {
    idx           := 0
    spec          := bSpec
    targetClosure := rec.targetClosure
    closureDir    := rec.closureDir
    childRole     := rec.childRole
    roleManifest  := rm
    workDir       := rec.workDir
    isTempEmpty   := rec.isTempEmpty
    backend       := rec.backend
    adapterExe    := []
  }
  { resolved := rb
    live     := { childFd := rec.childFd, ipcFd := rec.ipcFd, rdr := { fd := rec.ipcFd }, dirPath := rec.workDir } }

private def unmountCheckpointRawFree (ckptSock : Bytes) (listenFd childFd pipeWFd : Fd) : FreeSys CoreCaps Unit := do
  if pipeWFd > 2 then
    let _ ← FreeSys.call (PolyOp.release (.fd pipeWFd)).toSys hIo
    pure ()
  if childFd > 2 then
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild childFd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap childFd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd childFd)).toSys hIo
    pure ()
  if listenFd > 2 then
    let _ ← FreeSys.call (PolyOp.release (.fd listenFd)).toSys hIo
    pure ()
  if !ckptSock.isEmpty then
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none ckptSock false))).toSys hFs
    pure ()

private def mountJobCheckpointFree (cfg : OrchRuntimeCfg) (workDir : Bytes) :
    FreeSys CoreCaps (Bytes × Bytes × Bytes × Fd × Fd × Fd) := do
  if !cfg.enableCheckpoint || cfg.orchBin.isEmpty then
    return ([], [], [], 0, 0, 0)
  else
    let ckptDir := joinPath workDir (utf8 ".node/checkpoint")
    let _ ← mkdirIfMissingFree ckptDir
    match ← mintCheckpointKeysFree with
    | .error _ => return ([], [], [], 0, 0, 0)
    | .ok keys =>
      let pipeRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
      let (pR?, pW) : Option Fd × Fd :=
        match pipeRes with
        | .ok (pr, pw) => (some pr, pw)
        | _            => (none, 0)
      let iCfg := mkCheckpointIslandConfig cfg.orchBin [(checkpointServiceId, .alwaysOn)] keys pR?
      let mRes ← mountCheckpointServerFree iCfg ckptDir
      if let some pr := pR? then
        let _ ← FreeSys.call (PolyOp.release (.fd pr)).toSys hIo
      match mRes with
      | .error _ =>
        if pW > 2 then let _ ← FreeSys.call (PolyOp.release (.fd pW)).toSys hIo
        return ([], [], [], 0, 0, 0)
      | .ok srvH =>
        return (srvH.sockPath, keys.reportKey, keys.auditKey, srvH.listenFd, srvH.childFd?.getD 0, pW)

/-- Supervise a running async job's `alwaysOn` `CheckpointServer` (fixes B4):
    if `ckptChildFd` exited unexpectedly, respawn up to 2 times inheriting `ckptListenFd`,
    else close `ckptListenFd` + unlink `ckptSock` so queued callers fail fast (0 deadlocks). -/
private def superviseJobCkptFree (cfg : OrchRuntimeCfg) (j : AsyncJobRecord) :
    FreeSys CoreCaps (AsyncJobRecord × Bool) := do
  if j.ckptChildFd <= 2 then
    return (j, false)
  else
    let rr : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap j.ckptChildFd true)).toSys hProc
    match rr with
    | .ok (some _) | .err .ECHILD =>
      let _ ← FreeSys.call (PolyOp.release (.fd j.ckptChildFd)).toSys hIo
      if j.ckptPipeWFd > 2 then
        let _ ← FreeSys.call (PolyOp.release (.fd j.ckptPipeWFd)).toSys hIo
      if j.ckptRestarts < 2 && j.ckptListenFd > 2 && !cfg.orchBin.isEmpty && !j.ckptReportKey.isEmpty then
        let pipeRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
        let (pR?, pW) : Option Fd × Fd :=
          match pipeRes with
          | .ok (pr, pw) => (some pr, pw)
          | _            => (none, 0)
        let ckptDir := joinPath j.workDir (utf8 ".node/checkpoint")
        let keys : CheckpointKeys := { reportKey := j.ckptReportKey, auditKey := j.ckptAuditKey }
        let iCfg := mkCheckpointIslandConfig cfg.orchBin [(checkpointServiceId, .alwaysOn)] keys pR?
        let spec := iCfg.mkServerSpec checkpointServiceId ckptDir j.ckptListenFd none
        let spRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        if let some pr := pR? then
          let _ ← FreeSys.call (PolyOp.release (.fd pr)).toSys hIo
        match spRes with
        | .ok newCfd =>
          return ({ j with ckptChildFd := newCfd, ckptPipeWFd := pW, ckptRestarts := j.ckptRestarts + 1 }, true)
        | _ =>
          if pW > 2 then let _ ← FreeSys.call (PolyOp.release (.fd pW)).toSys hIo
          unmountCheckpointRawFree j.ckptSock j.ckptListenFd 0 0
          return ({ j with ckptSock := [], ckptListenFd := 0, ckptChildFd := 0, ckptPipeWFd := 0, ckptRestarts := j.ckptRestarts + 1 }, true)
      else
        unmountCheckpointRawFree j.ckptSock j.ckptListenFd 0 0
        return ({ j with ckptSock := [], ckptListenFd := 0, ckptChildFd := 0, ckptPipeWFd := 0, ckptRestarts := j.ckptRestarts + 1 }, true)
    | _ =>
      return (j, false)

private def abortOneJobMachine (hostNodeDir : Bytes) (rec : AsyncJobRecord)
    (newStatus reason : Bytes) :=
  (PosixMachine.ofFree (A := Nat) do
    if rec.ipcFd > 2 then
      let _ ← FreeSys.call (PolyOp.release (.sockHalf rec.ipcFd true true)).toSys hNet
      pure ()
    if rec.childFd > 2 then
      let _ ← FreeSys.call (PolyOp.await (.poll [{ fd := rec.childFd, events := 1 }] (some 250) false)).toSys hIo
      let _ ← FreeSys.call (PolyOp.mutate (.signalChild rec.childFd 9 true)).toSys hProc
      let _ ← FreeSys.call (PolyOp.observe (.childReap rec.childFd false)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd rec.childFd)).toSys hIo
      pure ()
    if rec.ipcFd > 2 then
      let _ ← FreeSys.call (PolyOp.release (.fd rec.ipcFd)).toSys hIo
      pure ()
    unmountCheckpointRawFree rec.ckptSock rec.ckptListenFd rec.ckptChildFd rec.ckptPipeWFd
    readClockMsFree
  ).bind fun nowMs =>
    (PosixMachine.doneOr (A := Unit) <|
      if rec.isTempEmpty && !rec.workDir.isEmpty then .inr (rmTreeMachine rec.workDir)
      else .inl ()
    ).bind fun () =>
      let updated : AsyncJobRecord := {
        rec with
        status         := newStatus
        childFd        := 0
        ipcFd          := 0
        ckptListenFd   := 0
        ckptChildFd    := 0
        ckptPipeWFd    := 0
        endMs          := nowMs
        outcomeSummary := sanitizeSingleLine reason
      }
      (saveAsyncJobMachine hostNodeDir updated).map fun _ => updated

/-- Non-blocking readiness check (fixes B4 partial-write freeze):
    triggers finalization ONLY when `childFd` exited OR `ipcFd` has `POLLHUP`/`POLLERR` (`mask &&& 24 != 0`),
    never on a mid-write `POLLIN` while the child is still running. -/
private def checkJobReadyNonBlockFree (rec : AsyncJobRecord) : FreeSys CoreCaps Bool := do
  let reqs : List PollReq := [
    { fd := rec.ipcFd, events := 1 },
    { fd := rec.childFd, events := 1 }
  ]
  let pRes : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll reqs (some 0) false)).toSys hIo
  match pRes with
  | .ok (mIpc :: mChild :: _) => return (mChild != 0) || ((mIpc &&& 24) != 0)
  | _                         => return false

/-- Finalize a finished async job: reap adapter receipt & `pidfd`, persist session,
    independently verify witness via `lojita-kerneld` and seal monotonic `.node/ledger`,
    clean up ephemeral temp dir, and update `.node/jobs/<jobId>.kv`. -/
private def finalizeFinishedJobMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (rec : AsyncJobRecord) :=
  let br := toLiveSysBranch rec
  (reapSysBranchMachine br).bind fun receipt =>
    (persistBranchSessionMachine br receipt.sessionRef).bind fun () =>
      (loadNodeStateMachine hostNodeDir).bind fun hostSt =>
        (PosixMachine.ofFree readClockMsFree).bind fun nowMs =>
          (PosixMachine.doneOr (A := Bytes × Bytes × Bool) <|
            match (nodeCoalg.step hostSt (.checkDispatchGate rec.taskKey [])).1 with
            | .alreadySolved sSeal =>
              .inl (utf8 "superseded",
                utf8 "SUPERSEDED_BY_SOLVED mod=" ++ sSeal.modName ++ utf8 " snap=" ++ sSeal.snapHash,
                false)
            | .blockedByRefutation _ rSeal =>
              .inl (utf8 "superseded",
                utf8 "SUPERSEDED_BY_REFUTED mod=" ++ rSeal.modName ++ utf8 " snap=" ++ rSeal.snapHash,
                false)
            | .allowed =>
              .inr <|
                (verifyAndRecordBranchMachine cfg hostNodeDir rec.taskKey [] br [] hostSt receipt).map fun stepR =>
                  match stepR with
                  | .inl (_, _, errMsg) =>
                    (utf8 "failed",
                     utf8 "FAILED: " ++ (if errMsg.isEmpty then utf8 "VERIFICATION_FAILED" else errMsg),
                     false)
                  | .inr (_, outcome) =>
                    match outcome with
                    | .wonSolved _ _ _ => (utf8 "won_solved", trimBytes (formatSysRaceOutcome outcome), true)
                    | .wonRefuted _ _ _ => (utf8 "won_refuted", trimBytes (formatSysRaceOutcome outcome), true)
                    | _ => (utf8 "failed", trimBytes (formatSysRaceOutcome outcome), false)
          ).bind fun (newStatus, summary, didWin) =>
            (PosixMachine.ofFree (unmountCheckpointRawFree rec.ckptSock rec.ckptListenFd rec.ckptChildFd rec.ckptPipeWFd)).bind fun () =>
              (PosixMachine.doneOr (A := Unit) <|
                if rec.isTempEmpty && !rec.workDir.isEmpty then .inr (rmTreeMachine rec.workDir)
                else .inl ()
              ).bind fun () =>
                let updated : AsyncJobRecord := {
                  rec with
                  status         := newStatus
                  childFd        := 0
                  ipcFd          := 0
                  ckptListenFd   := 0
                  ckptChildFd    := 0
                  ckptPipeWFd    := 0
                  endMs          := nowMs
                  outcomeSummary := sanitizeSingleLine summary
                }
                (saveAsyncJobMachine hostNodeDir updated).map fun _ => (updated, didWin)

private def replaceJobById (jobs : List AsyncJobRecord) (upd : AsyncJobRecord) : List AsyncJobRecord :=
  jobs.map fun j => if j.jobId == upd.jobId then upd else j

/-- Preempt all OTHER currently running jobs sharing the exact same `taskKey` as a newly verified winner. -/
private def preemptSameTaskSiblingsMachine (hostNodeDir : Bytes) (myPid : Nat)
    (winner : AsyncJobRecord) (allJobs : List AsyncJobRecord) :=
  let victims := allJobs.filter fun j =>
    isJobLiveHere myPid j && j.taskKey == winner.taskKey && j.jobId != winner.jobId
  loopM (victims, allJobs, ([] : List AsyncJobRecord)) fun (rem, curAll, abortedAcc) =>
    PosixMachine.doneOr (A := (List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord) ⊕
                              (List AsyncJobRecord × List AsyncJobRecord)) <|
      match rem with
      | [] => .inl (.inr (curAll, abortedAcc.reverse))
      | v :: vs =>
        .inr <|
          (abortOneJobMachine hostNodeDir v (utf8 "aborted")
            (utf8 "PREEMPTED_BY_WINNER:" ++ winner.jobId)).map fun upd =>
            .inl (vs, replaceJobById curAll upd, upd :: abortedAcc)

private def matchesFilter (filterIds : List Bytes) (j : AsyncJobRecord) : Bool :=
  filterIds.isEmpty || filterIds.contains j.jobId

private def isDeadlineExceeded (j : AsyncJobRecord) (nowMs : Nat) : Bool :=
  j.deadlineMs > 0 && nowMs >= j.deadlineMs

/-- Sweep a list of target jobs once non-blockingly: expire explicitly deadline-bounded jobs,
    finalize any ready jobs via `lojita-kerneld`, and optionally preempt same-`taskKey` siblings on win. -/
private def sweepReadyJobsMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes) (myPid : Nat)
    (filterIds : List Bytes) (abortSameTaskOnWin : Bool) (allJobs0 : List AsyncJobRecord) :=
  let targets := allJobs0.filter fun j => isJobLiveHere myPid j && matchesFilter filterIds j
  let StepOut :=
    (List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord) ⊕
    (List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord)
  loopM (targets, allJobs0, ([] : List AsyncJobRecord), ([] : List AsyncJobRecord))
    fun (rem, curAll, doneAcc, preemptAcc) =>
      PosixMachine.doneOr (A := StepOut) <|
        match rem with
        | [] => .inl (.inr (curAll, doneAcc.reverse, preemptAcc.reverse))
        | cand :: rest =>
          -- Re-fetch latest state from `curAll` in case an earlier winner already preempted `cand`!
          match curAll.find? (fun j => j.jobId == cand.jobId) with
          | none => .inl (.inl (rest, curAll, doneAcc, preemptAcc))
          | some j =>
            if !isJobLiveHere myPid j then
              .inl (.inl (rest, curAll, doneAcc, preemptAcc))
            else
              .inr <|
                (PosixMachine.ofFree (A := AsyncJobRecord × Bool × Nat × Bool) do
                  let (jSup, ckptChanged) ← superviseJobCkptFree cfg j
                  let nowMs ← readClockMsFree
                  if isDeadlineExceeded jSup nowMs then
                    return (jSup, ckptChanged, nowMs, true)
                  else
                    let rdy ← checkJobReadyNonBlockFree jSup
                    return (jSup, ckptChanged, nowMs, rdy)
                ).bind fun (jSup, ckptChanged, nowMs, shouldHandle) =>
                  let curAll0 := if ckptChanged then replaceJobById curAll jSup else curAll
                  (PosixMachine.doneOr (A := Unit) <|
                    if ckptChanged && !shouldHandle then .inr ((saveAsyncJobMachine hostNodeDir jSup).map fun _ => ())
                    else .inl ()
                  ).bind fun () =>
                    PosixMachine.doneOr (A := StepOut) <|
                      if !shouldHandle then
                        .inl (.inl (rest, curAll0, doneAcc, preemptAcc))
                      else if isDeadlineExceeded jSup nowMs then
                        .inr <|
                          eitherMachine <| .inl <|
                            (abortOneJobMachine hostNodeDir jSup (utf8 "timeout")
                              (utf8 "JOB_TIMEOUT_EXCEEDED")).map fun upd =>
                              .inl (rest, replaceJobById curAll0 upd, upd :: doneAcc, preemptAcc)
                      else
                        .inr <|
                          eitherMachine <| .inr <|
                            (finalizeFinishedJobMachine cfg hostNodeDir jSup).bind fun (upd, didWin) =>
                              let curAll1 := replaceJobById curAll0 upd
                              PosixMachine.doneOr (A := StepOut) <|
                                if didWin && abortSameTaskOnWin then
                                  .inr <|
                                    (preemptSameTaskSiblingsMachine hostNodeDir myPid upd curAll1).map fun (curAll2, preList) =>
                                      .inl (rest, curAll2, upd :: doneAcc, preList ++ preemptAcc)
                                else
                                  .inl (.inl (rest, curAll1, upd :: doneAcc, preemptAcc))

private def loadMaxConcurrencyMachine (cfg : OrchRuntimeCfg) :=
  PosixMachine.doneOr (A := Nat) <|
    if cfg.closureHash.isEmpty then .inl 4
    else
      let cDir := activeClosureDir cfg.workspace cfg.closureHash
      .inr <|
        (loadClosureManifestMachine cDir).map fun r =>
          match r with
          | .ok cm => if cm.maxConcurrency == 0 then 4 else cm.maxConcurrency
          | .error _ => 4

private def formatJobsReportMachine (hostNodeDir : Bytes) (myPid maxConc : Nat)
    (header : Bytes) (jobs : List AsyncJobRecord) (includeCompleted : Bool) :=
  let visible :=
    if includeCompleted then jobs
    else jobs.filter (isJobLiveHere myPid)
  (PosixMachine.ofFree (A := Bytes) do
    let nowMs ← readClockMsFree
    let rec go (rem : List AsyncJobRecord) (acc : List Bytes) : FreeSys CoreCaps (List Bytes) :=
      match rem with
      | [] => return acc.reverse
      | j :: js => do
        if isJobLiveHere myPid j then
          let tel ← inspectRunningTelemetryFree j nowMs
          go js (formatJobLine j tel :: acc)
        else
          go js (formatJobLine j :: acc)
    let lines ← go visible []
    let runningCnt := (jobs.filter (isJobLiveHere myPid)).length
    let doneCnt := jobs.length - runningCnt
    let summaryLine :=
      header ++
      utf8 " active=" ++ natToBytes runningCnt ++ utf8 "/" ++ natToBytes maxConc ++
      utf8 " completed=" ++ natToBytes doneCnt
    let body :=
      if lines.isEmpty then summaryLine ++ utf8 "\n(no matching jobs)\n"
      else summaryLine ++ [10] ++ joinLines lines ++ [10]
    return body
  )

/- ## 4. Public Entry 1: `spawnAsyncJobMachine` (`lojita_node_spawn`) -/

/-- Non-blocking child node spawn: validates ledger gate, role delegation, `maxConcurrency`,
    and `.res` directory ownership, spawns the isolated adapter/child process group,
    persists handle metadata in `.node/jobs/<jobId>.kv`, and returns `jobId` in milliseconds. -/
private def spawnAsyncJobMachineRaw (cfg : OrchRuntimeCfg) (hostNodeDir taskKey promptBytes : Bytes)
    (premises globalDeps : List Bytes) (branch : SysBranchSpec) :=
  (PosixMachine.ofFree (ensureNodeDirsFree hostNodeDir)).bind fun dirRes =>
    PosixMachine.doneOr (A := ToolOutcome) <|
      match dirRes with
      | .error _ => .inl (ToolOutcome.errStr "HOST_NODE_DIR_FAILED")
      | .ok () =>
        .inr <|
          (loadNodeStateMachine hostNodeDir).bind fun hostSt =>
            PosixMachine.doneOr (A := ToolOutcome) <|
              match (nodeCoalg.step hostSt (.checkDispatchGate taskKey premises)).1 with
              | .blockedByRefutation rKey rSeal =>
                .inl (ToolOutcome.ok (formatSysRaceOutcome (.blockedByRefutation rKey rSeal)))
              | .alreadySolved sSeal =>
                .inl (ToolOutcome.ok (formatSysRaceOutcome (.alreadySolved sSeal)))
              | .allowed =>
                .inr <|
                  (loadParentRoleManifestMachine cfg).bind fun pRoleRes =>
                    PosixMachine.doneOr (A := ToolOutcome) <|
                      match pRoleRes with
                      | .error e => .inl (ToolOutcome.err e)
                      | .ok parentRole? =>
                        .inr <|
                          (resolveSingleBranchMachine cfg hostNodeDir parentRole? 0 branch).bind fun resB =>
                            PosixMachine.doneOr (A := ToolOutcome) <|
                              match resB with
                              | .error e => .inl (ToolOutcome.err e)
                              | .ok (true, rbBad) =>
                                .inl (ToolOutcome.err (utf8 "ROLE_DELEGATION_DENIED: " ++ rbBad.childRole))
                              | .ok (false, rb0) =>
                                .inr <|
                                  (loadClosureManifestMachine rb0.closureDir).bind fun cmRes =>
                                    let maxConc :=
                                      match cmRes with
                                      | .ok cm => if cm.maxConcurrency == 0 then 4 else cm.maxConcurrency
                                      | .error _ => 4
                                    (loadAndReconcileJobsMachine hostNodeDir).bind fun (myPid, nowMs, jobs) =>
                                      let active := jobs.filter (isJobLiveHere myPid)
                                      PosixMachine.doneOr (A := ToolOutcome) <|
                                        if active.length >= maxConc then
                                          .inl (ToolOutcome.err (
                                            utf8 "MAX_CONCURRENCY_REACHED active=" ++ natToBytes active.length ++
                                            utf8 " max=" ++ natToBytes maxConc ++
                                            utf8 " (call lojita_node_wait or lojita_node_abort to free a slot)"))
                                        else
                                          let busyPersist :=
                                            if rb0.isTempEmpty then none
                                            else active.find? (fun j => j.workDir == rb0.workDir)
                                          match busyPersist with
                                          | some holder =>
                                            .inl (ToolOutcome.err (
                                              utf8 "NODE_DIR_BUSY: directory already owned by active job " ++
                                              holder.jobId ++ utf8 " (use a disjoint nodeRel or kind=\"empty\")"))
                                          | none =>
                                            .inr <|
                                              (PosixMachine.ofFree readClockNsFree).bind fun nsStamp =>
                                                let jid :=
                                                  utf8 "job_" ++ sanitizeIdToken taskKey ++
                                                  utf8 "_" ++ natToBytes (nsStamp % 1000000000) ++
                                                  utf8 "_" ++ natToBytes active.length
                                                let effWorkDir :=
                                                  if rb0.isTempEmpty then
                                                    joinPath hostNodeDir (utf8 ".node/tmp/" ++ jid)
                                                  else rb0.workDir
                                                let promptPath := joinPath effWorkDir (utf8 ".node/wake_prompt.txt")
                                                let rb : ResolvedBranch := {
                                                  rb0 with
                                                  workDir := effWorkDir
                                                  spec    := { rb0.spec with promptFile := promptPath }
                                                }
                                                (PosixMachine.ofFree (ensureNodeDirsFree effWorkDir)).bind fun wDirRes =>
                                                  PosixMachine.doneOr (A := ToolOutcome) <|
                                                    match wDirRes with
                                                    | .error _ => .inl (ToolOutcome.err (utf8 "ENSURE_CHILD_DIR_FAILED: " ++ effWorkDir))
                                                    | .ok () =>
                                                      .inr <|
                                                        (writeFileBytesMachine promptPath promptBytes 0o644).bind fun wPrRes =>
                                                          PosixMachine.doneOr (A := ToolOutcome) <|
                                                            match wPrRes with
                                                            | .error _ => .inl (ToolOutcome.errStr "WRITE_SPAWN_PROMPT_FAILED")
                                                            | .ok () =>
                                                              .inr <|
                                                                (PosixMachine.doneOr (A := Bytes) <|
                                                                  if rb.isTempEmpty || rb.spec.mode != utf8 "resume" then .inl []
                                                                  else .inr ((loadNodeStateMachine effWorkDir).map (·.sessionRef))
                                                                ).bind fun sesRef =>
                                                                  (PosixMachine.ofFree (A := Except Bytes (LiveSysBranch × Bytes × Bytes × Bytes × Fd × Fd × Fd)) do
                                                                    let (ckptSock, reportKey, auditKey, ckptLfd, ckptCfd, ckptPw) ← mountJobCheckpointFree cfg effWorkDir
                                                                    match ← spawnSysAdapterFree cfg taskKey globalDeps rb sesRef ckptSock reportKey with
                                                                    | .error e =>
                                                                      unmountCheckpointRawFree ckptSock ckptLfd ckptCfd ckptPw
                                                                      return .error e
                                                                    | .ok liveBr =>
                                                                      return .ok (liveBr, ckptSock, reportKey, auditKey, ckptLfd, ckptCfd, ckptPw)
                                                                  ).bind fun spRes =>
                                                                    PosixMachine.doneOr (A := ToolOutcome) <|
                                                                      match spRes with
                                                                      | .error e => .inl (ToolOutcome.err e)
                                                                      | .ok (liveBr, ckptSock, reportKey, auditKey, ckptLfd, ckptCfd, ckptPw) =>
                                                                        let hardTimeoutMs := cfg.timeoutOverride?.getD 0
                                                                        let effDeadlineMs := if hardTimeoutMs == 0 then 0 else nowMs + hardTimeoutMs
                                                                        let allDeps := dedupBytes ((globalDeps ++ rb.spec.deps).map (resolveAbs cfg.workspace))
                                                                        let jobRec : AsyncJobRecord := {
                                                                          jobId             := jid
                                                                          hostPid           := myPid
                                                                          status            := utf8 "running"
                                                                          taskKey           := taskKey
                                                                          branchName        := rb.spec.name
                                                                          branchMode        := rb.spec.role
                                                                          childRole         := rb.childRole
                                                                          targetClosure     := rb.targetClosure
                                                                          closureDir        := rb.closureDir
                                                                          workDir           := effWorkDir
                                                                          isTempEmpty       := rb.isTempEmpty
                                                                          backend           := rb.backend
                                                                          sessionMode       := rb.spec.mode
                                                                          specFile          := rb.spec.specFile
                                                                          specGoalConst     := rb.spec.specGoalConst
                                                                          witness           := rb.spec.witness
                                                                          deps              := allDeps
                                                                          mathSysMod        := rb.roleManifest.mathSysMod
                                                                          mathSysDecl       := rb.roleManifest.mathSysDecl
                                                                          worldPreludeFiles := rb.roleManifest.worldPreludeFiles
                                                                          childFd           := liveBr.live.childFd
                                                                          ipcFd             := liveBr.live.ipcFd
                                                                          ckptSock          := ckptSock
                                                                          ckptReportKey     := reportKey
                                                                          ckptAuditKey      := auditKey
                                                                          ckptListenFd      := ckptLfd
                                                                          ckptChildFd       := ckptCfd
                                                                          ckptPipeWFd       := ckptPw
                                                                          startMs           := nowMs
                                                                          deadlineMs        := effDeadlineMs
                                                                        }
                                                                        .inr <|
                                                                          (saveAsyncJobMachine hostNodeDir jobRec).map fun _ =>
                                                                            let kindTag := if rb.isTempEmpty then utf8 "empty" else utf8 "persist"
                                                                            let timeoutTag :=
                                                                              if hardTimeoutMs == 0 then utf8 "none"
                                                                              else natToBytes hardTimeoutMs
                                                                            let ckptTag :=
                                                                              if !ckptSock.isEmpty && !auditKey.isEmpty then
                                                                                utf8 " checkpointSock=" ++ ckptSock ++ utf8 " auditKey=" ++ auditKey
                                                                              else []
                                                                            ToolOutcome.ok (
                                                                              utf8 "SPAWNED jobId=" ++ jid ++
                                                                              utf8 " taskKey=" ++ taskKey ++
                                                                              utf8 " branch=" ++ rb.spec.name ++
                                                                              utf8 " mode=" ++ rb.spec.role ++
                                                                              utf8 " role=" ++ rb.childRole ++
                                                                              utf8 " kind=" ++ kindTag ++
                                                                              utf8 " active=" ++ natToBytes (active.length + 1) ++
                                                                              utf8 "/" ++ natToBytes maxConc ++
                                                                              utf8 " timeoutMs=" ++ timeoutTag ++
                                                                              ckptTag ++ [10])

/-- Opaque nominal state wrapper for `spawnAsyncJobMachine` (keeps assembled MCP state trees flat). -/
inductive SpawnJobState where
  | mk (inner : stateOf (spawnAsyncJobMachineRaw { workspace := [], kernelSock := [], casDir := [], orchBin := [], assemblerBin := [], closureHash := [] } [] [] [] [] [] {}))

/-- Non-blocking child node spawn: validates ledger gate, role delegation, `maxConcurrency`,
    and `.res` directory ownership, spawns the isolated adapter/child process group,
    persists handle metadata in `.node/jobs/<jobId>.kv`, and returns `jobId` in milliseconds. -/
def spawnAsyncJobMachine (cfg : OrchRuntimeCfg) (hostNodeDir taskKey promptBytes : Bytes)
    (premises globalDeps : List Bytes) (branch : SysBranchSpec) :
    PosixMachine CoreCaps SpawnJobState ToolOutcome :=
  boxMachine SpawnJobState.mk (fun | .mk x => x)
    (spawnAsyncJobMachineRaw cfg hostNodeDir taskKey promptBytes premises globalDeps branch)

/- ## 5. Public Entry 2: `pollAsyncJobsMachine` (`lojita_node_poll`) -/

private def pollAsyncJobsMachineRaw (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (filterIds : List Bytes) (includeCompleted abortSameTaskOnWin : Bool) :=
  (loadMaxConcurrencyMachine cfg).bind fun maxConc =>
    (loadAndReconcileJobsMachine hostNodeDir).bind fun (myPid, _, jobs0) =>
      (sweepReadyJobsMachine cfg hostNodeDir myPid filterIds abortSameTaskOnWin jobs0).bind
        fun (jobs1, newlyDone, preempted) =>
          let filtered := jobs1.filter (matchesFilter filterIds)
          let hdr :=
            utf8 "=== NODE POLL === newlyCompleted=" ++ natToBytes newlyDone.length ++
            utf8 " preemptedSiblings=" ++ natToBytes preempted.length
          (formatJobsReportMachine hostNodeDir myPid maxConc hdr filtered includeCompleted).map ToolOutcome.ok

/-- Opaque nominal state wrapper for `pollAsyncJobsMachine`. -/
inductive PollJobState where
  | mk (inner : stateOf (pollAsyncJobsMachineRaw { workspace := [], kernelSock := [], casDir := [], orchBin := [], assemblerBin := [], closureHash := [] } [] [] true true))

/-- Non-blocking poll over async child jobs: reaps & kernel-verifies any completed jobs,
    enforces per-job deadlines, optionally preempts same-`taskKey` siblings on win, and
    returns fresh live progress telemetry for all still-running jobs (`0` blocking wait). -/
def pollAsyncJobsMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (filterIds : List Bytes) (includeCompleted abortSameTaskOnWin : Bool) :
    PosixMachine CoreCaps PollJobState ToolOutcome :=
  boxMachine PollJobState.mk (fun | .mk x => x)
    (pollAsyncJobsMachineRaw cfg hostNodeDir filterIds includeCompleted abortSameTaskOnWin)

/- ## 6. Public Entry 3: `waitAsyncJobsMachine` (`lojita_node_wait`) -/

private def minJobDeadline (jobs : List AsyncJobRecord) (fallback : Nat) : Nat :=
  jobs.foldl (fun acc j => if j.deadlineMs > 0 && j.deadlineMs < acc then j.deadlineMs else acc) fallback

private def buildWaitPollReqs (jobs : List AsyncJobRecord) : List PollReq :=
  jobs.foldl (fun acc j =>
    let ckptReq : List PollReq := if j.ckptChildFd > 2 then [{ fd := j.ckptChildFd, events := 1 }] else []
    acc ++ [{ fd := j.childFd, events := 1 }] ++ ckptReq) []

private def waitAsyncJobsMachineRaw (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (filterIds : List Bytes) (waitAll : Bool) (timeoutMs : Nat) (abortSameTaskOnWin : Bool) :=
  let effWaitMs := if timeoutMs == 0 then 60000 else min timeoutMs 600000
  (loadMaxConcurrencyMachine cfg).bind fun maxConc =>
    (loadAndReconcileJobsMachine hostNodeDir).bind fun (myPid, startMs, jobs0) =>
      let waitDeadline := startMs + effWaitMs
      let LoopSt := Bool × List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord
      let LoopRes := Nat × List AsyncJobRecord × List AsyncJobRecord × List AsyncJobRecord
      (loopM (true, jobs0, ([] : List AsyncJobRecord), ([] : List AsyncJobRecord))
        fun (firstPass, curJobs, doneAcc, preAcc) =>
          let curActive := curJobs.filter fun j => isJobLiveHere myPid j && matchesFilter filterIds j
          PosixMachine.doneOr (A := LoopSt ⊕ LoopRes) <|
            if curActive.isEmpty then
              .inl (.inr (if doneAcc.isEmpty then 0 else 1, curJobs, doneAcc, preAcc))
            else if !firstPass && !waitAll && !doneAcc.isEmpty then
              .inl (.inr (1, curJobs, doneAcc, preAcc))
            else
              .inr <|
                (PosixMachine.ofFree (A := Bool) do
                  if firstPass then
                    return false
                  else
                    let nowMs ← readClockMsFree
                    if nowMs >= waitDeadline then
                      return true
                    else
                      let nextWake := minJobDeadline curActive waitDeadline
                      let pollMs :=
                        if nextWake <= nowMs then 1
                        else min (nextWake - nowMs) (waitDeadline - nowMs)
                      let reqs := buildWaitPollReqs curActive
                      let _ ← FreeSys.call (PolyOp.await (.poll reqs (some pollMs) false)).toSys hIo
                      return false
                ).bind fun timedOut =>
                  PosixMachine.doneOr (A := LoopSt ⊕ LoopRes) <|
                    if timedOut then
                      .inl (.inr (2, curJobs, doneAcc, preAcc))
                    else
                      .inr <|
                        (sweepReadyJobsMachine cfg hostNodeDir myPid filterIds abortSameTaskOnWin curJobs).map
                          fun (nextJobs, newlyDone, newlyPre) =>
                            let allDone := doneAcc ++ newlyDone
                            let allPre := preAcc ++ newlyPre
                            let remActive := nextJobs.filter fun j =>
                              isJobLiveHere myPid j && matchesFilter filterIds j
                            if remActive.isEmpty then
                              Sum.inr (if allDone.isEmpty then 0 else 1, nextJobs, allDone, allPre)
                            else if !waitAll && !allDone.isEmpty then
                              Sum.inr (1, nextJobs, allDone, allPre)
                            else
                              Sum.inl (false, nextJobs, allDone, allPre)
      ).bind fun (tagCode, finalJobs, finalDone, finalPre) =>
        let tag :=
          if tagCode == 0 then utf8 "=== NODE WAIT (NO_ACTIVE_JOBS) ==="
          else if tagCode == 2 then utf8 "=== NODE WAIT (WAIT_TIMEOUT_STILL_RUNNING) ==="
          else utf8 "=== NODE WAIT (DONE) ==="
        let hdr :=
          tag ++
          utf8 " completed=" ++ natToBytes finalDone.length ++
          utf8 " preemptedSiblings=" ++ natToBytes finalPre.length
        let filtered := finalJobs.filter (matchesFilter filterIds)
        (formatJobsReportMachine hostNodeDir myPid maxConc hdr filtered true).map ToolOutcome.ok

/-- Opaque nominal state wrapper for `waitAsyncJobsMachine`. -/
inductive WaitJobState where
  | mk (inner : stateOf (waitAsyncJobsMachineRaw { workspace := [], kernelSock := [], casDir := [], orchBin := [], assemblerBin := [], closureHash := [] } [] [] false 0 true))

/-- Multiplexed `ppoll` wait over async child jobs (`waitMode = "any"` or `"all"`).
    On `timeoutMs` expiry, returns `WAIT_TIMEOUT_STILL_RUNNING` with live telemetry WITHOUT
    killing still-running jobs — giving the parent control to inspect, spawn parallel
    `refute`/alternative unsticking branches, or explicitly `abort`. -/
def waitAsyncJobsMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (filterIds : List Bytes) (waitAll : Bool) (timeoutMs : Nat) (abortSameTaskOnWin : Bool) :
    PosixMachine CoreCaps WaitJobState ToolOutcome :=
  boxMachine WaitJobState.mk (fun | .mk x => x)
    (waitAsyncJobsMachineRaw cfg hostNodeDir filterIds waitAll timeoutMs abortSameTaskOnWin)

/- ## 7. Public Entry 4: `abortAsyncJobsMachine` (`lojita_node_abort`) -/

private def readChildLedgerSummaryFree (workDir : Bytes) : FreeSys CoreCaps Bytes := do
  let lp := joinPath workDir (utf8 ".node/ledger")
  let sz ← statSizeFree lp
  if sz == 0 then return []
  else
    let flags : OpenFlags := { access := .readOnly, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none lp flags 0)).toSys hFs with
    | .ok fd =>
      let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 4096 none)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      match r with
      | .ok ba =>
        let lines := (splitByte 10 ba.data.toList).filter fun l => !(trimBytes l).isEmpty
        return utf8 " salvagedLedgerEntries=" ++ natToBytes lines.length
      | _ => return []
    | _ => return []

private def abortAsyncJobsMachineRaw (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (targetIds : List Bytes) (abortAll : Bool) (reason : Bytes) :=
  PosixMachine.doneOr (A := ToolOutcome) <|
    if targetIds.isEmpty && !abortAll then
      .inl (ToolOutcome.errStr "MISSING_ARG: specify non-empty jobIds or set all=true")
    else
      .inr <|
        (loadMaxConcurrencyMachine cfg).bind fun maxConc =>
          (loadAndReconcileJobsMachine hostNodeDir).bind fun (myPid, _, jobs0) =>
            let effReason := if reason.isEmpty then utf8 "ABORTED_BY_PARENT" else reason
            let targets := jobs0.filter fun j =>
              isJobLiveHere myPid j && (abortAll || targetIds.contains j.jobId)
            let StepOut :=
              (List AsyncJobRecord × List AsyncJobRecord × List Bytes) ⊕
              (List AsyncJobRecord × List Bytes)
            (loopM (targets, jobs0, ([] : List Bytes)) fun (rem, curAll, reportAcc) =>
              PosixMachine.doneOr (A := StepOut) <|
                match rem with
                | [] => .inl (.inr (curAll, reportAcc.reverse))
                | j :: js =>
                  .inr <|
                    (abortOneJobMachine hostNodeDir j (utf8 "aborted") effReason).bind fun upd =>
                      (PosixMachine.ofFree (A := Bytes) do
                        if upd.isTempEmpty then return []
                        else readChildLedgerSummaryFree upd.workDir
                      ).map fun salvageNote =>
                        .inl (js, replaceJobById curAll upd, (formatJobLine upd salvageNote) :: reportAcc)
            ).map fun (jobs1, abortedLines) =>
              let remainingRunning := (jobs1.filter (isJobLiveHere myPid)).length
              let hdr :=
                utf8 "=== NODE ABORT === aborted=" ++ natToBytes abortedLines.length ++
                utf8 " remainingActive=" ++ natToBytes remainingRunning ++
                utf8 "/" ++ natToBytes maxConc
              let body :=
                if abortedLines.isEmpty then hdr ++ utf8 "\n(no matching running jobs)\n"
                else hdr ++ [10] ++ joinLines abortedLines ++ [10]
              ToolOutcome.ok body

/-- Opaque nominal state wrapper for `abortAsyncJobsMachine`. -/
inductive AbortJobState where
  | mk (inner : stateOf (abortAsyncJobsMachineRaw { workspace := [], kernelSock := [], casDir := [], orchBin := [], assemblerBin := [], closureHash := [] } [] [] false []))

/-- Explicitly abort one or more running async child jobs (or all running jobs if `abortAll = true`):
    atomically sends `-SIGKILL` to each child's process group, reaps its `pidfd`, closes IPC descriptors,
    removes ephemeral sandboxes, and reports any salvaged ledger entries from persistent child dirs. -/
def abortAsyncJobsMachine (cfg : OrchRuntimeCfg) (hostNodeDir : Bytes)
    (targetIds : List Bytes) (abortAll : Bool) (reason : Bytes) :
    PosixMachine CoreCaps AbortJobState ToolOutcome :=
  boxMachine AbortJobState.mk (fun | .mk x => x)
    (abortAsyncJobsMachineRaw cfg hostNodeDir targetIds abortAll reason)

private def lookupActiveJobCheckpointMachineRaw (hostNodeDir targetWorkDir : Bytes) :=
  (loadAndReconcileJobsMachine hostNodeDir).map fun (myPid, _, jobs) =>
    match jobs.find? (fun j =>
      isJobLiveHere myPid j &&
      j.workDir == targetWorkDir &&
      !j.ckptSock.isEmpty && !j.ckptAuditKey.isEmpty) with
    | some j => some (j.ckptSock, j.ckptAuditKey)
    | none   => none

/-- Opaque nominal state wrapper for `lookupActiveJobCheckpointMachine`. -/
inductive LookupCkptState where
  | mk (inner : stateOf (lookupActiveJobCheckpointMachineRaw [] []))

/-- Find the live `(checkpointSock, auditKey)` of a currently running async child job
    whose working directory matches `targetWorkDir` (for automatic parent `lojita_node_audit`). -/
def lookupActiveJobCheckpointMachine (hostNodeDir targetWorkDir : Bytes) :
    PosixMachine CoreCaps LookupCkptState (Option (Bytes × Bytes)) :=
  boxMachine LookupCkptState.mk (fun | .mk x => x)
    (lookupActiveJobCheckpointMachineRaw hostNodeDir targetWorkDir)

end LojitaSys.Chassis.AsyncJobs
