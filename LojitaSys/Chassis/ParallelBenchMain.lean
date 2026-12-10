import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.Spec
import Ownership.PosixFunctor
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.LedgerSpec
import LojitaSys.Chassis.LedgerProofs
import LojitaSys.Chassis.CheckpointServer
import LojitaSys.Chassis.McpLoop
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.Chassis.ParallelBenchMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.Spec Ownership.PosixFunctor
open LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.LedgerSpec LojitaSys.Chassis.LedgerProofs
open LojitaSys.Chassis.CheckpointServer LojitaSys.Chassis.McpLoop LojitaSys.Chassis.OrchEngine

/- ## 1. Manifest Parsing & Formatting Helpers -/

structure ParallelBenchItem where
  taskId     : Bytes
  nodeDir    : Bytes
  specFile   : Bytes
  specGoal   : Bytes
  witness    : Bytes
  promptFile : Bytes
  timeoutMs  : Nat
  deriving Repr, DecidableEq, Inhabited

structure LiveBenchWorker where
  item       : ParallelBenchItem
  childFd    : Fd
  logPath    : Bytes
  startMs    : Nat
  deadlineMs : Nat
  deriving Repr, DecidableEq, Inhabited

private def parseManifest (raw : Bytes) : List ParallelBenchItem :=
  (splitByte 10 raw).filterMap fun line =>
    let t := trimBytes line
    match t with
    | []      => none
    | 35 :: _ => none -- '#'
    | _ =>
      match splitByte 9 t with -- '\t'
      | [tid, nd, sf, sg, wt, pf, tm] =>
        some {
          taskId     := trimBytes tid
          nodeDir    := trimBytes nd
          specFile   := trimBytes sf
          specGoal   := trimBytes sg
          witness    := trimBytes wt
          promptFile := trimBytes pf
          timeoutMs  := (JsonRpc.parseNatBytes (trimBytes tm)).getD 900000
        }
      | [tid, nd, sf, sg, wt, pf] =>
        some {
          taskId     := trimBytes tid
          nodeDir    := trimBytes nd
          specFile   := trimBytes sf
          specGoal   := trimBytes sg
          witness    := trimBytes wt
          promptFile := trimBytes pf
          timeoutMs  := 900000
        }
      | _ => none

private def clockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def fmtElapsed (ms : Nat) : Bytes :=
  natToBytes (ms / 1000) ++ [46] ++ natToBytes ((ms % 1000) / 100) ++ utf8Bytes "s"

private def firstLineClean (bs : Bytes) : Bytes :=
  let lines := (splitByte 10 bs).filterMap fun l =>
    let t := trimBytes l
    if t.isEmpty then none else some t
  match lines with
  | l :: _ => l.take 240
  | []     => utf8Bytes "(no log output)"

private def writeOut (bs : Bytes) :=
  writeFdMachine 1 bs

private def writeErr (bs : Bytes) :=
  writeFdMachine 2 bs

/- ## 2. Pre-Flight Spec Verification & Simultaneous 6-Way Spawn -/

private def verifyAllSpecsMachine (ws sock : Bytes) (items : List ParallelBenchItem) :=
  let kLean := resolveAbs ws (utf8Bytes "LojitaKernel/Kernel.lean")
  let StepOut := (List ParallelBenchItem × Bool) ⊕ Bool
  PosixMachine.loop (items, true) fun (rem, allOk) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr allOk)
      | it :: rest =>
        let specAbs := resolveAbs ws it.specFile
        .inr <|
          (verifyModuleMachine sock [kLean] specAbs).bind fun r =>
            match r with
            | .ok mSeal =>
              let msg := utf8Bytes "[SPEC_OK] " ++ it.taskId ++ utf8Bytes " mod=" ++ mSeal.modName ++ [10]
              (writeOut msg).map fun () => Sum.inl (rest, allOk)
            | .error e =>
              let msg := utf8Bytes "[SPEC_FAIL] " ++ it.taskId ++ utf8Bytes " | " ++ e ++ [10]
              (writeOut msg).map fun () => Sum.inl (rest, false)

private def spawnOneBenchFree (ws sock cas orchBin closureHash role model effort serviceTier : Bytes)
    (baseEnv : List (Bytes × Bytes)) (it : ParallelBenchItem) :
    FreeSys CoreCaps (Except Bytes LiveBenchWorker) := do
  let nodeAbs := resolveAbs ws it.nodeDir
  let specAbs := resolveAbs ws it.specFile
  let promptAbs := resolveAbs ws it.promptFile
  match ← ensureNodeDirsFree nodeAbs with
  | .error _ => return .error (utf8Bytes "ENSURE_NODE_DIRS_FAILED: " ++ nodeAbs)
  | .ok () =>
    let logPath := joinPath nodeAbs (utf8Bytes ".node/bench_orch.log")
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let nRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (utf8Bytes "/dev/null") rFlags 0)).toSys hFs
    let lRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none logPath wFlags 0o644)).toSys hFs
    match nRes, lRes with
    | .ok nfd, .ok lfd =>
      let t0 ← clockMsFree
      let cleanParent := baseEnv.filter fun p => p.1 != utf8Bytes "LOJITA_ROLE"
      let fullEnv := mergeEnv cleanParent [
        (utf8Bytes "LOJITA_WORKSPACE",        ws),
        (utf8Bytes "LOJITA_KERNEL_SOCK",      sock),
        (utf8Bytes "LOJITA_CAS_DIR",          cas),
        (utf8Bytes "LOJITA_CLOSURE_HASH",     closureHash),
        (utf8Bytes "LOJITA_MODEL",            model),
        (utf8Bytes "LOJITA_REASONING_EFFORT", effort),
        (utf8Bytes "LOJITA_SERVICE_TIER",     serviceTier)
      ]
      let argv : List Bytes := [
        orchBin,
        utf8Bytes "wake",
        utf8Bytes "--sock", sock,
        utf8Bytes "--cas", cas,
        utf8Bytes "--closure", closureHash,
        utf8Bytes "--child-role", role,
        utf8Bytes "--backend", utf8Bytes "codex",
        utf8Bytes "--mode", utf8Bytes "fresh",
        utf8Bytes "--model", model,
        utf8Bytes "--spec-file", specAbs,
        utf8Bytes "--spec-goal", it.specGoal,
        utf8Bytes "--witness", it.witness,
        utf8Bytes "--timeout", natToBytes it.timeoutMs,
        nodeAbs,
        it.taskId,
        promptAbs
      ]
      let spec : SpawnSpec := {
        program         := orchBin
        argv            := argv
        envOverride     := some fullEnv
        cwd             := some ws
        fdMap           := [(nfd, 0), (lfd, 1), (lfd, 2)]
        newProcessGroup := true
      }
      let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd nfd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
      match chRes with
      | .ok cfd =>
        return .ok {
          item       := it
          childFd    := cfd
          logPath    := logPath
          startMs    := t0
          deadlineMs := t0 + it.timeoutMs + 45000
        }
      | _ =>
        return .error (utf8Bytes "SPAWN_BENCH_FAILED: " ++ it.taskId)
    | rn, rl =>
      match rn with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match rl with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      return .error (utf8Bytes "OPEN_BENCH_IO_FAILED: " ++ it.taskId)

private def spawnAllBenchMachine (ws sock cas orchBin closureHash role model effort serviceTier : Bytes)
    (baseEnv : List (Bytes × Bytes)) (items : List ParallelBenchItem) :=
  let StepOut := (List ParallelBenchItem × List LiveBenchWorker) ⊕ List LiveBenchWorker
  PosixMachine.loop (items, ([] : List LiveBenchWorker)) fun (rem, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr acc.reverse)
      | it :: rest =>
        .inr <|
          (PosixMachine.ofFree (spawnOneBenchFree ws sock cas orchBin closureHash role model effort serviceTier baseEnv it)).bind fun r =>
            match r with
            | .ok w =>
              let msg := utf8Bytes "[SPAWN] " ++ it.taskId ++
                utf8Bytes " role=" ++ role ++ utf8Bytes " model=" ++ model ++
                utf8Bytes " effort=" ++ effort ++ utf8Bytes " tier=" ++ serviceTier ++ [10]
              (writeOut msg).map fun () => Sum.inl (rest, w :: acc)
            | .error e =>
              let msg := utf8Bytes "[SPAWN_ERR] " ++ it.taskId ++ utf8Bytes " | " ++ e ++ [10]
              (writeOut msg).map fun () => Sum.inl (rest, acc)

/- ## 3. Non-Blocking Poll & Reap Harvesting Loop (Zero Orphans) -/

private structure ReapedBench where
  worker    : LiveBenchWorker
  exitCode  : Nat
  timedOut  : Bool
  elapsedMs : Nat
  deriving Repr, DecidableEq, Inhabited

private def sweepWorkersFree (nowMs : Nat) :
    List LiveBenchWorker → FreeSys CoreCaps (List LiveBenchWorker × List ReapedBench)
  | [] => return ([], [])
  | w :: rest => do
    let rRes : Ret (Option ChildReap) ←
      FreeSys.call (PolyOp.observe (.childReap w.childFd true)).toSys hProc
    match rRes with
    | .ok (some cr) =>
      let _ ← FreeSys.call (PolyOp.release (.fd w.childFd)).toSys hIo
      let code := match cr.status with | .exited c => c | .signaled s => 128 + s
      let dt := if nowMs >= w.startMs then nowMs - w.startMs else 0
      let (still, doneRest) ← sweepWorkersFree nowMs rest
      return (still, { worker := w, exitCode := code, timedOut := false, elapsedMs := dt } :: doneRest)
    | _ =>
      if nowMs >= w.deadlineMs then
        let _ ← FreeSys.call (PolyOp.mutate (.signalChild w.childFd 9 true)).toSys hProc
        let _ ← FreeSys.call (PolyOp.observe (.childReap w.childFd false)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd w.childFd)).toSys hIo
        let dt := if nowMs >= w.startMs then nowMs - w.startMs else 0
        let (still, doneRest) ← sweepWorkersFree nowMs rest
        return (still, { worker := w, exitCode := 124, timedOut := true, elapsedMs := dt } :: doneRest)
      else
        let (still, doneRest) ← sweepWorkersFree nowMs rest
        return (w :: still, doneRest)

private def reportReapedMachine (reaped : List ReapedBench) :=
  let StepOut := (List ReapedBench × Nat) ⊕ Nat
  PosixMachine.loop (reaped, (0 : Nat)) fun (rem, passedAcc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr passedAcc)
      | rb :: rest =>
        .inr <|
          (readFileBytesMachine rb.worker.logPath).bind fun logRes =>
            let logBs := match logRes with | .ok bs => bs | .error _ => []
            let summaryLine := firstLineClean logBs
            let isPass :=
              !rb.timedOut && rb.exitCode == 0 &&
              (containsSubstr (utf8Bytes "WON_SOLVED") logBs ||
               containsSubstr (utf8Bytes "ALREADY_SOLVED") logBs)
            let tag :=
              if isPass then utf8Bytes "[PASS] "
              else if rb.timedOut || rb.exitCode == 4 then utf8Bytes "[TIMEOUT] "
              else if rb.exitCode == 2 then utf8Bytes "[REFUTED] "
              else utf8Bytes "[FAIL] "
            let line := tag ++ rb.worker.item.taskId ++
              utf8Bytes " (" ++ fmtElapsed rb.elapsedMs ++ utf8Bytes ", rc=" ++ natToBytes rb.exitCode ++
              utf8Bytes ") " ++ summaryLine ++ [10]
            (writeOut line).map fun () =>
              Sum.inl (rest, if isPass then passedAcc + 1 else passedAcc)

private def pollWaitSliceFree (workers : List LiveBenchWorker) (sliceMs : Nat) :
    FreeSys CoreCaps Unit := do
  let reqs : List PollReq := workers.map fun w => { fd := w.childFd, events := 1 }
  let _ ← FreeSys.call (PolyOp.await (.poll reqs (some sliceMs) false)).toSys hIo
  return ()

private def harvestAllMachine (workers0 : List LiveBenchWorker) :=
  let StepOut := (List LiveBenchWorker × Nat) ⊕ Nat
  PosixMachine.loop (workers0, (0 : Nat)) fun (active, passed) =>
    PosixMachine.doneOr (A := StepOut) <|
      match active with
      | [] => .inl (.inr passed)
      | _ =>
        .inr <|
          (PosixMachine.ofFree (A := List LiveBenchWorker × List ReapedBench) do
            pollWaitSliceFree active 2000
            let nowMs ← clockMsFree
            sweepWorkersFree nowMs active
          ).bind fun (stillActive, justDone) =>
            (reportReapedMachine justDone).map fun newlyPassed =>
              Sum.inl (stillActive, passed + newlyPassed)

/- ## 4. Main Entry (`app`) -/

private def usageMsg : Bytes := utf8Bytes <|
  "Usage: lojita-sys-bench <manifest.tsv> <closureHash> [role=root_meta] [model=gpt-6.2-astra] [effort=max] [serviceTier=fast]\n"

def app :=
  (PosixMachine.ofFree (A := Bytes × List Bytes × List (Bytes × Bytes)) do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cwdRes with | .ok p => p | _ => utf8Bytes "."
    let aRes : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let args := match aRes with | .ok xs => xs | _ => []
    let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match eRes with | .ok xs => xs | _ => []
    return (cwd, args, env)
  ).bind fun (cwd, args, env) =>
    eitherMachine <|
      match args with
      | manifestArg :: closureArg :: rest =>
        let role := match rest with | r :: _ => r | [] => utf8Bytes "root_meta"
        let model := match rest with | _ :: m :: _ => m | _ => utf8Bytes "gpt-6.2-astra"
        let effort := match rest with | _ :: _ :: ef :: _ => ef | _ => utf8Bytes "max"
        let tier := match rest with | _ :: _ :: _ :: tr :: _ => tr | _ => utf8Bytes "fast"
        let ws := let w := envGet env "LOJITA_WORKSPACE"; if w.isEmpty then cwd else w
        let sock :=
          let s := envGet env "LOJITA_KERNEL_SOCK"
          if s.isEmpty then joinPath ws (utf8Bytes ".lojita/kerneld.sock") else resolveAbs ws s
        let cas :=
          let c := envGet env "LOJITA_CAS_DIR"
          if c.isEmpty then joinPath ws (utf8Bytes ".lojita/cas") else resolveAbs ws c
        let orchBin := joinPath (activeClosureDir ws closureArg) (utf8Bytes "bin/lojita-sys-orch")
        let manifestAbs := resolveAbs ws manifestArg
        .inr <|
          (readFileBytesMachine manifestAbs).bind fun mRes =>
            eitherMachine <|
              match mRes with
              | .error _ =>
                .inl ((writeErr (utf8Bytes "ERR: cannot read manifest: " ++ manifestAbs ++ [10])).map fun () => (2 : UInt32))
              | .ok raw =>
                let items := parseManifest raw
                let total := items.length
                .inr <|
                  eitherMachine <|
                    if items.isEmpty then
                      .inl ((writeErr (utf8Bytes "ERR: manifest has 0 valid items\n")).map fun () => (2 : UInt32))
                    else
                      .inr <|
                        (PosixMachine.ofFree clockMsFree).bind fun tWall0 =>
                          (verifyAllSpecsMachine ws sock items).bind fun specsOk =>
                            eitherMachine <|
                              if !specsOk then
                                .inl ((writeErr (utf8Bytes "ERR: spec pre-flight verification failed\n")).map fun () => (1 : UInt32))
                              else
                                .inr <|
                                  let hdr := utf8Bytes "=== [ParallelBench] Launching " ++ natToBytes total ++
                                    utf8Bytes " tasks in parallel | closure=" ++ closureArg ++
                                    utf8Bytes " role=" ++ role ++ utf8Bytes " model=" ++ model ++
                                    utf8Bytes " effort=" ++ effort ++ utf8Bytes " tier=" ++ tier ++ utf8Bytes " ===\n"
                                  (writeOut hdr).bind fun () =>
                                    (spawnAllBenchMachine ws sock cas orchBin closureArg role model effort tier env items).bind fun workers =>
                                      (harvestAllMachine workers).bind fun passed =>
                                        (PosixMachine.ofFree clockMsFree).bind fun tWall1 =>
                                          let wallMs := if tWall1 >= tWall0 then tWall1 - tWall0 else 0
                                          let summary := utf8Bytes "SUMMARY: " ++ natToBytes passed ++ utf8Bytes "/" ++
                                            natToBytes total ++ utf8Bytes " passed (wall=" ++ fmtElapsed wallMs ++ utf8Bytes ")\n"
                                          (writeOut summary).map fun () =>
                                            if passed == total && total > 0 then (0 : UInt32) else (1 : UInt32)
      | _ =>
        .inl ((writeErr usageMsg).map fun () => (2 : UInt32))

end LojitaSys.Chassis.ParallelBenchMain
