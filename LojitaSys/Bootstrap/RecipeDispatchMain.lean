import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Orch.SafetyGate

namespace LojitaSys.Bootstrap.RecipeDispatchMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Orch.SafetyGate

/-
# Pure `Ownership` / `PosixMachine` Parallel `Recipe` Patch Dispatcher (`RecipeDispatchMain`)

100% pure closed-world Lean 4 (`0 import Lean`, `0 import Mathlib`, `0 IO.*`, `0 partial`, `0 sorry`).
Executes parallel `Atlas` patch tasks across isolated `gemini-4-neon-xhigh` child nodes via
`.lojita/lojita-sys-orch wake --backend agy --model gemini-4-neon-xhigh`:
- Spawns independent `Atlas` patches concurrently in isolated process groups (`newProcessGroup := true`);
- Multiplexes all active `pidfd`s via `PolyOp.await (.poll ...)` with `SafetyGate.rrSelectReady`
  Round-Robin fairness and `EINTR`-safe monotonic clock accounting (zero 10-minute blind `-SIGKILL`);
- Atomically reaps every finished child (`childReap`) and `-SIGKILL`s + reaps all peers on abort
  so orphan processes remain strictly `0`.
-/

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def ascii (s : String) : Bytes := s.toUTF8.data.toList
private def natBs (n : Nat) : Bytes := ascii (toString n)

private def isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 13 || b == 10

private def trimL : Bytes → Bytes
  | [] => []
  | b :: bs => if isWs b then trimL bs else b :: bs

private def trim (bs : Bytes) : Bytes :=
  (trimL (trimL bs).reverse).reverse

private def splitByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    if b == sep then [] :: splitByte sep bs
    else
      match splitByte sep bs with
      | [] => [[b]]
      | r :: rs => (b :: r) :: rs

private def eitherMach {S₁ S₂ A : Type} :
    PosixMachine CoreCaps S₁ A ⊕ PosixMachine CoreCaps S₂ A →
    PosixMachine CoreCaps (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun | .inl s' => .pure (.inl (.inl s')) | .inr a => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun | .inl s' => .pure (.inl (.inr s')) | .inr a => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def loopMach {S A B : Type}
    (init : A) (body : A → PosixMachine CoreCaps S (A ⊕ B)) :
    PosixMachine CoreCaps (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def writeStdout (bs : Bytes) :=
  (writeAll hIo { fd := 1, remaining := bs }).map fun _ => ()

private def writeStderr (bs : Bytes) :=
  (writeAll hIo { fd := 2, remaining := bs }).map fun _ => ()

private def clockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def mkdirParentsFree (path : Bytes) : FreeSys CoreCaps Unit := do
  let isAbs := path.head? == some 47
  let segs := (splitByte 47 path).filter (fun s => !s.isEmpty)
  let rec go (cur : Bytes) : List Bytes → FreeSys CoreCaps Unit
    | [] | [_] => pure ()
    | s :: rest => do
      let next :=
        if cur.isEmpty then (if isAbs then [47] ++ s else s)
        else cur ++ [47] ++ s
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none next 0o755))).toSys hFs
      go next rest
  go [] segs

structure PatchTaskSpec where
  patchId      : Bytes
  hostNodeDir  : Bytes
  childNodeDir : Bytes
  taskKey      : Bytes
  closureHash  : Bytes
  childRole    : Bytes
  model        : Bytes
  promptFile   : Bytes
  deps         : List Bytes
  deriving Repr, DecidableEq, Inhabited

structure LivePatchJob where
  spec    : PatchTaskSpec
  cfd     : Fd
  logPath : Bytes
  startMs : Nat
  deriving Repr, DecidableEq, Inhabited

structure FinishedPatchJob where
  spec      : PatchTaskSpec
  rc        : Nat
  elapsedMs : Nat
  logPath   : Bytes
  deriving Repr, DecidableEq, Inhabited

private def parsePlanLine (line : Bytes) : Option PatchTaskSpec :=
  let t := trim line
  if t.isEmpty || t.head? == some 35 then none
  else
    match splitByte 9 t with
    | tag :: pid :: hDir :: cDir :: tKey :: cHash :: cRole :: mdl :: pFile :: rest =>
      if trim tag != ascii "PATCH" then none
      else
        let rawDeps := match rest with | d :: _ => splitByte 44 (trim d) | [] => []
        let cleanDeps := (rawDeps.map trim).filter (fun s => !s.isEmpty)
        some {
          patchId      := trim pid
          hostNodeDir  := trim hDir
          childNodeDir := trim cDir
          taskKey      := trim tKey
          closureHash  := trim cHash
          childRole    := trim cRole
          model        := let m := trim mdl; if m.isEmpty then ascii "gemini-4-neon-xhigh" else m
          promptFile   := trim pFile
          deps         := cleanDeps
        }
    | _ => none

private def parsePlanBytes (raw : Bytes) : List PatchTaskSpec :=
  (splitByte 10 raw).filterMap parsePlanLine

private def buildOrchArgv (orchBin : Bytes) (p : PatchTaskSpec) : List Bytes :=
  let depFlags := p.deps.foldl (fun acc d => acc ++ [ascii "--dep", d]) []
  [orchBin,
   ascii "wake",
   ascii "--sock", ascii ".lojita/kerneld.sock",
   ascii "--cas", ascii ".lojita/cas",
   ascii "--closure", p.closureHash,
   ascii "--child-role", p.childRole,
   ascii "--child-dir", p.childNodeDir,
   ascii "--backend", ascii "agy",
   ascii "--mode", ascii "fresh",
   ascii "--model", p.model,
   ascii "--no-checkpoint"] ++
  depFlags ++
  [p.hostNodeDir, p.taskKey, p.promptFile]

private def spawnOnePatchFree (cwd : Bytes) (p : PatchTaskSpec) :
    FreeSys CoreCaps (Except Bytes LivePatchJob) := do
  let orchBin := cwd ++ ascii "/.lojita/active-closures/" ++ p.closureHash ++ ascii "/bin/lojita-sys-orch"
  let logPath := p.childNodeDir ++ ascii "/.node/dispatch.log"
  mkdirParentsFree logPath
  let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
  let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
  let iRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none (ascii "/dev/null") rFlags 0)).toSys hFs
  let lRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.openFile none logPath wFlags 0o644)).toSys hFs
  match iRes, lRes with
  | .ok ifd, .ok lfd =>
    let t0 ← clockMsFree
    let argv := buildOrchArgv orchBin p
    let sp : SpawnSpec := {
      program         := orchBin
      argv            := argv
      envOverride     := none
      cwd             := some cwd
      fdMap           := [(ifd, 0), (lfd, 1), (lfd, 2)]
      newProcessGroup := true
    }
    let chRes : Ret Fd ← FreeSys.call (PolyOp.acquire (.spawnChild sp)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd lfd)).toSys hIo
    match chRes with
    | .ok cfd => return .ok { spec := p, cfd := cfd, logPath := logPath, startMs := t0 }
    | _       => return .error (ascii "SPAWN_PATCH_FAILED: " ++ p.patchId)
  | ri, rl =>
    match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    match rl with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
    return .error (ascii "OPEN_PATCH_LOG_FAILED: " ++ p.patchId)

private def abortLiveJobsFree : List LivePatchJob → FreeSys CoreCaps Unit
  | [] => pure ()
  | j :: js => do
    let _ ← FreeSys.call (PolyOp.mutate (.signalChild j.cfd 9 true)).toSys hProc
    let _ ← FreeSys.call (PolyOp.observe (.childReap j.cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd j.cfd)).toSys hIo
    abortLiveJobsFree js

private def spawnAllPatchesFree (cwd : Bytes) :
    List PatchTaskSpec → List LivePatchJob → FreeSys CoreCaps (Except Bytes (List LivePatchJob))
  | [], acc => return .ok acc.reverse
  | p :: ps, acc => do
    match ← spawnOnePatchFree cwd p with
    | .ok live => spawnAllPatchesFree cwd ps (live :: acc)
    | .error e =>
      abortLiveJobsFree acc
      return .error e

private def reapJobAtIdxFree (live : List LivePatchJob) (idx : Nat) :
    FreeSys CoreCaps (List LivePatchJob × Option FinishedPatchJob) := do
  match live[idx]? with
  | none => return (live, none)
  | some j =>
    let rRes : Ret (Option ChildReap) ←
      FreeSys.call (PolyOp.observe (.childReap j.cfd false)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd j.cfd)).toSys hIo
    let nowMs ← clockMsFree
    let dt := if nowMs >= j.startMs then nowMs - j.startMs else 0
    let rc :=
      match rRes with
      | .ok (some cr) =>
        match cr.status with
        | .exited c   => c
        | .signaled s => 128 + s
      | _ => 1
    let rem := live.take idx ++ live.drop (idx + 1)
    return (rem, some { spec := j.spec, rc := rc, elapsedMs := dt, logPath := j.logPath })

private def multiplexPatchesMachine (initLive : List LivePatchJob) :=
  let LoopState := Nat × List LivePatchJob × List FinishedPatchJob
  loopMach ((0 : Nat), initLive, ([] : List FinishedPatchJob)) fun (cursor, live, doneAcc) =>
    PosixMachine.doneOr (A := LoopState ⊕ List FinishedPatchJob) <|
      if live.isEmpty then
        .inl (.inr doneAcc.reverse)
      else
        .inr <|
          PosixMachine.ofFree (A := LoopState ⊕ List FinishedPatchJob) do
            let pRes : Ret (List Nat) ←
              FreeSys.call (PolyOp.await (.poll (live.map fun j => { fd := j.cfd, events := 1 }) none false)).toSys hIo
            match pRes with
            | .err .EINTR => return .inl (cursor, live, doneAcc)
            | .ok masks =>
              let readyFlags := masks.map (fun m => m != 0)
              match rrSelectReady cursor readyFlags with
              | none => return .inl (cursor, live, doneAcc)
              | some (idx, nextCur) =>
                let (remLive, finOpt) ← reapJobAtIdxFree live idx
                let nextDone := match finOpt with | some f => f :: doneAcc | none => doneAcc
                return .inl (nextCur, remLive, nextDone)
            | _ =>
              abortLiveJobsFree live
              return .inr doneAcc.reverse

private def printFinishedReportsMachine (results : List FinishedPatchJob) :=
  loopMach (results, true) fun (rem, allOk) =>
    PosixMachine.doneOr (A := (List FinishedPatchJob × Bool) ⊕ Bool) <|
      match rem with
      | [] => .inl (.inr allOk)
      | f :: fs =>
        .inr <|
          (FsLib.readFileAll hIo hFs f.logPath).bind fun logRes =>
            let logBs := match logRes with | .ok b => b | _ => ascii "(no dispatch log)\n"
            let hdr :=
              ascii "=== PATCH_RESULT " ++ f.spec.patchId ++
              ascii " key=" ++ f.spec.taskKey ++
              ascii " rc=" ++ natBs f.rc ++
              ascii " elapsedMs=" ++ natBs f.elapsedMs ++
              ascii " ===\n"
            (writeStdout (hdr ++ logBs ++ [10])).map fun () =>
              .inl (fs, allOk && f.rc == 0)

def app :=
  (PosixMachine.ofFree (A := Bytes × List Bytes) do
    let cwd : Bytes := match ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs with | .ok p => p | _ => ascii "."
    let args : List Bytes := match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with | .ok xs => xs | _ => []
    return (cwd, args)
  ).bind fun (cwd, args) =>
    eitherMach <|
      match args with
      | planPath :: _ =>
        .inl <|
          (FsLib.readFileAll hIo hFs planPath).bind fun rRes =>
            eitherMach <|
              match rRes with
              | .err _ | .wouldBlock _ =>
                .inl <| (writeStderr (ascii "ERR: cannot read recipe dispatch plan: " ++ planPath ++ [10])).map fun () => (2 : UInt32)
              | .ok raw =>
                let specs := parsePlanBytes raw
                if specs.isEmpty then
                  .inl <| (writeStderr (ascii "ERR: empty recipe dispatch plan\n")).map fun () => (2 : UInt32)
                else
                  .inr <|
                    (writeStdout (ascii "=== [RecipeDispatch] Spawning " ++ natBs specs.length ++ ascii " parallel Neon XHigh Atlas patches ===\n")).bind fun () =>
                      (PosixMachine.ofFree (spawnAllPatchesFree cwd specs [])).bind fun spRes =>
                        eitherMach <|
                          match spRes with
                          | .error e =>
                            .inl <| (writeStderr (e ++ [10])).map fun () => (1 : UInt32)
                          | .ok liveJobs =>
                            .inr <|
                              (multiplexPatchesMachine liveJobs).bind fun finished =>
                                (printFinishedReportsMachine finished).map fun allOk =>
                                  if allOk then (0 : UInt32) else (1 : UInt32)
      | [] =>
        .inr <|
          (writeStderr (ascii "Usage: lojita-recipe-dispatch <recipe-plan.kv>\n")).map fun () => (2 : UInt32)

end LojitaSys.Bootstrap.RecipeDispatchMain
