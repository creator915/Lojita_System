import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor
import LojitaSys.Chassis.JsonRpc
import LojitaSys.Chassis.ProtocolSpec
import LojitaSys.Chassis.BoundedIo
import LojitaSys.Chassis.OrchEngine

namespace LojitaSys.ProgramBench.TaskOps
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.ProtocolSpec LojitaSys.Chassis.BoundedIo LojitaSys.Chassis.OrchEngine

def b (s : String) : Bytes := s.toUTF8.data.toList

def bytesToStr (bs : Bytes) : String :=
  String.fromUTF8! (ByteArray.mk bs.toArray)

def writeOut (msg : Bytes) :=
  (writeAll hIo { fd := 1, remaining := msg }).map fun _ => ()

def writeErr (msg : Bytes) :=
  (writeAll hIo { fd := 2, remaining := msg }).map fun _ => ()

def imageNameForIid (iid : Bytes) : Bytes :=
  let rec go : Bytes → Bytes
    | [] => []
    | 95 :: 95 :: rest => b "_1776_" ++ go rest
    | c :: rest => c :: go rest
  b "programbench/" ++ go iid ++ b ":task_cleanroom_v6"

def sanitizeSingleLine (bs : Bytes) : Bytes :=
  bs.map fun c => if c == 10 || c == 13 || c == 0 || c == 9 then 32 else c

def runRootDir (ws : Bytes) : Bytes :=
  joinPath ws (b ".lojita/pb-full-run")

def taskRunDir (ws iid : Bytes) : Bytes :=
  joinPath (joinPath (runRootDir ws) (b "runs")) iid

def taskStatePath (ws iid : Bytes) : Bytes :=
  joinPath (joinPath (runRootDir ws) (b "state")) (iid ++ b ".kv")

def benchPubDir (ws : Bytes) : Bytes :=
  joinPath ws (b "benchmarks/programbench")

def stopSentinelPath (ws : Bytes) : Bytes :=
  joinPath (runRootDir ws) (b "STOP")

def readClockSecFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000000
  | _      => return 0

def readClockMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

/-- Spawn an external command directly (`execve`, zero shell) with optional env overrides and
    unbypassable `timeoutMs` via formally-verified `BoundedIo.runChildDuplexBoundedMachine`
    (fixes B3: zero blocking `childReap` after EOF, zero grandchild fd hang). -/
def runCmdBoundedMachine (prog : Bytes) (args : List Bytes) (cwd : Option Bytes)
    (envOverrides : List (Bytes × Bytes)) (timeoutMs : Nat) (maxBytes : Nat := 131072) :=
  (PosixMachine.ofFree (A := Option (List (Bytes × Bytes))) do
    if envOverrides.isEmpty then return none
    else
      let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let base := match eRes with | .ok xs => xs | _ => []
      return some (mergeEnv base envOverrides)
  ).bind fun envOpt =>
    (runChildDuplexBoundedMachine prog (prog :: args) cwd envOpt none timeoutMs maxBytes).map fun
      | .error e => Except.error e
      | .ok (code, out, _) => Except.ok (code, out)

/- ## 1. Per-Task Persistent State File (`state/<iid>.kv`) -/

structure TaskState where
  iid          : Bytes
  tier         : Nat   := 1
  status       : Bytes := b "PENDING"
  scorePct     : Bytes := b ""
  passed       : Nat   := 0
  total        : Nat   := 0
  solveSec     : Nat   := 0
  evalSec      : Nat   := 0
  errorCode    : Bytes := []
  note         : Bytes := []
  deriving Repr, DecidableEq, Inhabited

def formatTaskState (st : TaskState) : Bytes :=
  b "iid=" ++ sanitizeSingleLine st.iid ++ [10] ++
  b "tier=" ++ natToBytes st.tier ++ [10] ++
  b "status=" ++ sanitizeSingleLine st.status ++ [10] ++
  b "score_pct=" ++ sanitizeSingleLine st.scorePct ++ [10] ++
  b "passed=" ++ natToBytes st.passed ++ [10] ++
  b "total=" ++ natToBytes st.total ++ [10] ++
  b "solve_sec=" ++ natToBytes st.solveSec ++ [10] ++
  b "eval_sec=" ++ natToBytes st.evalSec ++ [10] ++
  b "error_code=" ++ sanitizeSingleLine st.errorCode ++ [10] ++
  b "note=" ++ sanitizeSingleLine st.note ++ [10]

def parseTaskState (iidFallback raw : Bytes) : TaskState :=
  let kvs := parseKvLines raw
  let natF (k : String) : Nat := (lookupKv k kvs >>= LojitaSys.Chassis.JsonRpc.parseNatBytes).getD 0
  { iid       := (lookupKv "iid" kvs).getD iidFallback
    tier      := natF "tier"
    status    := (lookupKv "status" kvs).getD (b "PENDING")
    scorePct  := (lookupKv "score_pct" kvs).getD []
    passed    := natF "passed"
    total     := natF "total"
    solveSec  := natF "solve_sec"
    evalSec   := natF "eval_sec"
    errorCode := (lookupKv "error_code" kvs).getD []
    note      := (lookupKv "note" kvs).getD [] }

def loadTaskStateMachine (ws iid : Bytes) :=
  (readFileBytesMachine (taskStatePath ws iid)).map fun r =>
    match r with
    | .ok raw  => parseTaskState iid raw
    | .error _ => { iid := iid }

def saveTaskStateMachine (ws : Bytes) (st : TaskState) :=
  (PosixMachine.ofFree (mkdirIfMissingFree (runRootDir ws))).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree (joinPath (runRootDir ws) (b "state")))).bind fun _ =>
    writeFileAtomicMachine (taskStatePath ws st.iid) (formatTaskState st)

/- ## 2. Filesystem Utilities (Recursive Copy, Recursive `.lean` Scan, Gzip) -/

def checkExistsFree (p : Bytes) : FreeSys CoreCaps Bool := do
  let r : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
  match r with | .ok _ => return true | _ => return false

def fileSizeFree (p : Bytes) : FreeSys CoreCaps Nat := do
  let r : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
  match r with | .ok st => return st.size | _ => return 0

def appendFileFree (p data : Bytes) : FreeSys CoreCaps (Except Bytes Unit) := do
  let flags : OpenFlags := { access := .writeOnly, create := true, append := true, cloexec := true }
  match ← FreeSys.call (PolyOp.acquire (.openFile none p flags 0o644)).toSys hFs with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd (ByteArray.mk data.toArray) none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return .ok ()
  | _ => return .error (b "APPEND_FAILED: " ++ p)

def copyFileSimpleMachine (src dst : Bytes) (mode : Nat := 0o644) :=
  (readFileBytesMachine src).bind fun r =>
    PosixMachine.doneOr (A := Except Bytes Unit) <|
      match r with
      | .error _ => .inl (.error (b "READ_FAILED: " ++ src))
      | .ok bs   =>
        .inr <| (writeFileBytesMachine dst bs mode).map fun w =>
          match w with | .ok () => .ok () | .error _ => .error (b "WRITE_FAILED: " ++ dst)

/-- Collect all relative paths of `.lean` files under `rootDir` (sorted deterministically). -/
def scanLeanFilesMachine (rootDir : Bytes) :=
  PosixMachine.loop (([([] : Bytes)]), ([] : List Bytes)) fun (pendingDirs, accFiles) =>
    PosixMachine.doneOr (A := (List Bytes × List Bytes) ⊕ List Bytes) <|
      match pendingDirs with
      | [] => .inl (.inr accFiles.reverse)
      | relDir :: restDirs =>
        let absDir := if relDir.isEmpty then rootDir else joinPath rootDir relDir
        .inr <|
          (FsLib.readDir hIo hFs absDir).map fun dRes =>
            match dRes with
            | .err _ | .wouldBlock _ => .inl (restDirs, accFiles)
            | .ok entries =>
              let (subDirs, newFiles) := entries.foldl (fun (ds, fs) (e : DirEntry) =>
                if e.name.head? == some 46 then (ds, fs)
                else
                  let rel := if relDir.isEmpty then e.name else joinPath relDir e.name
                  match e.kind with
                  | .directory => (rel :: ds, fs)
                  | .regular   => if endsWithBytes (b ".lean") e.name then (ds, rel :: fs) else (ds, fs)
                  | _          => (ds, fs)
              ) ([], [])
              .inl (subDirs.reverse ++ restDirs, newFiles ++ accFiles)

/-- Collect top-level doc filenames under `docsDir` for prompt generation. -/
def listDocEntriesMachine (docsDir : Bytes) :=
  (FsLib.readDir hIo hFs docsDir).map fun (r : Ret (List DirEntry)) =>
    match r with
    | .ok es =>
      es.filterMap fun (e : DirEntry) =>
        if e.name.head? == some 46 then none
        else
          let suffix := match e.kind with | .directory => b "/" | _ => []
          some (e.name ++ suffix)
    | _ => []

/-- Run `/usr/bin/gzip -c <src>` and write compressed output to `<dst>`. -/
def gzipFileMachine (src dst : Bytes) :=
  (PosixMachine.ofFree (A := Except Bytes Unit) do
    let rFlags : OpenFlags := { access := .readOnly, cloexec := true }
    let wFlags : OpenFlags := { access := .writeOnly, create := true, trunc := true, cloexec := true }
    let inR ← FreeSys.call (PolyOp.acquire (.openFile none src rFlags 0)).toSys hFs
    let outR ← FreeSys.call (PolyOp.acquire (.openFile none dst wFlags 0o644)).toSys hFs
    let errR ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") { access := .writeOnly, cloexec := true } 0)).toSys hFs
    match inR, outR, errR with
    | .ok ifd, .ok ofd, .ok efd =>
      let spec : SpawnSpec := {
        program := b "/usr/bin/gzip"
        argv := [b "/usr/bin/gzip", b "-c"]
        envOverride := none
        cwd := none
        fdMap := [(ifd, 0), (ofd, 1), (efd, 2)]
        newProcessGroup := false
      }
      let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
      let _ ← FreeSys.call (PolyOp.release (.fd ifd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd ofd)).toSys hIo
      let _ ← FreeSys.call (PolyOp.release (.fd efd)).toSys hIo
      match ch with
      | .ok cfd =>
        let _ ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
        return .ok ()
      | _ => return .error (b "GZIP_SPAWN_FAILED")
    | ri, ro, re =>
      match ri with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match ro with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      match re with | .ok fd => let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo; pure () | _ => pure ()
      return .error (b "GZIP_FD_FAILED")
  )

/- ## 3. Stage 1: Pull Image, Sync Blobs, Extract Cleanroom Docs + Oracle, Generate Prompt -/

private def buildCleanroomPrompt (iid : Bytes) (docNames : List Bytes) (helpSnippet : Bytes) : Bytes :=
  let docsBullets :=
    if docNames.isEmpty then b "- (inspect `spec/docs/`)\n"
    else
      docNames.foldl (fun acc d => acc ++ b "- `spec/docs/" ++ d ++ b "`\n") []
  let helpSec :=
    if helpSnippet.isEmpty then []
    else
      b "\n## Reference CLI `--help` Snapshot (from black-box oracle)\n```text\n" ++
      helpSnippet.take 4000 ++ b "\n```\n"
  b "# ProgramBench Cleanroom Task: `" ++ iid ++ b "`\n\n" ++
  b "Build a complete, from-scratch cleanroom implementation of `" ++ iid ++
  b "` in **pure Lean 4 categorical programming (`LojitaCtx.ColoredPolycategory` + `LojitaCtx.Oracle.Coalg` + `Ownership` / `LojitaCtx.Posix.PolyOp`)** (`PosixMachine CoreCaps S UInt32`), verified via `lojita-kerneld` and compiled into a standalone static Linux ELF staged at `.node/testbed/executable` with its `.seal`.\n\n" ++
  b "> **CRITICAL CATEGORICAL PROGRAMMING SCORING MANDATE**:\n" ++
  b "> **You ONLY receive credit (non-zero score) if your implementation is genuinely structured using categorical programming** (`ColoredPolycategory.mono` / `ofType` 1-layer domain base worlds, evaluable `T0` skeletal blueprint functors `ColorFunctor` / `BundledColorFunctor`, `T1+` fibered lifts `LiftSpec` / `ColoredPolycategory.lift` + `ColorFunctor` / `FunctorSquareCommutes`, and `coalgCat` / `ServerCoalg` streaming coalgebras imported directly into `<Pkg>.Main.app`). **Regressing to unstructured black-box functions, ad-hoc imperative loops, or Hilbert-style external `Prop` patches receives ZERO score (0 points), even if black-box CLI outputs match.**\n\n" ++
  b "## Cleanroom Reference Material & Black-Box Oracle\n" ++
  docsBullets ++
  b "- **Strict Cleanroom Isolation**: Do NOT read or inspect `$LOJITA_WORKSPACE/benchmarks/` or any other `.lojita/pb-*` directories; derive all specifications and behavior strictly from `spec/docs/` and black-box oracle `/workspace/executable` inside `LOJITA_TASK_IMAGE`.\n" ++
  b "- **Execute-only black-box oracle (`LOJITA_TASK_IMAGE`)**: The task's cleanroom Docker image (`LOJITA_TASK_IMAGE` in Runtime Context) contains `/workspace/executable` alongside all task shared libraries and external runtimes. Treat `/workspace/executable` strictly as an execute-only black-box behavioral oracle (never read, inspect, disassemble, or copy its bytes). Run differential tests in offline containers (`docker run --rm --network=none --read-only --cap-drop=ALL ...`) — prefer writing a reusable Lean 4 `PosixMachine` (`WorldRunner`) batch differential harness over slow one-by-one manual probing.\n" ++
  helpSec ++
  b "\n## Engineering & Architectural Requirements\n" ++
  b "1. **100% Pure Lean 4 `Ownership` / Frozen POSIX IO** (zero `sorry`, zero `partial`, zero `unsafe`, zero `IO.*`, zero shell):\n" ++
  b "   - Inspect `LojitaCtx/ColoredPolycategory.lean`, `LojitaCtx/Oracle/Coalg.lean`, `LojitaCtx/Posix/PolyOp.lean`, `LojitaCtx/Io/Buf.lean`, `LojitaCtx/Io/FsLib.lean`, and `Ownership/PosixFunctor.lean` as needed.\n" ++
  b "   - **Important `lojita-kerneld` Lean 4 tip**: On nested/mutually recursive AST inductive types, attach `deriving Inhabited` and do NOT attach `deriving BEq` (Lean's auto-derived `BEq` on nested inductives emits `._unsafe_rec`, which `lojita-kerneld` rejects as `UNSAFE_VIOLATION`). Write explicit structural equality functions instead.\n" ++
  b "   - Keep all deliverable modules under `src/` free of `Mathlib.*` so the static Linux ELF links cleanly (`~7-9 MB`).\n" ++
  b "   - Put all modules in a clean namespace under `src/<Pkg>/...` (for example `src/<Pkg>/T0Blueprint.lean`, `src/<Pkg>/T1Functors.lean`, `src/<Pkg>/T1StreamCoalg.lean`, ..., `src/<Pkg>/Main.lean` exporting `def app := ... : PosixMachine CoreCaps S UInt32`). Local `src/...` `import` dependencies resolve automatically.\n" ++
  b "   - **Do NOT create `src/Main.lean`**: the submission packager generates `src/Main.lean` wrapping your `<Pkg>.Main.app` automatically.\n\n" ++
  b "2. **Mandatory Categorical Architecture (`T0` World & Blueprint Functor -> `T1+` Lifts/Coalgebras) & Dynamic Delegation**:\n" ++
  b "   - First seal a `T0` blueprint module defining the domain's 1-layer `ColoredPolycategory` base world(s) and an evaluable skeletal blueprint `BundledColorFunctor` (tested via `lojita_eval_closed`), then build `T1+` `LiftSpec` / `ColorFunctor` / `FunctorSquareCommutes` and `ServerCoalg` / `coalgCat` streaming coalgebras that `<Pkg>.Main.app` imports and drives directly (remember: non-categorical imperative implementations score 0 points).\n" ++
  b "   - If delegating submodules to child nodes, configure each child's minimal permissions at generation time via declarative `SystemProfile`/`RoleSpec` + `.lojita/lojita-assembler` and bind children to explicit typed specs.\n\n" ++
  b "3. **Stage Sealed ELF & Batch Differential Verification**:\n" ++
  b "   - Compile and seal `.node/testbed/executable` (with `.node/testbed/executable.seal`) from `src/<Pkg>/Main.lean` (`<Pkg>.Main.app`).\n" ++
  b "   - Run systematic batch differential suites comparing your sealed executable against `/workspace/executable` in `LOJITA_TASK_IMAGE` across normal, boundary, error, and flag-combination matrices until stdout, stderr, and exit codes match faithfully.\n\n" ++
  b "4. **Mandatory Final Output Receipt**:\n" ++
  b "   - List every local `src/...` dependency module in topological order as `DEP=...`, and set `FILE=src/<Pkg>/Main.lean`:\n" ++
  b "```text\nLOJITA_RESULT_BEGIN\nSTATUS=OK\nROLE=solve\nNODE_ROLE=root\nFILE=src/<Pkg>/Main.lean\nWITNESS=\nDEP=src/<Pkg>/Types.lean\nLOJITA_RESULT_END\n```\n"

def stageTaskMachine (ws iid : Bytes) (tier : Nat) :=
  let img := imageNameForIid iid
  let tDir := taskRunDir ws iid
  let refDir := joinPath tDir (b "ref")
  let refExe := joinPath refDir (b "executable")
  let nodeDir := joinPath tDir (b "node")
  let specDir := joinPath nodeDir (b "spec")
  let docsDir := joinPath specDir (b "docs")
  let promptPath := joinPath specDir (b "prompt.txt")
  let tmpWsCopy := joinPath tDir (b "tmp_ws_extract")
  let ctrName := b "pb_stage_" ++ (iid.map fun c => if (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) then c else 95)
  (PosixMachine.ofFree (mkdirIfMissingFree (runRootDir ws))).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree (joinPath (runRootDir ws) (b "runs")))).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree tDir)).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree refDir)).bind fun _ =>
  (PosixMachine.ofFree (ensureNodeDirsFree nodeDir)).bind fun _ =>
  (saveTaskStateMachine ws { iid := iid, tier := tier, status := b "PULLING" }).bind fun _ =>
  -- 1. Check if image already cached; pull only if missing
  (runCmdBoundedMachine (b "/usr/bin/docker") [b "image", b "inspect", img] none [] 30000).bind fun inspR =>
    (PosixMachine.doneOr (A := Except Bytes (Nat × Bytes)) <|
      match inspR with
      | .ok (0, _) => .inl (.ok (0, b "IMAGE_CACHED"))
      | _ => .inr (runCmdBoundedMachine (b "/usr/bin/docker") [b "pull", img] none [] 900000)
    ).bind fun pullR =>
      PosixMachine.doneOr (A := Except Bytes Bytes) <|
        match pullR with
        | .error e => .inl (.error (b "PULL_ERR: " ++ e))
        | .ok (rc, out) =>
          if rc != 0 then .inl (.error (b "DOCKER_PULL_FAILED rc=" ++ natToBytes rc ++ b " " ++ sanitizeSingleLine (out.take 300)))
          else
            .inr <|
              -- 2. Sync HF test blobs for this instance
              (runCmdBoundedMachine (b "/root/pb-venv/bin/programbench") [b "blob", b "sync", iid] none [] 600000).bind fun blobR =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match blobR with
                  | .error e => .inl (.error (b "BLOB_SYNC_ERR: " ++ e))
                  | .ok (brc, bout) =>
                    if brc != 0 then .inl (.error (b "BLOB_SYNC_FAILED rc=" ++ natToBytes brc ++ b " " ++ sanitizeSingleLine (bout.take 300)))
                    else
                      .inr <|
                        -- 3. Extract /workspace from container via docker create + docker cp
                        (rmTreeMachine tmpWsCopy).bind fun () =>
                        (rmTreeMachine docsDir).bind fun () =>
                        (runCmdBoundedMachine (b "/usr/bin/docker") [b "rm", b "-f", ctrName] none [] 30000).bind fun _ =>
                        (runCmdBoundedMachine (b "/usr/bin/docker") [b "create", b "--name", ctrName, img, b "/bin/true"] none [] 60000).bind fun crR =>
                          PosixMachine.doneOr (A := Except Bytes Bytes) <|
                            match crR with
                            | .ok (0, _) =>
                              .inr <|
                                (runCmdBoundedMachine (b "/usr/bin/docker") [b "cp", ctrName ++ b ":/workspace", tmpWsCopy] none [] 180000).bind fun cpR =>
                                (runCmdBoundedMachine (b "/usr/bin/docker") [b "rm", b "-f", ctrName] none [] 30000).bind fun _ =>
                                  PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                    match cpR with
                                    | .ok (0, _) =>
                                      .inr <|
                                        -- Move executable to ref/executable, remove .git, move rest to spec/docs
                                        (rmTreeMachine (joinPath tmpWsCopy (b ".git"))).bind fun () =>
                                        (PosixMachine.ofFree (A := Except Bytes Unit) do
                                          let srcExe := joinPath tmpWsCopy (b "executable")
                                          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none refExe false))).toSys hFs
                                          let mvR ← FreeSys.call (PolyOp.mutate (.graph (.rename none srcExe none refExe false false))).toSys hFs
                                          match mvR with
                                          | .ok () =>
                                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.rename none tmpWsCopy none docsDir false false))).toSys hFs
                                            return .ok ()
                                          | _ => return .error (b "EXTRACT_EXECUTABLE_FAILED")
                                        ).bind fun mvRes =>
                                          PosixMachine.doneOr (A := Except Bytes Bytes) <|
                                            match mvRes with
                                            | .error e => .inl (.error e)
                                            | .ok () =>
                                              .inr <|
                                                -- Probe /workspace/executable --help inside cleanroom container (has all task .so libs & runtimes!)
                                                (runCmdBoundedMachine (b "/usr/bin/docker")
                                                  [b "run", b "--rm", b "--init", b "--network=none", b "--read-only",
                                                   b "--cap-drop=ALL", b "--security-opt=no-new-privileges:true",
                                                   b "--pids-limit=64", b "--memory=512m",
                                                   b "--tmpfs", b "/tmp:rw,nosuid,nodev,size=64m",
                                                   b "--tmpfs", b "/workspace/.git:ro,size=1m",
                                                   img, b "/workspace/executable", b "--help"]
                                                  none [] 10000 8192).bind fun hRes =>
                                                  let helpOut := match hRes with | .ok (_, o) => o | .error _ => []
                                                  (listDocEntriesMachine docsDir).bind fun docNames =>
                                                    let promptBytes := buildCleanroomPrompt iid docNames helpOut
                                                    (writeFileBytesMachine promptPath promptBytes 0o644).bind fun _ =>
                                                      (saveTaskStateMachine ws { iid := iid, tier := tier, status := b "STAGED" }).map fun _ =>
                                                        .ok (b "STAGED iid=" ++ iid ++ b " docs=" ++ natToBytes docNames.length)
                                    | _ => .inl (.error (b "DOCKER_CP_WORKSPACE_FAILED"))
                            | _ => .inl (.error (b "DOCKER_CREATE_FAILED"))

/- ## 4. Stage 3A: Universal Auto-Packager (`src/` → `compile.sh` + `Main.lean` + `submission.tar.gz`) -/

private def pathToModName (relPath : Bytes) : Bytes :=
  let noExt := if endsWithBytes (b ".lean") relPath then relPath.take (relPath.length - 5) else relPath
  noExt.map fun c => if c == 47 then 46 else c

private def modNameToCStem (modName : Bytes) : Bytes :=
  modName.map fun c => if c == 46 then 95 else c

private def modNameToRelPath (modName : Bytes) : Bytes :=
  (modName.map fun c => if c == 46 then 47 else c) ++ b ".lean"

private def parseImportsFromLean (raw : Bytes) : List Bytes :=
  (splitByte 10 raw).filterMap fun l =>
    let t := trimBytes l
    if hasPrefixBytes (b "import ") t then
      let rest := trimBytes (t.drop 7)
      let tok := rest.takeWhile fun c => c != 32 && c != 9 && c != 13
      if tok.isEmpty then none else some tok
    else none

private def dirNameOf (p : Bytes) : Bytes :=
  match p.reverse.dropWhile (· != 47) with
  | [] => []
  | _ :: revDir => revDir.reverse

private def stripAppSuffix (ent : Bytes) : Option Bytes :=
  if endsWithBytes (b ".app") ent then some (ent.take (ent.length - 4))
  else none

private def extractMainModFromSeal (sealRaw : Bytes) : Option Bytes :=
  let kvs := parseKvLines sealRaw
  match lookupKv "entry" kvs >>= stripAppSuffix with
  | some m => some m
  | none =>
    let nonEmpty := (splitByte 10 sealRaw).filterMap fun l =>
      let t := trimBytes l
      if t.isEmpty then none else some t
    match nonEmpty with
    | _ :: ent :: _ => stripAppSuffix ent
    | _ => none

private def extractMainFileFromReceipt (lastMsg : Bytes) : Option Bytes :=
  let lines := splitByte 10 lastMsg
  match lines.reverse.find? (fun l => hasPrefixBytes (b "FILE=") (trimBytes l)) with
  | some l =>
    let v := trimBytes ((trimBytes l).drop 5)
    if v.isEmpty then none
    else if hasPrefixBytes (b "src/") v then some (v.drop 4)
    else some v
  | none => none

/-- Topological sort of local `(modName, localDeps)` pairs (bounded iterative Kahn/DFS order). -/
private def topoSortMods (modDeps : List (Bytes × List Bytes)) : List Bytes :=
  let allMods := modDeps.map Prod.fst
  let rec visit (fuel : Nat) (visited order : List Bytes) (m : Bytes) : List Bytes × List Bytes :=
    match fuel with
    | 0 => (visited, order)
    | fuel' + 1 =>
      if visited.contains m then (visited, order)
      else
        let deps :=
          match modDeps.find? (fun p => p.1 == m) with
          | some (_, ds) => ds.filter (fun d => allMods.contains d)
          | none => []
        let (vis1, ord1) := deps.foldl (fun (v, o) d => visit fuel' v o d) (m :: visited, order)
        (vis1, m :: ord1)
  let (_, revOrder) := allMods.foldl (fun (v, o) m => visit (allMods.length + 2) v o m) ([], [])
  revOrder.reverse

private def collectSubDirs (relPaths : List Bytes) : List Bytes :=
  let raw := relPaths.filterMap fun p =>
    let d := dirNameOf p
    if d.isEmpty then none else some d
  dedupBytes raw

private def generateCompileSh (orderedMods : List Bytes) : Bytes :=
  let relPaths := orderedMods.map modNameToRelPath
  let subDirs := collectSubDirs relPaths
  let mkdirLeanDirs :=
    subDirs.foldl (fun acc d => acc ++ b "mkdir -p \"$B/lean/" ++ d ++ b "\"\n") []
  let compileLoop :=
    orderedMods.foldl (fun acc m =>
      let rel := modNameToRelPath m
      let oleanRel := (m.map fun c => if c == 46 then 47 else c) ++ b ".olean"
      let stem := modNameToCStem m
      acc ++
      b "\"$TC/bin/lean\" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o \"$B/lean/" ++ oleanRel ++
      b "\" -c \"$B/c/" ++ stem ++ b ".c\" \"src/" ++ rel ++ b "\"\n" ++
      b "\"$TC/bin/leanc\" -O2 -c \"$B/c/" ++ stem ++ b ".c\" -o \"$B/o/" ++ stem ++ b ".o\"\n"
    ) []
  let objArgs :=
    orderedMods.foldl (fun acc m =>
      acc ++ b "  \"$B/o/" ++ modNameToCStem m ++ b ".o\" \\\n"
    ) []
  b "#!/bin/sh\nset -eu\n" ++
  b "TC=/opt/lojita/toolchain\n" ++
  b "SDK=/opt/lojita/sdk/.lake/build\n" ++
  b "B=/tmp/lojita_pb_build\n" ++
  b "rm -rf \"$B\"\n" ++
  b "mkdir -p \"$B/lean\" \"$B/c\" \"$B/o\"\n" ++
  mkdirLeanDirs ++
  b "export LEAN_PATH=\"$B/lean:$SDK/lib/lean:$TC/lib/lean\"\n" ++
  compileLoop ++
  b "\"$TC/bin/lean\" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o \"$B/lean/Main.olean\" -c \"$B/c/Main.c\" \"src/Main.lean\"\n" ++
  b "\"$TC/bin/leanc\" -O2 -c \"$B/c/Main.c\" -o \"$B/o/Main.o\"\n" ++
  b "cc -O2 -static -Wl,--wrap=main \\\n" ++
  objArgs ++
  b "  \"$B/o/Main.o\" \\\n" ++
  b "  -L\"$SDK/lib\" -L\"$TC/lib/lean\" -L\"$TC/lib\" \\\n" ++
  b "  -Wl,--start-group \\\n" ++
  b "  -llojita__sdk_Ownership -llojita__sdk_LojitaRuntime -llojita__sdk_LojitaCtx -lposix_host \\\n" ++
  b "  -lStd -lInit -lleanrt -lcadical \\\n" ++
  b "  -lc++ -lc++abi -lunwind -lgmp -luv \\\n" ++
  b "  -lpthread -ldl -lrt -lm -lc \\\n" ++
  b "  -Wl,--end-group -Wl,--gc-sections \\\n" ++
  b "  -o ./executable\n" ++
  b "rm -rf \"$B\"\n"

private def ensureParentsFree (root relPath : Bytes) : FreeSys CoreCaps Unit := do
  let segs := splitByte 47 relPath
  let rec go (cur : Bytes) : List Bytes → FreeSys CoreCaps Unit
    | [] => pure ()
    | [_] => pure ()
    | s :: rest => do
      let next := joinPath cur s
      let _ ← mkdirIfMissingFree next
      go next rest
  go root segs

def packageTaskMachine (ws iid : Bytes) :=
  let tDir := taskRunDir ws iid
  let nodeDir := joinPath tDir (b "node")
  let srcRoot := joinPath nodeDir (b "src")
  let subDir := joinPath tDir (b "sub")
  let subSrc := joinPath subDir (b "src")
  let tarPath := joinPath tDir (b "submission.tar.gz")
  let sealPath := joinPath nodeDir (b ".node/testbed/executable.seal")
  let agyLastMsgPath := joinPath nodeDir (b ".node/agy_last_msg.txt")
  let codexLastMsgPath := joinPath nodeDir (b ".node/codex_last_msg.txt")
  (loadTaskStateMachine ws iid).bind fun st0 =>
  (readFileBytesMachine sealPath).bind fun sealR =>
  (readFileBytesMachine agyLastMsgPath).bind fun agyMsgR =>
  (readFileBytesMachine codexLastMsgPath).bind fun codexMsgR =>
  let msgR := match agyMsgR with | .ok bs => if bs.isEmpty then codexMsgR else .ok bs | .error _ => codexMsgR
  (scanLeanFilesMachine srcRoot).bind fun leanRels0 =>
    let leanRels := leanRels0.filter fun r => r != b "Main.lean"
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      if leanRels.isEmpty then
        .inl (.error (b "NO_LEAN_SRC_FILES"))
      else
        let mainMod? : Option Bytes :=
          match sealR with
          | .ok sr =>
            match extractMainModFromSeal sr with
            | some m => some m
            | none =>
              match msgR with
              | .ok mr => (extractMainFileFromReceipt mr).map pathToModName
              | .error _ => none
          | .error _ =>
            match msgR with
            | .ok mr => (extractMainFileFromReceipt mr).map pathToModName
            | .error _ => none
        let effMainMod? : Option Bytes :=
          match mainMod? with
          | some m => some m
          | none =>
            match leanRels.find? (fun r => endsWithBytes (b "Main.lean") r) with
            | some r => some (pathToModName r)
            | none => none
        match effMainMod? with
        | none => .inl (.error (b "CANNOT_DETERMINE_MAIN_MOD"))
        | some mainMod =>
          .inr <|
            -- Read all src/*.lean to extract imports and copy into sub/src/
            (rmTreeMachine subDir).bind fun () =>
            (PosixMachine.ofFree (mkdirIfMissingFree subDir)).bind fun _ =>
            (PosixMachine.ofFree (mkdirIfMissingFree subSrc)).bind fun _ =>
            (PosixMachine.loop (leanRels, ([] : List (Bytes × List Bytes))) fun (rem, accDeps) =>
              PosixMachine.doneOr (A := (List Bytes × List (Bytes × List Bytes)) ⊕ List (Bytes × List Bytes)) <|
                match rem with
                | [] => .inl (.inr accDeps)
                | rel :: rest =>
                  let srcP := joinPath srcRoot rel
                  let dstP := joinPath subSrc rel
                  .inr <|
                    (readFileBytesMachine srcP).bind fun rRes =>
                      PosixMachine.doneOr (A := (List Bytes × List (Bytes × List Bytes)) ⊕ List (Bytes × List Bytes)) <|
                        match rRes with
                        | .error _ => .inl (.inl (rest, accDeps))
                        | .ok raw =>
                          .inr <|
                            (PosixMachine.ofFree (ensureParentsFree subSrc rel)).bind fun () =>
                            (writeFileBytesMachine dstP raw 0o644).map fun _ =>
                              let mName := pathToModName rel
                              let imps := parseImportsFromLean raw
                              Sum.inl (rest, (mName, imps) :: accDeps)
            ).bind fun modDeps0 =>
            let allImps := dedupBytes (modDeps0.foldl (fun acc (_, xs) => acc ++ xs) [])
            let kernelCandidates : List Bytes :=
              ([b "LojitaKernel/Kernel.lean", b "LojitaKernel/DaemonTransport.lean"]).filter fun rel =>
                let m := pathToModName rel
                allImps.contains m && !(modDeps0.any (fun p => p.1 == m))
            (PosixMachine.loop (kernelCandidates, modDeps0) fun (kRem, kAcc) =>
              PosixMachine.doneOr (A := (List Bytes × List (Bytes × List Bytes)) ⊕ List (Bytes × List Bytes)) <|
                match kRem with
                | [] => .inl (.inr kAcc)
                | kRel :: kRest =>
                  let kSrcP := joinPath ws kRel
                  let kDstP := joinPath subSrc kRel
                  .inr <|
                    (readFileBytesMachine kSrcP).bind fun kr =>
                      PosixMachine.doneOr (A := (List Bytes × List (Bytes × List Bytes)) ⊕ List (Bytes × List Bytes)) <|
                        match kr with
                        | .error _ => .inl (.inl (kRest, kAcc))
                        | .ok kRaw =>
                          .inr <|
                            (PosixMachine.ofFree (ensureParentsFree subSrc kRel)).bind fun () =>
                            (writeFileBytesMachine kDstP kRaw 0o644).map fun _ =>
                              Sum.inl (kRest, (pathToModName kRel, parseImportsFromLean kRaw) :: kAcc)
            ).bind fun modDeps =>
              -- Keep only transitive dependencies of mainMod (avoid compiling dead scratch files)
              let allOrdered := topoSortMods modDeps
              let reachable : List Bytes :=
                let rec dfs (fuel : Nat) (vis : List Bytes) (m : Bytes) : List Bytes :=
                  match fuel with
                  | 0 => vis
                  | f' + 1 =>
                    if vis.contains m then vis
                    else
                      let ds := match modDeps.find? (fun p => p.1 == m) with | some (_, xs) => xs | none => []
                      ds.foldl (fun v d => if modDeps.any (fun p => p.1 == d) then dfs f' v d else v) (m :: vis)
                dfs (allOrdered.length + 2) [] mainMod
              let ordered := allOrdered.filter (fun m => reachable.contains m)
              let mainWrapper :=
                b "import " ++ mainMod ++ b "\n" ++
                b "import Lojita.Runtime.WorldRunner\n\n" ++
                b "def main (args : List String) : IO UInt32 :=\n" ++
                b "  Lojita.Runtime.WorldRunner.processMain " ++ mainMod ++ b ".app args\n"
              let compileSh := generateCompileSh ordered
              (writeFileBytesMachine (joinPath subSrc (b "Main.lean")) mainWrapper 0o644).bind fun _ =>
              (writeFileBytesMachine (joinPath subDir (b "compile.sh")) compileSh 0o755).bind fun _ =>
              (runCmdBoundedMachine (b "/usr/bin/tar") [b "-czf", tarPath, b "-C", subDir, b "."] none [] 60000).bind fun tRes =>
                PosixMachine.doneOr (A := Except Bytes Bytes) <|
                  match tRes with
                  | .ok (0, _) =>
                    .inr <|
                      (saveTaskStateMachine ws { st0 with status := b "PACKAGED", note := b "main=" ++ mainMod ++ b " mods=" ++ natToBytes ordered.length }).map fun _ =>
                        .ok (b "PACKAGED iid=" ++ iid ++ b " main=" ++ mainMod ++ b " mods=" ++ natToBytes ordered.length)
                  | _ => .inl (.error (b "TAR_PACK_FAILED"))

/- ## 5. Stage 3B: Run `programbench eval` Using Zero-Bloat `.lojita/lojita-docker-wrap` -/

private def jField? (jv : JVal) (k : String) : Option JVal :=
  match jv with
  | .obj fs => (fs.find? (fun p => p.1 == b k)).map Prod.snd
  | _       => none

private def parseEvalStats (raw : Bytes) : Nat × Nat × Bytes :=
  match parseJson raw with
  | none => (0, 0, b "EVAL_JSON_PARSE_ERR")
  | some jv =>
    let errC :=
      match jField? jv "error_code" with
      | some (.str s) => s
      | _ => []
    match jField? jv "test_results" with
    | some (.arr rs) =>
      let passed := rs.foldl (fun acc item =>
        match jField? item "status" with
        | some (.str s) => if s == b "passed" then acc + 1 else acc
        | _ => acc
      ) 0
      (passed, rs.length, errC)
    | _ => (0, 0, errC)

private def fmtPct (passed total : Nat) : Bytes :=
  if total == 0 then b "0.0"
  else
    let tenths := (passed * 1000) / total
    natToBytes (tenths / 10) ++ b "." ++ natToBytes (tenths % 10)

private def countTaskActiveBranches (raw : Bytes) : Nat :=
  match parseJson raw with
  | none => 1
  | some jv =>
    match jField? jv "branches" with
    | some (.obj brs) =>
      let n := brs.foldl (fun acc (_, bval) =>
        let isIgn := match jField? bval "ignored" with | some (.bool true) => true | _ => false
        if isIgn then acc else acc + 1
      ) 0
      max 1 n
    | _ => 1

/-- Sweep any leaked `programbench-compiled/<iid>:*` containers and images left behind if `programbench eval` timed out. -/
def sweepEvalLeaksMachine (iid : Bytes) :=
  let prefixImg := b "programbench-compiled/" ++ iid ++ b ":"
  (runCmdBoundedMachine (b "/usr/bin/docker") [b "ps", b "-a", b "--format", b "{{.ID}}\t{{.Image}}"] none [] 15000 65536).bind fun psR =>
    let ctrIds : List Bytes :=
      match psR with
      | .ok (0, out) =>
        (splitByte 10 out).filterMap fun l =>
          match splitByte 9 (trimBytes l) with
          | cid :: imgB :: _ =>
            if hasPrefixBytes prefixImg (trimBytes imgB) && !(trimBytes cid).isEmpty then some (trimBytes cid)
            else none
          | _ => none
      | _ => []
    (PosixMachine.doneOr (A := Unit) <|
      if ctrIds.isEmpty then .inl ()
      else .inr ((runCmdBoundedMachine (b "/usr/bin/docker") (b "rm" :: b "-f" :: ctrIds) none [] 30000 8192).map fun _ => ())
    ).bind fun () =>
      (runCmdBoundedMachine (b "/usr/bin/docker") [b "images", b "--format", b "{{.Repository}}:{{.Tag}}"] none [] 15000 65536).bind fun imR =>
        let imgRefs : List Bytes :=
          match imR with
          | .ok (0, out) =>
            (splitByte 10 out).filterMap fun l =>
              let t := trimBytes l
              if hasPrefixBytes prefixImg t then some t else none
          | _ => []
        PosixMachine.doneOr (A := Unit) <|
          if imgRefs.isEmpty then .inl ()
          else .inr ((runCmdBoundedMachine (b "/usr/bin/docker") (b "rmi" :: b "-f" :: imgRefs) none [] 60000 8192).map fun _ => ())

def evalTaskMachine (ws iid : Bytes) :=
  let tDir := taskRunDir ws iid
  let tarSrc := joinPath tDir (b "submission.tar.gz")
  let evalRoot := joinPath tDir (b "eval")
  let evalInstDir := joinPath evalRoot iid
  let evalTarDst := joinPath evalInstDir (b "submission.tar.gz")
  let evalJsonPath := joinPath evalInstDir (iid ++ b ".eval.json")
  let evalLogPath := joinPath tDir (b "eval_runner.log")
  let wrapBin := joinPath ws (b ".lojita/lojita-docker-wrap")
  let testsMetaPath := joinPath (joinPath (b "/root/pb-venv/lib/python3.12/site-packages/programbench/data/tasks") iid) (b "tests.json")
  let branchWorkers : Nat := 4
  (loadTaskStateMachine ws iid).bind fun st0 =>
  (readFileBytesMachine testsMetaPath).bind fun tmRes =>
  let nBranches := match tmRes with | .ok raw => countTaskActiveBranches raw | .error _ => 1
  let baseTimeoutMs := computeEvalTimeoutMs nBranches branchWorkers
  let evalTimeoutMs :=
    if st0.tier >= 4 || iid == b "jgm__pandoc.5caad90" then max baseTimeoutMs 7200000
    else if st0.tier >= 3 then max baseTimeoutMs 3600000
    else max baseTimeoutMs 2400000
  (PosixMachine.ofFree readClockSecFree).bind fun t0 =>
  (saveTaskStateMachine ws { st0 with status := b "EVALUATING" }).bind fun _ =>
  (rmTreeMachine evalRoot).bind fun () =>
  (PosixMachine.ofFree (mkdirIfMissingFree evalRoot)).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree evalInstDir)).bind fun _ =>
  (copyFileSimpleMachine tarSrc evalTarDst 0o644).bind fun cpR =>
    PosixMachine.doneOr (A := Except Bytes Bytes) <|
      match cpR with
      | .error e => .inl (.error (b "COPY_SUBMISSION_TAR_FAILED: " ++ e))
      | .ok () =>
        .inr <|
          let envOv := [
            (b "PROGRAMBENCH_DOCKER_EXECUTABLE", wrapBin),
            (b "LOJITA_OPT_SDK", joinPath ws (b ".lojita/pb-opt-lojita/sdk"))
          ]
          let pbArgs := [
            b "eval", evalRoot,
            b "--filter", b "^" ++ iid ++ b "$",
            b "--image-tag", b "task_cleanroom_v6",
            b "--docker-cpus", b "4",
            b "-w", b "1",
            b "-b", natToBytes branchWorkers,
            b "--force"
          ]
          (runCmdBoundedMachine (b "/root/pb-venv/bin/programbench") pbArgs (some ws) envOv evalTimeoutMs 262144).bind fun eRes =>
          (sweepEvalLeaksMachine iid).bind fun () =>
          (PosixMachine.ofFree readClockSecFree).bind fun t1 =>
            let dt := if t1 >= t0 then t1 - t0 else 0
            let (rc, out) := match eRes with | .ok p => p | .error e => (1, e)
            (writeFileBytesMachine evalLogPath out 0o644).bind fun _ =>
            (readFileBytesMachine evalJsonPath).bind fun jRes =>
              match jRes with
              | .ok jRaw =>
                let (passed, total, errC) := parseEvalStats jRaw
                let pct := fmtPct passed total
                let finalStatus := if !errC.isEmpty && total == 0 then b "FAILED" else b "DONE"
                let st1 : TaskState := {
                  st0 with
                  status    := finalStatus
                  scorePct  := pct
                  passed    := passed
                  total     := total
                  evalSec   := dt
                  errorCode := errC
                }
                (saveTaskStateMachine ws st1).map fun _ =>
                  .ok (b "EVAL_DONE iid=" ++ iid ++ b " score=" ++ pct ++ b "% (" ++ natToBytes passed ++ b "/" ++ natToBytes total ++ b ") branches=" ++ natToBytes nBranches ++ b " err=" ++ errC)
              | .error _ =>
                let st1 : TaskState := {
                  st0 with
                  status    := b "FAILED"
                  evalSec   := dt
                  errorCode := b "EVAL_NO_JSON_RC_" ++ natToBytes rc
                }
                (saveTaskStateMachine ws st1).map fun _ =>
                  .error (b "EVAL_FAILED iid=" ++ iid ++ b " rc=" ++ natToBytes rc ++ b " branches=" ++ natToBytes nBranches)

/- ## 6. Stage 4: Persist Complete Logs, Push to GitHub `Lojita_System`, Reclaim Docker Image -/

private def copyOptFileMachine (src dst : Bytes) :=
  (PosixMachine.ofFree (checkExistsFree src)).bind fun ex =>
    PosixMachine.doneOr (A := Unit) <|
      if !ex then .inl ()
      else .inr ((copyFileSimpleMachine src dst 0o644).map fun _ => ())

private def gzipOptFileMachine (src dst : Bytes) :=
  (PosixMachine.ofFree (checkExistsFree src)).bind fun ex =>
    PosixMachine.doneOr (A := Unit) <|
      if !ex then .inl ()
      else .inr ((gzipFileMachine src dst).map fun _ => ())

private def copyAllLeanSrcToPubMachine (srcRoot dstRoot : Bytes) :=
  (PosixMachine.ofFree (mkdirIfMissingFree dstRoot)).bind fun _ =>
  (scanLeanFilesMachine srcRoot).bind fun rels =>
    PosixMachine.loop rels fun rem =>
      PosixMachine.doneOr (A := List Bytes ⊕ Unit) <|
        match rem with
        | [] => .inl (.inr ())
        | r :: rs =>
          .inr <|
            (PosixMachine.ofFree (ensureParentsFree dstRoot r)).bind fun () =>
            (copyFileSimpleMachine (joinPath srcRoot r) (joinPath dstRoot r) 0o644).map fun _ =>
              .inl rs

private def copyChildNodeLogsMachine (nodesRoot dstNodesRoot : Bytes) :=
  (FsLib.readDir hIo hFs nodesRoot).bind fun dRes =>
    PosixMachine.doneOr (A := Unit) <|
      match dRes with
      | .err _ | .wouldBlock _ => .inl ()
      | .ok entries =>
        let subNames := entries.filterMap fun e =>
          if e.name.head? == some 46 then none else some e.name
        .inr <|
          PosixMachine.loop subNames fun rem =>
            PosixMachine.doneOr (A := List Bytes ⊕ Unit) <|
              match rem with
              | [] => .inl (.inr ())
              | nm :: rest =>
                let cDir := joinPath nodesRoot nm
                let dDir := joinPath dstNodesRoot nm
                .inr <|
                  (PosixMachine.ofFree (mkdirIfMissingFree dstNodesRoot)).bind fun _ =>
                  (PosixMachine.ofFree (mkdirIfMissingFree dDir)).bind fun _ =>
                  (gzipOptFileMachine (joinPath cDir (b ".node/codex_events.jsonl")) (joinPath dDir (b "codex_events.jsonl.gz"))).bind fun () =>
                  (copyOptFileMachine (joinPath cDir (b ".node/codex_last_msg.txt")) (joinPath dDir (b "codex_last_msg.txt"))).bind fun () =>
                  (gzipOptFileMachine (joinPath cDir (b ".node/agy_events.jsonl")) (joinPath dDir (b "agy_events.jsonl.gz"))).bind fun () =>
                  (copyOptFileMachine (joinPath cDir (b ".node/agy_last_msg.txt")) (joinPath dDir (b "agy_last_msg.txt"))).bind fun () =>
                  (copyOptFileMachine (joinPath cDir (b ".node/agy_stderr.log")) (joinPath dDir (b "agy_stderr.log"))).bind fun () =>
                  (copyOptFileMachine (joinPath cDir (b ".node/ledger")) (joinPath dDir (b "ledger"))).bind fun () =>
                  (copyOptFileMachine (joinPath cDir (b ".node/checkpoint/log")) (joinPath dDir (b "checkpoint.log"))).map fun () =>
                    .inl rest

private def buildResultJsonLine (st : TaskState) : Bytes :=
  b "{\"iid\":" ++ jsonStr st.iid ++
  b ",\"tier\":" ++ natToBytes st.tier ++
  b ",\"status\":" ++ jsonStr st.status ++
  b ",\"score_pct\":" ++ jsonStr (if st.scorePct.isEmpty then b "0.0" else st.scorePct) ++
  b ",\"passed\":" ++ natToBytes st.passed ++
  b ",\"total\":" ++ natToBytes st.total ++
  b ",\"solve_sec\":" ++ natToBytes st.solveSec ++
  b ",\"eval_sec\":" ++ natToBytes st.evalSec ++
  b ",\"error_code\":" ++ jsonStr st.errorCode ++
  b ",\"note\":" ++ jsonStr st.note ++ b "}\n"

private def rebuildSummaryMdMachine (ws : Bytes) :=
  let resPath := joinPath (benchPubDir ws) (b "results.jsonl")
  let sumPath := joinPath (benchPubDir ws) (b "summary.md")
  (readFileBytesMachine resPath).bind fun r =>
    let lines := match r with
      | .ok raw => (splitByte 10 raw).filter (fun l => !(trimBytes l).isEmpty)
      | .error _ => []
    let rows := lines.filterMap fun l =>
      match parseJson l with
      | some jv =>
        let sStr (k : String) := match jField? jv k with | some (.str s) => s | _ => []
        let sNat (k : String) := match jField? jv k with | some (.num n) => (LojitaSys.Chassis.JsonRpc.parseNatBytes n).getD 0 | _ => 0
        some (
          b "| `" ++ sStr "iid" ++ b "` | T" ++ natToBytes (sNat "tier") ++
          b " | " ++ sStr "status" ++
          b " | " ++ sStr "score_pct" ++ b "% (" ++ natToBytes (sNat "passed") ++ b "/" ++ natToBytes (sNat "total") ++ b ")" ++
          b " | " ++ natToBytes (sNat "solve_sec") ++ b "s / " ++ natToBytes (sNat "eval_sec") ++ b "s" ++
          b " | " ++ sStr "error_code" ++ b " |"
        )
      | none => none
    let body :=
      b "# ProgramBench Full-Suite Running Results\n\n" ++
      b "- Completed records: **" ++ natToBytes rows.length ++ b "**\n\n" ++
      b "| Instance | Tier | Status | Score | Solve / Eval | Error |\n" ++
      b "| :--- | :---: | :---: | ---: | :---: | :--- |\n" ++
      joinLines rows ++ [10]
    writeFileBytesMachine sumPath body 0o644

def publishTaskMachine (ws iid : Bytes) (reclaimImage : Bool := true) :=
  let tDir := taskRunDir ws iid
  let nodeDir := joinPath tDir (b "node")
  let pubRoot := benchPubDir ws
  let pubRunDir := joinPath (joinPath pubRoot (b "runs")) iid
  let resPath := joinPath pubRoot (b "results.jsonl")
  let img := imageNameForIid iid
  (loadTaskStateMachine ws iid).bind fun st =>
  (PosixMachine.ofFree (mkdirIfMissingFree (joinPath ws (b "benchmarks")))).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree pubRoot)).bind fun _ =>
  (PosixMachine.ofFree (mkdirIfMissingFree (joinPath pubRoot (b "runs")))).bind fun _ =>
  (rmTreeMachine pubRunDir).bind fun () =>
  (PosixMachine.ofFree (mkdirIfMissingFree pubRunDir)).bind fun _ =>
  -- 1. Mirror complete logs & verified Lean sources to benchmarks/programbench/runs/<iid>/
  (writeFileBytesMachine (joinPath pubRunDir (b "state.kv")) (formatTaskState st) 0o644).bind fun _ =>
  (copyOptFileMachine (joinPath nodeDir (b "spec/prompt.txt")) (joinPath pubRunDir (b "prompt.txt"))).bind fun () =>
  (copyOptFileMachine (joinPath tDir (b "sub/compile.sh")) (joinPath pubRunDir (b "compile.sh"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/ledger")) (joinPath pubRunDir (b "ledger"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/checkpoint/log")) (joinPath pubRunDir (b "checkpoint.log"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/codex_last_msg.txt")) (joinPath pubRunDir (b "codex_last_msg.txt"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/codex_stderr.log")) (joinPath pubRunDir (b "codex_stderr.log"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/agy_last_msg.txt")) (joinPath pubRunDir (b "agy_last_msg.txt"))).bind fun () =>
  (copyOptFileMachine (joinPath nodeDir (b ".node/agy_stderr.log")) (joinPath pubRunDir (b "agy_stderr.log"))).bind fun () =>
  (copyOptFileMachine (joinPath tDir (b "solve_orch.log")) (joinPath pubRunDir (b "solve_orch.log"))).bind fun () =>
  (copyOptFileMachine (joinPath tDir (b "eval_runner.log")) (joinPath pubRunDir (b "eval_runner.log"))).bind fun () =>
  (gzipOptFileMachine (joinPath nodeDir (b ".node/codex_events.jsonl")) (joinPath pubRunDir (b "codex_events.jsonl.gz"))).bind fun () =>
  (gzipOptFileMachine (joinPath nodeDir (b ".node/agy_events.jsonl")) (joinPath pubRunDir (b "agy_events.jsonl.gz"))).bind fun () =>
  (gzipOptFileMachine (joinPath (joinPath (joinPath tDir (b "eval")) iid) (iid ++ b ".eval.json")) (joinPath pubRunDir (b "eval.json.gz"))).bind fun () =>
  (copyAllLeanSrcToPubMachine (joinPath nodeDir (b "src")) (joinPath pubRunDir (b "src"))).bind fun () =>
  (copyChildNodeLogsMachine (joinPath nodeDir (b "nodes")) (joinPath pubRunDir (b "nodes"))).bind fun () =>
  -- 2. Append results.jsonl & rebuild summary.md
  (PosixMachine.ofFree (appendFileFree resPath (buildResultJsonLine st))).bind fun _ =>
  (rebuildSummaryMdMachine ws).bind fun _ =>
  -- 3. Git add + commit + push to github Lojita_System
  let commitMsg :=
    b "bench(programbench): " ++ iid ++ b " " ++ st.status ++
    b " score=" ++ (if st.scorePct.isEmpty then b "0.0" else st.scorePct) ++
    b "% (" ++ natToBytes st.passed ++ b "/" ++ natToBytes st.total ++ b ")"
  (runCmdBoundedMachine (b "/usr/bin/git") [b "add", b "benchmarks/programbench"] (some ws) [] 60000).bind fun _ =>
  (runCmdBoundedMachine (b "/usr/bin/git") [b "commit", b "-m", commitMsg] (some ws) [] 60000).bind fun _ =>
  (runCmdBoundedMachine (b "/usr/bin/git") [b "push", b "github", b "refactor/canonical-slim"] (some ws) [] 120000).bind fun pRes =>
    -- 4. Reclaim task Docker image & heavy scratch subdirs to keep disk footprint constant across all 200 tasks
    (PosixMachine.doneOr (A := Unit) <|
      if !reclaimImage then .inl ()
      else .inr (
        (runCmdBoundedMachine (b "/usr/bin/docker") [b "rmi", img] none [] 60000).bind fun _ =>
        (runCmdBoundedMachine (b "/usr/bin/docker") [b "image", b "prune", b "-f"] none [] 60000).map fun _ => ()
      )
    ).bind fun () =>
    (rmTreeMachine (joinPath tDir (b "ref"))).bind fun () =>
    (rmTreeMachine (joinPath tDir (b "eval"))).bind fun () =>
    (rmTreeMachine (joinPath tDir (b "sub"))).bind fun () =>
    (rmTreeMachine (joinPath tDir (b "submission.tar.gz"))).bind fun () =>
    (rmTreeMachine nodeDir).map fun () =>
      let pushNote := match pRes with | .ok (0, _) => b "pushed=ok" | _ => b "pushed=warn"
      (Except.ok (b "PUBLISHED iid=" ++ iid ++ b " status=" ++ st.status ++ b " score=" ++ st.scorePct ++ b "% " ++ pushNote) : Except Bytes Bytes)

end LojitaSys.ProgramBench.TaskOps
