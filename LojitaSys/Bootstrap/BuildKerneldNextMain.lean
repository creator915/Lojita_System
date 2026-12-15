import LojitaSys.ProgramBench.TaskOps

namespace LojitaSys.Bootstrap.BuildKerneldNextMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle
open Ownership.PosixFunctor
open LojitaSys.Chassis.JsonRpc LojitaSys.Chassis.OrchEngine
open LojitaSys.ProgramBench.TaskOps

private def wsRoot : Bytes :=
  b "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp"

private def tcRoot : Bytes :=
  b "/root/.elan/toolchains/leanprover--lean4---v4.36.0"

private def leanBin : Bytes := tcRoot ++ b "/bin/lean"
private def leancBin : Bytes := tcRoot ++ b "/bin/leanc"
private def ccBin : Bytes := b "/usr/bin/cc"
private def buildDir : Bytes := wsRoot ++ b "/.lojita/kerneld-next-build"

private def mods : List (String × String) := [
  ("LojitaSys/Closure", "Sha256"),
  ("LojitaSys/Cache",   "Spec"),
  ("LojitaDaemonNext",  "ExtCount"),
  ("LojitaDaemonNext",  "KernelLimitsNext"),
  ("LojitaDaemonNext",  "KernelGuardNext"),
  ("LojitaDaemonNext",  "SyntaxTriageNext"),
  ("LojitaDaemonNext",  "ElabGuardNext"),
  ("LojitaDaemonNext",  "CompileGuardNext"),
  ("LojitaDaemonNext",  "NixCacheBridge"),
  ("LojitaDaemonNext",  "DriverNext"),
  ("LojitaDaemonNext",  "ServerDaemonNext"),
  ("LojitaDaemonNext",  "WorkerPoolNext"),
  ("LojitaDaemonNext",  "Main")
]

private def flatObjTag (dir name : String) : String :=
  (dir.replace "/" "_") ++ "__" ++ name

private def buildEnv : List (Bytes × Bytes) :=
  let lp := buildDir ++ b ":" ++ wsRoot ++ b "/.lake/build/lib/lean:" ++ tcRoot ++ b "/lib/lean"
  let pathVal := tcRoot ++ b "/bin:/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
  [ (b "LEAN_SYSROOT", tcRoot),
    (b "LEAN_PATH", lp),
    (b "PATH", pathVal),
    (b "LC_ALL", b "C.UTF-8"),
    (b "LANG", b "C.UTF-8") ]

private def pmPure {A : Type} (a : A) :=
  PosixMachine.ofFree (Δ := CoreCaps) (.pure a)

private def eitherMachine {S₁ S₂ A : Type} :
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

private def compileLeanModsMachine :=
  PosixMachine.loop mods fun rem =>
    PosixMachine.doneOr (A := List (String × String) ⊕ Except Bytes Unit) <|
      match rem with
      | [] => .inl (.inr (.ok ()))
      | (dir, name) :: rest =>
        .inr <|
          let olean := buildDir ++ b "/" ++ b dir ++ b "/" ++ b name ++ b ".olean"
          let cFile := buildDir ++ b "/" ++ b (flatObjTag dir name) ++ b ".c"
          let src := b dir ++ b "/" ++ b name ++ b ".lean"
          (writeOut (b "[lean] " ++ src ++ [10])).bind fun () =>
          (runCmdBoundedMachine leanBin [b "-R", wsRoot, b "-o", olean, b "-c", cFile, src]
            (some wsRoot) buildEnv 120000).bind fun r =>
            match r with
            | .ok (0, _) => pmPure (.inl rest)
            | .ok (rc, out) =>
              pmPure (.inr (.error (b "LEAN_FAILED(" ++ b dir ++ b "/" ++ b name ++ b ", rc=" ++ natToBytes rc ++ b "):\n" ++ out)))
            | .error e =>
              pmPure (.inr (.error (b "LEAN_ERR(" ++ b dir ++ b "/" ++ b name ++ b "): " ++ e)))

private def compileCObjectsMachine :=
  PosixMachine.loop mods fun rem =>
    PosixMachine.doneOr (A := List (String × String) ⊕ Except Bytes Unit) <|
      match rem with
      | [] => .inl (.inr (.ok ()))
      | (dir, name) :: rest =>
        .inr <|
          let tag := flatObjTag dir name
          let cFile := buildDir ++ b "/" ++ b tag ++ b ".c"
          let oFile := buildDir ++ b "/" ++ b tag ++ b ".o"
          let args := [b "-O2", b "-I", tcRoot ++ b "/include", b "-ffp-contract=off", b "-fPIC", b "-c", cFile, b "-o", oFile]
          (writeOut (b "[cc] " ++ b tag ++ b ".c\n")).bind fun () =>
          (runCmdBoundedMachine ccBin args (some wsRoot) buildEnv 120000).bind fun r =>
            match r with
            | .ok (0, _) => pmPure (.inl rest)
            | .ok (rc, out) =>
              pmPure (.inr (.error (b "CC_FAILED(" ++ b tag ++ b ", rc=" ++ natToBytes rc ++ b "):\n" ++ out)))
            | .error e =>
              pmPure (.inr (.error (b "CC_ERR(" ++ b tag ++ b "): " ++ e)))

private def linkDaemonMachine :=
  let objs := mods.map fun (dir, name) => buildDir ++ b "/" ++ b (flatObjTag dir name) ++ b ".o"
  let tmpBin := wsRoot ++ b "/.lojita/lojita-kerneld-next.new"
  let finalBin := wsRoot ++ b "/.lojita/lojita-kerneld-next"
  let args :=
    [b "-o", tmpBin] ++ objs ++
    [ b "-L", wsRoot ++ b "/.lake/build/lib",
      b "-L", wsRoot ++ b "/.lake/build/lib/lean",
      b "-Wl,--start-group",
      b "-llojita_Lojita", b "-llojita_LojitaCtx", b "-lposix_host", b "-leval_guard", b "-ltree_cas",
      b "-Wl,--end-group",
      b "-lcrypto", b "-rdynamic" ]
  (writeOut (b "[leanc] linking .lojita/lojita-kerneld-next.new\n")).bind fun () =>
  (runCmdBoundedMachine leancBin args (some wsRoot) buildEnv 180000).bind fun r =>
    match r with
    | .ok (0, _) =>
      PosixMachine.ofFree (A := Except Bytes Unit) do
        let ren ← FreeSys.call (PolyOp.mutate (.graph (.rename none tmpBin none finalBin false false))).toSys hFs
        match ren with
        | .ok () => return .ok ()
        | _ => return .error (b "RENAME_FAILED: lojita-kerneld-next")
    | .ok (rc, out) =>
      pmPure (.error (b "LINK_FAILED(rc=" ++ natToBytes rc ++ b "):\n" ++ out))
    | .error e =>
      pmPure (.error (b "LINK_ERR: " ++ e))

private def writeSmallFileFree (path content : Bytes) : FreeSys CoreCaps Unit := do
  let fRes ← FreeSys.call (PolyOp.acquire (.openFile none path
    { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs
  match fRes with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd (ByteArray.mk content.toArray) none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    pure ()
  | _ => pure ()

private def stopOldAndSpawnNewMachine (workersArg : Bytes) :=
  let sock := wsRoot ++ b "/.lojita/kerneld.sock"
  let pidFile := wsRoot ++ b "/.lojita/kerneld.pid"
  let casDir := wsRoot ++ b "/.lojita/cas"
  let libDir := wsRoot ++ b "/.lake/build/lib/lean"
  let logFile := wsRoot ++ b "/.lojita/kerneld-next.log"
  let binPath := wsRoot ++ b "/.lojita/lojita-kerneld-next"
  -- Step 1: Read old PID and kill cleanly, plus sweep worker cgroups
  (readFileBytesMachine pidFile).bind fun oldPidRes =>
    (PosixMachine.ofFree (A := Unit) do
      -- Sweep any worker cgroups
      for i in [:16] do
        let cgKill := b "/sys/fs/cgroup/lojita-sandbox/workers/worker-" ++ natToBytes i ++ b "/cgroup.kill"
        writeSmallFileFree cgKill (b "1\n")
      match oldPidRes with
      | .ok bs =>
        let pStr := trimBytes bs
        if !pStr.isEmpty then
          -- Kill via /bin/kill (direct execve not needed if we don't have kill syscall, use posix_kill? Let's check!)
          pure ()
      | _ => pure ()
      pure ()
    ).bind fun () =>
    let killOld :=
      PosixMachine.doneOr (A := Unit) <|
        match oldPidRes with
        | .ok bs =>
          let pStr := trimBytes bs
          if !pStr.isEmpty then
            .inr <|
              (runCmdBoundedMachine (b "/usr/bin/kill") [b "-TERM", pStr] (some wsRoot) [] 3000).bind fun _ =>
              (PosixMachine.ofFree (A := Unit) do
                let _ ← FreeSys.call (PolyOp.await (.sleep 300000000)).toSys hClock
                pure ()).bind fun () =>
              (runCmdBoundedMachine (b "/usr/bin/kill") [b "-KILL", pStr] (some wsRoot) [] 3000).map fun _ => ()
          else
            .inl ()
        | _ => .inl ()
    killOld.bind fun () =>
    -- Step 2: Spawn detached new pooled daemon with safe env defaults
    (PosixMachine.ofFree (A := Except Bytes Unit) do
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none sock false))).toSys hFs
      let nfd ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
      let lfd ← FreeSys.call (PolyOp.acquire (.openFile none logFile
        { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs
      let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
      let baseEnv := match eRes with | .ok xs => xs | _ => []
      -- Generous finite-cage defaults for high-RAM/multi-core hosts; caller env vars take precedence!
      let defaultEnv : List (Bytes × Bytes) := [
        (b "LOJITA_WORKERS", workersArg),
        (b "LOJITA_REQUIRE_CGROUP", b "1"),
        (b "LOJITA_PRELOAD_MATHLIB", b "0"),
        (b "LOJITA_CACHE_CONF", wsRoot ++ b "/.lojita/cache.conf"),
        (b "LOJITA_MAX_HEARTBEATS", b "200000"),
        (b "LOJITA_MAX_REC_DEPTH", b "2048"),
        (b "LOJITA_CBV_MAX_STEPS", b "100000"),
        (b "LOJITA_CODEGEN_MAX_HEARTBEATS", b "400000"),
        (b "LOJITA_CODEGEN_MAX_REC_DEPTH", b "4096"),
        (b "LOJITA_EVAL_HEARTBEATS_K", b "5000"),
        (b "LOJITA_MAX_MEM_MB", b "12288"),
        (b "LOJITA_REQ_DELTA_MEM_MB", b "6144"),
        (b "LOJITA_PARENT_MEM_MAX", b "206158430208"),
        (b "LOJITA_POOL_MEM_MAX", b "171798691840"),
        (b "LOJITA_WORKER_CGROUP_ROOT", b "/sys/fs/cgroup/lojita-sandbox/workers"),
        (b "LOJITA_WORKER_MEM_MAX", b "17179869184"),
        (b "LOJITA_WORKER_SWAP_MAX", b "0"),
        (b "LOJITA_WORKER_CPU_MAX", b "800000 100000"),
        (b "LOJITA_WORKER_PIDS_MAX", b "256"),
        (b "LOJITA_CHECK_TIMEOUT_MS", b "60000"),
        (b "LOJITA_EVAL_TIMEOUT_MS", b "30000"),
        (b "LOJITA_BUILD_TIMEOUT_MS", b "180000"),
        (b "LOJITA_HOST_MIN_AVAIL_MB", b "16384"),
        (b "LC_ALL", b "C.UTF-8"),
        (b "LANG", b "C.UTF-8")
      ]
      let effEnv := mergeEnv defaultEnv baseEnv
      match nfd, lfd with
      | .ok nullFd, .ok logFd =>
        let spec : SpawnSpec := {
          program         := binPath
          argv            := [binPath, sock, casDir, libDir]
          envOverride     := some effEnv
          cwd             := some wsRoot
          fdMap           := [(nullFd, 0), (logFd, 1), (logFd, 2)]
          newProcessGroup := true
        }
        let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd logFd)).toSys hIo
        match ch with
        | .ok cfd =>
          let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
          return .ok ()
        | _ => return .error (b "SPAWN_DAEMON_FAILED")
      | _, _ => return .error (b "OPEN_LOG_FAILED")
    ).bind fun spRes =>
      eitherMachine <|
        match spRes with
        | .error e => .inl ((writeErr (e ++ [10])).map fun () => (1 : UInt32))
        | .ok () =>
          .inr <|
            let pingSrc := b "namespace Gen.BootPing\ndef ok : Nat := 1\nend Gen.BootPing\n"
            (PosixMachine.loop (0 : Nat) fun tries =>
              PosixMachine.doneOr (A := Nat ⊕ Bool) <|
                if tries >= 120 then .inl (.inr false)
                else
                  .inr <|
                    (runOverUnixOracle hIo hNet sock (.checkModule [] (.inline pingSrc))).bind fun pRes =>
                      match pRes with
                      | .ok (.ok _) => pmPure (.inr true)
                      | _ =>
                        PosixMachine.ofFree (A := Nat ⊕ Bool) do
                          let _ ← FreeSys.call (PolyOp.await (.sleep 250000000)).toSys hClock
                          return .inl (tries + 1)
            ).bind fun ready =>
              eitherMachine <|
                if ready then
                  .inl <|
                    (readFileBytesMachine pidFile).bind fun pf =>
                      let pidBs := match pf with | .ok x => trimBytes x | _ => b "?"
                      (writeOut (b "READY lojita-kerneld-next pid=" ++ pidBs ++ b " workers=" ++ workersArg ++ [10])).map fun () => (0 : UInt32)
                else
                  .inr <|
                    (writeErr (b "ERROR: lojita-kerneld-next failed to become ready\n")).map fun () => (1 : UInt32)

private def runBuildStep :=
  (PosixMachine.ofFree (A := Unit) do
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none buildDir 0o755))).toSys hFs
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (buildDir ++ b "/LojitaSys") 0o755))).toSys hFs
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (buildDir ++ b "/LojitaSys/Closure") 0o755))).toSys hFs
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (buildDir ++ b "/LojitaSys/Cache") 0o755))).toSys hFs
    let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (buildDir ++ b "/LojitaDaemonNext") 0o755))).toSys hFs
    pure ()
  ).bind fun () =>
  compileLeanModsMachine.bind fun r1 =>
    eitherMachine <|
      match r1 with
      | .error e => .inl ((writeErr (e ++ [10])).map fun () => false)
      | .ok () =>
        .inr <|
          compileCObjectsMachine.bind fun r2 =>
            eitherMachine <|
              match r2 with
              | .error e => .inl ((writeErr (e ++ [10])).map fun () => false)
              | .ok () =>
                .inr <|
                  linkDaemonMachine.bind fun r3 =>
                    eitherMachine <|
                      match r3 with
                      | .error e => .inl ((writeErr (e ++ [10])).map fun () => false)
                      | .ok () => .inr ((writeOut (b "BUILD_OK .lojita/lojita-kerneld-next\n")).map fun () => true)

def app :=
  (PosixMachine.ofFree (A := List Bytes) do
    let r : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    return match r with | .ok xs => xs | _ => []
  ).bind fun args =>
    let doBuild := args.isEmpty || args.any (fun a => a == b "build" || a == b "all")
    let doRestart := args.isEmpty || args.any (fun a => a == b "restart" || a == b "all")
    let workersArg :=
      if args.any (fun a => a == b "--w12") then b "12"
      else if args.any (fun a => a == b "--w4") then b "4"
      else if args.any (fun a => a == b "--w2") then b "2"
      else b "8"
    (PosixMachine.doneOr (A := Bool) <| if doBuild then .inr runBuildStep else .inl true).bind fun ok =>
      PosixMachine.doneOr (A := UInt32) <|
        if !ok then .inl (1 : UInt32)
        else if doRestart then .inr (stopOldAndSpawnNewMachine workersArg)
        else .inl (0 : UInt32)

end LojitaSys.Bootstrap.BuildKerneldNextMain
