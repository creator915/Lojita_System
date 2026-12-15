import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor

namespace Gen.NixCacheSuiteMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle Ownership.PosixFunctor

private theorem hIo    : .fdIoCap ∈ CoreCaps := .head _
private theorem hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private theorem hNet   : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private theorem hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private theorem hEnv   : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private theorem hProc  : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def b (s : String) : Bytes := s.toUTF8.data.toList
private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def containsSub (needle hay : String) : Bool :=
  (hay.splitOn needle).length > 1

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

private def writeOut (s : String) :=
  (writeAll hIo { fd := 1, remaining := b s }).map fun _ => ()

private def writeErr (s : String) :=
  (writeAll hIo { fd := 2, remaining := b s }).map fun _ => ()

private def wsRoot : String := "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp"
private def testRoot : String := wsRoot ++ "/.lojita/test-nix-cache"
private def testSock : Bytes := b (wsRoot ++ "/.lojita/kc-nix.sock")
private def testCas  : String := testRoot ++ "/cas"
private def testStore : String := testRoot ++ "/store"
private def testConf  : String := testRoot ++ "/cache.conf"
private def testLog   : Bytes := b (testRoot ++ "/kerneld-nixcache.log")
private def testPid   : Bytes := b (testRoot ++ "/kerneld-nixcache.pid")
private def testCgRoot : String := "/sys/fs/cgroup/lojita-sandbox/nixcache-workers"

private def nowMsFree : FreeSys CoreCaps Nat := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok ns => return ns / 1000000
  | _      => return 0

private def writeTextFree (path content : Bytes) : FreeSys CoreCaps Unit := do
  match ← FreeSys.call (PolyOp.acquire (.openFile none path
      { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd (ByteArray.mk content.toArray) none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    pure ()
  | _ => pure ()

private def sweepTestCgroupsFree : FreeSys CoreCaps Unit := do
  for i in [:4] do
    writeTextFree (b s!"{testCgRoot}/worker-{i}/cgroup.kill") (b "1\n")
  let _ ← FreeSys.call (PolyOp.await (.sleep 100000000)).toSys hClock
  pure ()

private def startTestPoolFree : FreeSys CoreCaps (Except String Fd) := do
  sweepTestCgroupsFree
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none testSock false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none testPid false))).toSys hFs
  let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let baseEnv := match eRes with | .ok xs => xs | _ => []
  let evictStrat : Bytes :=
    match baseEnv.find? (fun p => p.1 == b "LOJITA_EVICT_STRATEGY") with
    | some (_, v) => if v.isEmpty then b "dead_draft_first_lfu_lru" else v
    | none        => b "dead_draft_first_lfu_lru"
  let overrides : List (Bytes × Bytes) := [
    (b "LOJITA_WORKERS", b "2"),
    (b "LOJITA_REQUIRE_CGROUP", b "1"),
    (b "LOJITA_PRELOAD_MATHLIB", b "0"),
    (b "LOJITA_LEAN4D_CONF", b testConf),
    (b "LOJITA_CACHE_CONF", b testConf),
    (b "LOJITA_EVICT_STRATEGY", evictStrat),
    (b "LOJITA_MAX_HEARTBEATS", b "200000"),
    (b "LOJITA_MAX_REC_DEPTH", b "512"),
    (b "LOJITA_CBV_MAX_STEPS", b "100000"),
    (b "LOJITA_MAX_MEM_MB", b "3072"),
    (b "LOJITA_REQ_DELTA_MEM_MB", b "2560"),
    (b "LOJITA_POOL_MEM_MAX", b "12884901888"),
    (b "LOJITA_WORKER_CGROUP_ROOT", b testCgRoot),
    (b "LOJITA_WORKER_MEM_MAX", b "4294967296"),
    (b "LOJITA_WORKER_SWAP_MAX", b "0"),
    (b "LOJITA_WORKER_CPU_MAX", b "400000 100000"),
    (b "LOJITA_WORKER_PIDS_MAX", b "256"),
    (b "LOJITA_CHECK_TIMEOUT_MS", b "20000"),
    (b "LOJITA_EVAL_TIMEOUT_MS", b "15000"),
    (b "LOJITA_BUILD_TIMEOUT_MS", b "90000"),
    (b "LOJITA_HOST_MIN_AVAIL_MB", b "0"),
    (b "LC_ALL", b "C.UTF-8"),
    (b "LANG", b "C.UTF-8")
  ]
  let kept := baseEnv.filter fun (k, _) => !overrides.any (fun (ok, _) => ok == k)
  let effEnv := kept ++ overrides
  let nfd ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
  let lfd ← FreeSys.call (PolyOp.acquire (.openFile none testLog
    { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs
  match nfd, lfd with
  | .ok nullFd, .ok logFd =>
    let binPath : Bytes :=
      match baseEnv.find? (fun p => p.1 == b "LOJITA_DAEMON_BIN") with
      | some (_, v) => if v.isEmpty then b (wsRoot ++ "/.lojita/lojita-lean4d") else v
      | none        => b (wsRoot ++ "/.lojita/lojita-lean4d")
    let libDir  := b (wsRoot ++ "/.lake/build/lib/lean")
    let spec : SpawnSpec := {
      program         := binPath
      argv            := [binPath, testSock, b testCas, libDir]
      envOverride     := some effEnv
      cwd             := some (b wsRoot)
      fdMap           := [(nullFd, 0), (logFd, 1), (logFd, 2)]
      newProcessGroup := true
    }
    let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd logFd)).toSys hIo
    match ch with
    | .ok fd => return .ok fd
    | _      => return .error "spawnChild failed"
  | _, _ => return .error "open log/null failed"

private def stopTestPoolFree (ch : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild ch 9 true)).toSys hProc
  let _ ← FreeSys.call (PolyOp.observe (.childReap ch false)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd ch)).toSys hIo
  sweepTestCgroupsFree
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none testSock false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none testPid false))).toSys hFs
  pure ()

private def waitPoolReadyMachine :=
  let pingSrc := b "namespace Gen.NixReady\ndef ok : Nat := 1\nend Gen.NixReady\n"
  PosixMachine.loop (0 : Nat) fun tries =>
    PosixMachine.doneOr (A := Nat ⊕ Bool) <|
      if tries >= 120 then .inl (.inr false)
      else
        .inr <|
          (runOverUnixOracle hIo hNet testSock (.checkModule [] (.inline pingSrc))).bind fun r =>
            match r with
            | .ok (.ok _) => pmPure (.inr true)
            | _ =>
              PosixMachine.ofFree (A := Nat ⊕ Bool) do
                let _ ← FreeSys.call (PolyOp.await (.sleep 200000000)).toSys hClock
                return .inl (tries + 1)

/- Heavy 6-Level Dependency Chain:
   Gen.NixBase (50-ctor DecidableEq + 40 defs) → NixL1 → NixL2 → NixL3 → NixL4 → NixLeaf (mutated 26x) -/

private def srcNixBase : String :=
  let ctors := String.intercalate "\n" ((List.range 45).map fun i => s!"  | k{i} : BaseKind")
  let arms  := String.intercalate "\n" ((List.range 45).map fun i => s!"  | .k{i} => {i + 1}")
  let fns   := String.intercalate "\n" ((List.range 35).map fun i =>
    s!"def helper{i} (n : Nat) : Nat := (n + {i + 1}) * 2\ntheorem helper{i}_ge (n : Nat) : n ≤ helper{i} n := by unfold helper{i}; omega")
  "namespace Gen.NixBase\n" ++
  "inductive BaseKind where\n" ++ ctors ++ "\n  deriving Repr, DecidableEq, Inhabited\n" ++
  "def kindWeight : BaseKind → Nat\n" ++ arms ++ "\n" ++
  fns ++ "\n" ++
  "def baseScore (k : BaseKind) : Nat := kindWeight k + helper34 (kindWeight k)\n" ++
  "end Gen.NixBase\n"

private def srcNixL1 : String :=
  "import Gen.NixBase\nnamespace Gen.NixL1\nopen Gen.NixBase\n" ++
  "def l1Val (k : BaseKind) : Nat := baseScore k + helper10 5\n" ++
  "theorem l1Val_pos (k : BaseKind) : 0 < l1Val k := by cases k <;> decide\n" ++
  "end Gen.NixL1\n"

private def srcNixL2 : String :=
  "import Gen.NixBase\nimport Gen.NixL1\nnamespace Gen.NixL2\nopen Gen.NixBase Gen.NixL1\n" ++
  "def l2Val (k : BaseKind) : Nat := l1Val k + helper20 7\n" ++
  "theorem l2Val_gt (k : BaseKind) : l1Val k < l2Val k := by unfold l2Val helper20; omega\n" ++
  "end Gen.NixL2\n"

private def srcNixL3 : String :=
  "import Gen.NixBase\nimport Gen.NixL2\nnamespace Gen.NixL3\nopen Gen.NixBase Gen.NixL2\n" ++
  "def l3Val (k : BaseKind) : Nat := l2Val k + helper30 9\n" ++
  "theorem l3Val_gt (k : BaseKind) : l2Val k < l3Val k := by unfold l3Val helper30; omega\n" ++
  "end Gen.NixL3\n"

private def srcNixL4 : String :=
  "import Gen.NixBase\nimport Gen.NixL3\nnamespace Gen.NixL4\nopen Gen.NixBase Gen.NixL3\n" ++
  "def l4Val (k : BaseKind) : Nat := l3Val k + 100\n" ++
  "theorem l4Val_gt (k : BaseKind) : l3Val k < l4Val k := by unfold l4Val; omega\n" ++
  "end Gen.NixL4\n"

private def srcNixLeaf (ver : Nat) : String :=
  "import Gen.NixBase\nimport Gen.NixL4\nnamespace Gen.NixLeaf\nopen Gen.NixBase Gen.NixL4\n" ++
  s!"def leafVer : Nat := {ver}\n" ++
  s!"def leafScore : Nat := l4Val .k0 + {ver}\n" ++
  s!"theorem leafScore_eq : leafScore = l4Val .k0 + {ver} := rfl\n" ++
  "end Gen.NixLeaf\n"

private def srcNixApp : String :=
  "import LojitaCtx.Posix.Types\nimport LojitaCtx.Posix.Program\nimport LojitaCtx.Io.Buf\nimport LojitaCtx.Oracle.PosixFunctor\n" ++
  "import Gen.NixBase\nimport Gen.NixL4\n" ++
  "namespace Gen.NixApp\nopen LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Gen.NixBase Gen.NixL4\n" ++
  "private theorem hIo : .fdIoCap ∈ CoreCaps := .head _\n" ++
  "def app := (writeAll hIo { fd := 1, remaining := (toString (l4Val .k0) ++ \"\\n\").toUTF8.data.toList }).map fun _ => (0 : UInt32)\n" ++
  "end Gen.NixApp\n"

/-- Uses `namespace Gen.NixLeaf` so sticky routing sends this 6.4 GiB allocation OOM bomb
    to the EXACT same worker slot that owns `Gen.NixLeaf`'s L1 cache, triggering a literal
    cgroup v2 `KILLED_OOM` and wiping L1 RAM before v26! -/
private def srcOomBomb : String :=
  "namespace Gen.NixLeaf\n" ++
  "def hugeList : Nat := (List.range 200000000).length\n" ++
  "end Gen.NixLeaf\n"

private def baseDeps : List ModRef :=
  [ .inline (b srcNixBase), .inline (b srcNixL1), .inline (b srcNixL2),
    .inline (b srcNixL3), .inline (b srcNixL4) ]

private abbrev TimedCheckState :=
  Unit ⊕ Nat × ((Unit ⊕ UnixOracleConn ×
    (Except Bytes (KernelReply .modSeal) ⊕ IpcCallState .modSeal ⊕
      (UnixOracleConn × KernelReply .modSeal) × Unit)) ⊕
    Except Bytes (KernelReply .modSeal) × Unit)

private def timedCheckLeaf (ver : Nat) : PosixMachine CoreCaps TimedCheckState (Bool × Nat × String) :=
  (PosixMachine.ofFree nowMsFree).bind fun t0 =>
  (runOverUnixOracle hIo hNet testSock (.checkModule baseDeps (.inline (b (srcNixLeaf ver))))).bind fun r =>
  (PosixMachine.ofFree nowMsFree).map fun t1 =>
    let dt := t1 - t0
    match r with
    | .ok (.ok _) => (true, dt, "")
    | .ok (.error e) => (false, dt, toStr e)
    | _ => (false, dt, "TRANSPORT_ERR")

def app :=
  (PosixMachine.ofFree startTestPoolFree).bind fun startRes =>
    eitherMachine <|
      match startRes with
      | .error e => .inl ((writeErr s!"FATAL: failed starting nixcache test pool: {e}\n").map fun () => (1 : UInt32))
      | .ok ch =>
        .inr <|
          (writeOut "=== [Nix Cache Anti-Thrash & Cross-Worker L2 Suite] Starting isolated 2-worker (cap=8, 4GiB) pool ===\n").bind fun () =>
          waitPoolReadyMachine.bind fun ready =>
            eitherMachine <|
              if !ready then
                .inl <|
                  (PosixMachine.ofFree (A := Unit) (stopTestPoolFree ch)).bind fun () =>
                  (writeErr "FATAL: nixcache test pool not ready\n").map fun () => (1 : UInt32)
              else
                .inr <|
                  -- Step 1: Cold build of 6-level DAG (Base -> L1 -> L2 -> L3 -> L4 -> Leaf v0)
                  (timedCheckLeaf 0).bind fun (ok0, coldMs, err0) =>
                  (writeOut s!"  [1] Cold 6-level DAG build: ok={ok0} elapsed_ms={coldMs} {err0}\n").bind fun () =>
                  -- Step 2: 25 consecutive mutations of Gen.NixLeaf (3.1x max_entries=8!)
                  (PosixMachine.loop ((1 : Nat), (0 : Nat), (0 : Nat), true) fun (ver, sumMs, maxMs, allOk) =>
                    PosixMachine.doneOr (A := (Nat × Nat × Nat × Bool) ⊕ (Nat × Nat × Bool)) <|
                      if ver > 25 then .inl (.inr (sumMs, maxMs, allOk))
                      else
                        .inr <|
                          (timedCheckLeaf ver).map fun (okV, dt, _) =>
                            Sum.inl (ver + 1, sumMs + dt, max maxMs dt, allOk && okV)
                  ).bind fun (sumMs, maxMs, mutOk) =>
                  let avgMs := sumMs / 25
                  (writeOut s!"  [2] 25 leaf mutations (cap=8): allOk={mutOk} avg_ms={avgMs} max_ms={maxMs} (cold_ms={coldMs})\n").bind fun () =>
                  -- Step 3: Warm evalFast & buildExe before OOM
                  (runOverUnixOracle hIo hNet testSock (.evalFast baseDeps (.inline (b (srcNixLeaf 25))) (b "Gen.NixLeaf.leafScore"))).bind fun ev1 =>
                  let ev1Val := match ev1 with | .ok (.ok er) => toStr er.value | _ => "ERR"
                  let ev1Ok := ev1Val != "ERR"
                  (writeOut s!"  [3] Pre-OOM evalFast (populates L2 IR): ok={ev1Ok} val={ev1Val}\n").bind fun () =>
                  (runOverUnixOracle hIo hNet testSock (.buildExe (baseDeps ++ [.inline (b srcNixApp)]) (b "Gen.NixApp.app"))).bind fun bx1 =>
                  let bx1Ok := match bx1 with | .ok (.ok _) => true | _ => false
                  (writeOut s!"  [4] Pre-OOM buildExe (populates L2 obj): ok={bx1Ok}\n").bind fun () =>
                  -- Step 4: Deliberately OOM-kill the Gen.NixLeaf worker via evalFast 6.4 GiB alloc!
                  (runOverUnixOracle hIo hNet testSock (.evalFast [] (.inline (b srcOomBomb)) (b "Gen.NixLeaf.hugeList"))).bind fun oom1 =>
                  let oom1Str := match oom1 with | .ok (.error e) => toStr e | _ => ""
                  let oom1Ok := containsSub "STATUS: KILLED_OOM" oom1Str
                  (writeOut s!"  [5] Deliberate 4GiB cgroup OOM kill (wipes L1 RAM): ok={oom1Ok}\n").bind fun () =>
                  -- Step 5: Post-OOM fresh Leaf v26 + evalFast + buildExe MUST hit shared L2 Nix disk store!
                  (timedCheckLeaf 26).bind fun (ok26, postOomMs, err26) =>
                  (writeOut s!"  [6] Post-OOM checkModule Leaf v26 (L2 Nix disk hit): ok={ok26} elapsed_ms={postOomMs} {err26}\n").bind fun () =>
                  (runOverUnixOracle hIo hNet testSock (.evalFast baseDeps (.inline (b (srcNixLeaf 26))) (b "Gen.NixLeaf.leafScore"))).bind fun ev2 =>
                  let ev2Val := match ev2 with | .ok (.ok er) => toStr er.value | _ => "ERR"
                  let ev2Ok := ev2Val != "ERR" && ev2Val != ev1Val
                  (writeOut s!"  [7] Post-OOM evalFast Leaf v26 (L2 IR hit): ok={ev2Ok} val={ev2Val} (prev={ev1Val})\n").bind fun () =>
                  (runOverUnixOracle hIo hNet testSock (.buildExe (baseDeps ++ [.inline (b srcNixApp)]) (b "Gen.NixApp.app"))).bind fun bx2 =>
                  let bx2Ok := match bx2 with | .ok (.ok _) => true | _ => false
                  (writeOut s!"  [8] Post-OOM buildExe Gen.NixApp (L2 IR + obj hit): ok={bx2Ok}\n").bind fun () =>
                  (PosixMachine.ofFree (A := Unit) (stopTestPoolFree ch)).bind fun () =>
                  -- Verify anti-thrashing: avg leaf mutation must be fast (< coldMs / 2 or < 150ms) and all steps green!
                  let fastMut : Bool := decide (avgMs < 150) || decide (avgMs * 2 < coldMs)
                  let fastL2  : Bool := decide (postOomMs < coldMs)
                  let allPass := ok0 && mutOk && fastMut && ev1Ok && bx1Ok && oom1Ok && ok26 && fastL2 && ev2Ok && bx2Ok
                  (writeOut s!"=== [Nix Cache Suite Summary] PASS={allPass} cold_ms={coldMs} mut25_avg_ms={avgMs} post_oom_l2_ms={postOomMs} fastMut={fastMut} fastL2={fastL2} ===\n").map fun () =>
                    if allPass then (0 : UInt32) else (1 : UInt32)

end Gen.NixCacheSuiteMain
