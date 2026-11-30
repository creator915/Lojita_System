import Lojita

namespace Test.OracleShowcase
open System LojitaCtx.Posix LojitaCtx.Oracle Lojita.Kernel Lojita.Oracle

private def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError s!"ASSERTION_FAILED: {msg}")

private def toB (s : String) : Bytes := s.toUTF8.data.toList
private def fromB (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

/-- **Gate O1**: Multi-port `OraclePolyCat` circuit (`forkVal` `1 → 2` + `mapVal` + Szabo `cut`
    along both `.val` and `.srv` ports) executed over `AF_UNIX` `SOCK_STREAM` via zero-`fuel`
    `posixClientPolyFunctor`! -/
def testMultiPortPolyCatCircuit (sockPath : FilePath) : IO Unit := do
  let validSrc :=
    "namespace Gen.O1.Good\ndef double (x : Nat) : Nat := x + x\ntheorem double3 : double 3 = 6 := rfl\nend Gen.O1.Good\n"
  let badSpec :=
    "namespace Gen.O1.BadSpec\naxiom impossible : 1 = 2\nend Gen.O1.BadSpec\n"
  let witSrc :=
    "import Gen.O1.BadSpec\nnamespace Gen.O1.Refute\ntheorem boom : False := by have h := Gen.O1.BadSpec.impossible; cases h\nend Gen.O1.Refute\n"
  let forgedExe : ExeSeal := {
    binBlobHash := toB (String.ofList (List.replicate 64 '0'))
    entry       := toB "Gen.Forged.app"
  }

  -- 1. `callCheckClosed`: `[.srv] ⟶ [.srv, .val .closedRes]`
  let stepClosed := OraclePolyCat.callCheckClosed [] (.inline (toB validSrc))
  -- 2. Cut `.val .closedRes` into Cartesian `forkVal` (`1 → 2`):
  --    `[.srv] ⟶ [.srv, .val .closedRes, .val .closedRes]`
  let forkedClosed : OraclePolyHom [.srv] [.srv, .val .closedRes, .val .closedRes] :=
    OraclePolyHom.cut
      (ys₁ := [.srv]) (ys₂ := []) (us₁ := []) (us₂ := []) (a := .val .closedRes)
      stepClosed (.prim (.forkVal .closedRes)) rfl rfl rfl rfl
  -- 3. Project first copy to `snapHash` and second copy to `modName` via two single-port `cut`s:
  let projHash : OraclePolyHom [.val .closedRes] [.val .bytes] :=
    .prim (.mapVal fun | .ok c => c.snapHash | .error _ => [])
  let projName : OraclePolyHom [.val .closedRes] [.val .bytes] :=
    .prim (.mapVal fun | .ok c => c.modName  | .error _ => [])
  let projected1 : OraclePolyHom [.srv] [.srv, .val .bytes, .val .closedRes] :=
    OraclePolyHom.cut
      (ys₁ := [.srv]) (ys₂ := [.val .closedRes]) (us₁ := []) (us₂ := []) (a := .val .closedRes)
      forkedClosed projHash rfl rfl rfl rfl
  let projectedBoth : OraclePolyHom [.srv] [.srv, .val .bytes, .val .bytes] :=
    OraclePolyHom.cut
      (ys₁ := [.srv, .val .bytes]) (ys₂ := []) (us₁ := []) (us₂ := []) (a := .val .closedRes)
      projected1 projName rfl rfl rfl rfl

  -- 4. Thread `.srv` into `callCheckRefute` and `callVerifyExeSeal` (4 distinct output ports!):
  let withRefute :=
    OraclePolyCat.threadSrv projectedBoth
      (OraclePolyCat.callCheckRefute [] (.inline (toB badSpec)) (.inline (toB witSrc)))
  let fullCircuit :=
    OraclePolyCat.threadSrv withRefute (OraclePolyCat.callVerifyExeSeal forgedExe)

  let hIo  : .fdIoCap ∈ CoreCaps := List.Mem.head _
  let hNet : .netCap  ∈ CoreCaps :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let machine :=
    (runOverUnixOraclePorts hIo hNet (toB sockPath.toString) fullCircuit).map fun
      | .error _ => (50 : UInt32)
      | .ok (sealRes, refuteRes, snapBytes, nameBytes, PUnit.unit) =>
        match sealRes, refuteRes with
        | .ok false, .ok refSeal =>
          if snapBytes.length == 64 && fromB nameBytes == "Gen.O1.Good" && !refSeal.culprits.isEmpty then
            0
          else 11
        | _, _ => 12

  let exitCode ← Lojita.Runtime.WorldRunner.run machine
  ensure (exitCode == 0) s!"O1 multi-port polycategory circuit failed with code {exitCode}"
  IO.println "  [PASS] O1 Multi-Port Polycategory Circuit (`forkVal` 1->2 + Szabo `cut` + Refutation + Forged Seal Rejection)"

/-- **Gate O2**: Pure Object-Layer `Harness` (`import LojitaCtx.*` ONLY!) compiled into a
    standalone static binary, talking to the root `Driver Server` via `netCap` concurrently
    alongside a noisy adversary client process, materializing a synthesized `Worker` binary
    from `TreeCAS`, and spawning/waiting on it via `procCap`! -/
def testObjectLayerHarnessAndMultiProcess (host : KernelServerHost) (sockPath workDir : FilePath) : IO Unit := do
  let workerSpecSrc := String.intercalate "\n" [
    "import LojitaCtx.Posix.Program",
    "namespace Gen.Worker",
    "open LojitaCtx.Posix",
    "axiom compute : Nat → Nat",
    "axiom compute_law : compute 21 = 42",
    "axiom app : PosixMachine CoreCaps Unit UInt32",
    "end Gen.Worker",
    ""
  ]
  let specSha ← putCasBlob host.casStore workerSpecSrc.toUTF8

  -- Client Process A (`Gen.NoisyClient`): hammers the shared `AF_UNIX` `Driver Server` with
  -- broken proofs & forged seals, then disconnects (`EOF`). Cannot stop or corrupt `Driver Server`!
  let noisySrc := String.intercalate "\n" [
    "import LojitaCtx.Oracle.PosixFunctor",
    "namespace Gen.NoisyClient",
    "open LojitaCtx.Posix LojitaCtx.Oracle",
    "",
    "def b (s : String) : Bytes := s.toUTF8.data.toList",
    "",
    s!"def sock : Bytes := b \"{sockPath}\"",
    "def badMod : ModRef := .inline (b \"namespace Gen.Bad\\ntheorem lie : 1 = 2 := rfl\\nend Gen.Bad\\n\")",
    "def fakeSeal : ExeSeal := ⟨b (String.ofList (List.replicate 64 'f')), b \"Gen.Bad.app\"⟩",
    "",
    "def noisyCircuit :=",
    "  OraclePolyCat.threadSrv",
    "    (OraclePolyCat.callCheckClosed [] badMod)",
    "    (OraclePolyCat.callVerifyExeSeal fakeSeal)",
    "",
    "def hIo : .fdIoCap ∈ CoreCaps := List.Mem.head _",
    "def hNet : .netCap ∈ CoreCaps := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))",
    "",
    "def app := (runOverUnixOraclePorts hIo hNet sock noisyCircuit).map fun",
    "  | .error _ => (31 : UInt32)",
    "  | .ok (vRes, cRes, PUnit.unit) =>",
    "    match vRes, cRes with",
    "    | .ok false, .error _ => 0",
    "    | _, _                => 32",
    "end Gen.NoisyClient",
    ""
  ]

  -- Client Process B (`Gen.MiniHarness`): Pure Object-Layer Harness (`import LojitaCtx.*` ONLY!):
  -- Uses `netCap` to verify & compile `Gen.Worker` on the root `Driver Server`, verifies its
  -- minted `ExeSeal`, extracts the static ELF from `TreeCAS` via `fsPathCap`, and spawns/reaps
  -- the child process via `procCap`!
  let childStagePath := workDir / "spawned-worker-bin"
  let miniHarnessSrc := String.intercalate "\n" [
    "import LojitaCtx.Oracle.PosixFunctor",
    "import LojitaCtx.Io.FsLib",
    "namespace Gen.MiniHarness",
    "open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle",
    "",
    "def b (s : String) : Bytes := s.toUTF8.data.toList",
    "def sOf (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray",
    "",
    s!"def sock : Bytes := b \"{sockPath}\"",
    s!"def casBlobDir : String := \"{host.casStore / "blob"}\"",
    s!"def workerBinPath : Bytes := b \"{childStagePath}\"",
    s!"def specRef : ModRef := .casBlob (b \"{specSha}\")",
    "",
    "def workerImplSrc : String :=",
    "  \"import LojitaCtx.Posix.Program\\n\" ++",
    "  \"namespace Gen.Worker\\n\" ++",
    "  \"open LojitaCtx.Posix\\n\" ++",
    "  \"def compute (x : Nat) : Nat := x + x\\n\" ++",
    "  \"theorem compute_law : compute 21 = 42 := rfl\\n\" ++",
    "  \"def app : PosixMachine CoreCaps Unit UInt32 := PosixMachine.ofFree (.pure (compute 21).toUInt32)\\n\" ++",
    "  \"end Gen.Worker\\n\"",
    "",
    "def implRef : ModRef := .inline (b workerImplSrc)",
    "",
    "def buildCircuit :=",
    "  OraclePolyCat.threadSrv",
    "    (OraclePolyCat.callSatisfies [] [] specRef implRef false)",
    "    (OraclePolyCat.callBuildExe [implRef] (b \"Gen.Worker.app\"))",
    "",
    "def hIo   : .fdIoCap   ∈ CoreCaps := List.Mem.head _",
    "def hFs   : .fsPathCap ∈ CoreCaps := List.Mem.tail _ (List.Mem.head _)",
    "def hNet  : .netCap    ∈ CoreCaps := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))",
    "def hProc : .procCap   ∈ CoreCaps :=",
    "  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))",
    "",
    "def spawnAndWait (binPath : Bytes) : FreeSys CoreCaps UInt32 := do",
    "  let _ ← FreeSys.call (.fchmodat none binPath 0o755) hFs",
    "  match ← FreeSys.call (.spawn { program := binPath, argv := [binPath] }) hProc with",
    "  | .ok (childFd : Fd) =>",
    "    let waitRes ← FreeSys.call (.waitChild childFd false) hProc",
    "    let _ ← FreeSys.call (.close childFd) hIo",
    "    match waitRes with",
    "    | .ok (some (.exited code)) => return code.toUInt32",
    "    | _ => return 91",
    "  | _ => return 92",
    "",
    "def verifyPrim : OraclePolyHom [.srv, .val .exeSeal] [.srv, .val .boolRes] := .prim .verifyExeSeal",
    "",
    "def runVerifiedExe (eSeal : ExeSeal) :=",
    "  (runOverUnixOracleIO hIo hNet sock verifyPrim (eSeal, PUnit.unit)).bind fun vRes =>",
    "    PosixMachine.doneOr (Δ := CoreCaps) (A := UInt32) <|",
    "      match vRes with",
    "      | .ok (.ok true, PUnit.unit) =>",
    "        let blobPath := b (casBlobDir ++ \"/\" ++ sOf eSeal.binBlobHash)",
    "        .inr <|",
    "          (FsLib.readFileAll hIo hFs blobPath).bind fun rd =>",
    "            PosixMachine.doneOr (Δ := CoreCaps) (S := Option (Fd × WriteProgress) ⊕ Ret Unit × Unit) (A := UInt32) <|",
    "              match rd with",
    "              | .ok elfBytes =>",
    "                .inr <|",
    "                  (FsLib.writeFileTrunc hIo hFs workerBinPath elfBytes 0o755).bind fun wr =>",
    "                    PosixMachine.ofFree (A := UInt32) do",
    "                      match wr with",
    "                      | .ok () =>",
    "                        let code ← spawnAndWait workerBinPath",
    "                        return (if code == 42 then 0 else 44)",
    "                      | _ => return 43",
    "              | _ => .inl 42",
    "      | _ => .inl 41",
    "",
    "def app :=",
    "  (runOverUnixOraclePorts hIo hNet sock buildCircuit).bind fun res =>",
    "    PosixMachine.doneOr (Δ := CoreCaps) (A := UInt32) <|",
    "      match res with",
    "      | .ok (.ok eSeal, .ok _satSeal, PUnit.unit) => .inr (runVerifiedExe eSeal)",
    "      | _ => .inl 40",
    "end Gen.MiniHarness",
    ""
  ]

  let noisyMod   ← IO.ofExcept (parseLeanMod noisySrc)
  let harnessMod ← IO.ofExcept (parseLeanMod miniHarnessSrc)
  let noisyBin   := workDir / "noisy-client"
  let harnessBin := workDir / "mini-harness"
  compileVerifiedExe [noisyMod]   ⟨["Gen", "NoisyClient", "app"]⟩ noisyBin
  compileVerifiedExe [harnessMod] ⟨["Gen", "MiniHarness", "app"]⟩ harnessBin

  -- Spawn BOTH standalone OS processes CONCURRENTLY talking to the single `Driver Server`!
  let pNoisy   ← IO.Process.spawn { cmd := noisyBin.toString }
  let pHarness ← IO.Process.spawn { cmd := harnessBin.toString }
  let cNoisy   ← pNoisy.wait
  let cHarness ← pHarness.wait
  ensure (cNoisy == 0)   s!"O2 Gen.NoisyClient process failed with exit code {cNoisy}"
  ensure (cHarness == 0) s!"O2 Gen.MiniHarness process failed with exit code {cHarness}"

  -- Verify the root `Driver Server` is STILL alive after both OS processes disconnected (`EOF`)!
  let postGood :=
    "namespace Gen.O2.Post\ntheorem alive : 2 + 2 = 4 := rfl\nend Gen.O2.Post\n"
  let hIo  : .fdIoCap ∈ CoreCaps := List.Mem.head _
  let hNet : .netCap  ∈ CoreCaps :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  let postMachine :=
    (runOverUnixOracle hIo hNet (toB sockPath.toString)
      (OraclePolyCat.callCheckClosed [] (.inline (toB postGood)))).map fun
      | .ok (.ok _) => (0 : UInt32)
      | _           => 60
  let postCode ← Lojita.Runtime.WorldRunner.run postMachine
  ensure (postCode == 0) s!"O2 post-disconnect health check failed with {postCode}"

  let stats ← host.stats.atomically get
  ensure (stats.acceptedConns >= 4 && stats.handledCalls >= 8)
    s!"O2 unexpected server stats: {repr stats}"
  IO.println s!"  [PASS] O2 Object-Layer MiniHarness (`netCap` + `procCap`, child exit=42) & Concurrent Multi-Process Isolation (conns={stats.acceptedConns}, calls={stats.handledCalls})"

def main : IO UInt32 := do
  IO.println "========================================================================"
  IO.println "Lojita Root `Driver Server` Polycategory & Zero-Fuel IPC Showcase Suite"
  IO.println "========================================================================"
  IO.FS.withTempDir fun root => do
    let casDir  := root / "cas"
    let workDir := root / "work"
    let sock    := root / "lojita-kerneld.sock"
    IO.FS.createDirAll workDir
    let host ← mkKernelServerHost casDir
    withKernelServerDaemon host sock fun sp => do
      testMultiPortPolyCatCircuit sp
      testObjectLayerHarnessAndMultiProcess host sp workDir
  IO.println "========================================================================"
  IO.println "ALL POLYCATEGORY, SPECIFICATION & DRIVER SERVER GATES PASSED (0 sorry)"
  IO.println "========================================================================"
  return 0

end Test.OracleShowcase

def main : IO UInt32 := Test.OracleShowcase.main
