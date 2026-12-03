import Lojita

namespace Test.OracleShowcase
open System LojitaCtx.Posix LojitaCtx.Oracle Lojita.Kernel Lojita.Oracle

private def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw (IO.userError s!"ASSERTION_FAILED: {msg}")

private def toB (s : String) : Bytes := s.toUTF8.data.toList
private def fromB (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private theorem hIo : .fdIoCap ∈ CoreCaps := List.Mem.head _
private theorem hNet : .netCap ∈ CoreCaps :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-- **Gate O1**: Direct 4-opcode zero-`fuel` `AF_UNIX` RPC showcase:
    `checkModule` + `evalFast` + forged `verifyExeSeal` rejection over frozen IO `PosixMachine`. -/
def testFourOpcodeRpc (sockPath : FilePath) : IO Unit := do
  let validSrc :=
    "namespace Gen.O1.Good\ndef double (x : Nat) : Nat := x + x\ndef ans : Nat := double 21\ntheorem double3 : double 3 = 6 := rfl\nend Gen.O1.Good\n"
  let forgedExe : ExeSeal := {
    binBlobHash := toB (String.ofList (List.replicate 64 '0'))
    entry       := toB "Gen.Forged.app"
  }
  let sock := toB sockPath.toString

  let mCheck := (runOverUnixOracle hIo hNet sock (.checkModule [] (.inline (toB validSrc)))).map fun
    | .ok (.ok mSeal) => if mSeal.snapHash.length == 64 && fromB mSeal.modName == "Gen.O1.Good" then (0 : UInt32) else 11
    | _ => 12
  let c1 ← Lojita.Runtime.WorldRunner.run mCheck
  ensure (c1 == 0) s!"O1 checkModule failed with code {c1}"

  let mEval := (runOverUnixOracle hIo hNet sock (.evalFast [] (.inline (toB validSrc)) (toB "Gen.O1.Good.ans"))).map fun
    | .ok (.ok res) => if fromB res.value == "42" then (0 : UInt32) else 13
    | _ => 14
  let c2 ← Lojita.Runtime.WorldRunner.run mEval
  ensure (c2 == 0) s!"O1 evalFast failed with code {c2}"

  let mForge := (runOverUnixOracle hIo hNet sock (.verifyExeSeal forgedExe)).map fun
    | .ok (.ok false) => (0 : UInt32)
    | _ => 15
  let c3 ← Lojita.Runtime.WorldRunner.run mForge
  ensure (c3 == 0) s!"O1 forged seal rejection failed with code {c3}"

  IO.println "  [PASS] O1 4-Opcode Zero-Fuel IPC (`checkModule` + `evalFast`=42 + Forged Seal Rejection)"

/-- **Gate O2**: Pure Object-Layer `Harness` (`import LojitaCtx.*` ONLY!) compiled into a
    standalone static binary, talking to resident `lojita-kerneld` via `netCap` concurrently
    alongside a noisy adversary client process, materializing a synthesized `Worker` binary
    from `TreeCAS`, and spawning/waiting on it via `procCap`! -/
def testObjectLayerHarnessAndMultiProcess (host : KernelServerHost) (sockPath workDir : FilePath) : IO Unit := do
  -- Client Process A (`Gen.NoisyClient`): hammers shared `AF_UNIX` `lojita-kerneld` with
  -- broken proofs & forged seals, then disconnects (`EOF`). Cannot stop or corrupt daemon!
  let noisySrc := String.intercalate "\n" [
    "import LojitaCtx.Oracle.PosixFunctor",
    "namespace Gen.NoisyClient",
    "open LojitaCtx.Posix LojitaCtx.Oracle",
    "",
    "def b (s : String) : Bytes := s.toUTF8.data.toList",
    s!"def sock : Bytes := b \"{sockPath}\"",
    "def badMod : ModRef := .inline (b \"namespace Gen.Bad\\ntheorem lie : 1 = 2 := rfl\\nend Gen.Bad\\n\")",
    "def fakeSeal : ExeSeal := ⟨b (String.ofList (List.replicate 64 'f')), b \"Gen.Bad.app\"⟩",
    "",
    "def hIo : .fdIoCap ∈ CoreCaps := List.Mem.head _",
    "def hNet : .netCap ∈ CoreCaps := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))",
    "",
    "def app :=",
    "  (runOverUnixOracle hIo hNet sock (.checkModule [] badMod)).bind fun cRes =>",
    "    (runOverUnixOracle hIo hNet sock (.verifyExeSeal fakeSeal)).map fun vRes =>",
    "      match cRes, vRes with",
    "      | .ok (.error _), .ok (.ok false) => (0 : UInt32)",
    "      | _, _                            => 32",
    "end Gen.NoisyClient",
    ""
  ]

  -- Client Process B (`Gen.MiniHarness`): Pure Object-Layer Harness (`import LojitaCtx.*` ONLY!):
  -- Uses `netCap` to verify & compile `Gen.Worker` on resident `lojita-kerneld`, verifies its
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
    "abbrev VerifyExecState : Type :=",
    "  (Unit ⊕ UnixOracleConn × (Except Bytes (KernelReply .sealValid) ⊕ IpcCallState .sealValid ⊕ (UnixOracleConn × KernelReply .sealValid) × Unit)) ⊕",
    "  Except Bytes (KernelReply .sealValid) × (UInt32 ⊕ Option (Fd × ReadProgress) ⊕ Ret Bytes × (UInt32 ⊕ Option (Fd × WriteProgress) ⊕ Ret Unit × Unit))",
    "",
    "def runVerifiedExe (eSeal : ExeSeal) : PosixMachine CoreCaps VerifyExecState UInt32 :=",
    "  (runOverUnixOracle hIo hNet sock (.verifyExeSeal eSeal)).bind fun vRes =>",
    "    PosixMachine.doneOr (Δ := CoreCaps) (A := UInt32) <|",
    "      match vRes with",
    "      | .ok (.ok true) =>",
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
    "  (runOverUnixOracle hIo hNet sock (.checkModule [] implRef)).bind fun chkRes =>",
    "    PosixMachine.doneOr (Δ := CoreCaps) (A := UInt32) <|",
    "      match chkRes with",
    "      | .ok (.ok _mSeal) =>",
    "        .inr <|",
    "          (runOverUnixOracle hIo hNet sock (.buildExe [implRef] (b \"Gen.Worker.app\"))).bind fun bRes =>",
    "            PosixMachine.doneOr (Δ := CoreCaps) (A := UInt32) <|",
    "              match bRes with",
    "              | .ok (.ok eSeal) => .inr (runVerifiedExe eSeal)",
    "              | _ => .inl 40",
    "      | _ => .inl 39",
    "end Gen.MiniHarness",
    ""
  ]

  let noisyMod   ← IO.ofExcept (parseLeanMod noisySrc)
  let harnessMod ← IO.ofExcept (parseLeanMod miniHarnessSrc)
  let noisyBin   := workDir / "noisy-client"
  let harnessBin := workDir / "mini-harness"
  compileVerifiedExe [noisyMod]   ⟨["Gen", "NoisyClient", "app"]⟩ noisyBin
  compileVerifiedExe [harnessMod] ⟨["Gen", "MiniHarness", "app"]⟩ harnessBin

  let pNoisy   ← IO.Process.spawn { cmd := noisyBin.toString }
  let pHarness ← IO.Process.spawn { cmd := harnessBin.toString }
  let cNoisy   ← pNoisy.wait
  let cHarness ← pHarness.wait
  ensure (cNoisy == 0)   s!"O2 Gen.NoisyClient process failed with exit code {cNoisy}"
  ensure (cHarness == 0) s!"O2 Gen.MiniHarness process failed with exit code {cHarness}"

  let postGood :=
    "namespace Gen.O2.Post\ntheorem alive : 2 + 2 = 4 := rfl\nend Gen.O2.Post\n"
  let postMachine :=
    (runOverUnixOracle hIo hNet (toB sockPath.toString)
      (.checkModule [] (.inline (toB postGood)))).map fun
      | .ok (.ok _) => (0 : UInt32)
      | _           => 60
  let postCode ← Lojita.Runtime.WorldRunner.run postMachine
  ensure (postCode == 0) s!"O2 post-disconnect health check failed with {postCode}"

  let stats ← host.stats.atomically get
  ensure (stats.acceptedConns >= 8 && stats.handledCalls >= 8)
    s!"O2 unexpected server stats: {repr stats}"
  IO.println s!"  [PASS] O2 Object-Layer MiniHarness (`netCap` + `procCap`, child exit=42) & Concurrent Multi-Process Isolation (conns={stats.acceptedConns}, calls={stats.handledCalls})"

def main : IO UInt32 := do
  IO.println "========================================================================"
  IO.println "Lojita Root `lojita-kerneld` 4-Opcode & Zero-Fuel IPC Showcase Suite"
  IO.println "========================================================================"
  IO.FS.withTempDir fun root => do
    let casDir  := root / "cas"
    let workDir := root / "work"
    let sock    := root / "lojita-kerneld.sock"
    IO.FS.createDirAll workDir
    let host ← mkKernelServerHost casDir
    withKernelServerDaemon host sock fun sp => do
      testFourOpcodeRpc sp
      testObjectLayerHarnessAndMultiProcess host sp workDir
  IO.println "========================================================================"
  IO.println "ALL 4-OPCODE KERNELD & FROZEN-IO IPC GATES PASSED (0 sorry)"
  IO.println "========================================================================"
  return 0

end Test.OracleShowcase

def main : IO UInt32 := Test.OracleShowcase.main
