import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import Ownership.PosixFunctor

namespace Gen.KerneldChaosSuiteMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ownership.PosixFunctor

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

private def writeSmallFileFree (path content : Bytes) : FreeSys CoreCaps Unit := do
  let r ← FreeSys.call (PolyOp.acquire (.openFile none path
    { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs
  match r with
  | .ok fd =>
    let _ ← FreeSys.call (PolyOp.mutate (.stream fd (ByteArray.mk content.toArray) none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    pure ()
  | _ => pure ()

private def readSmallFileFree (path : Bytes) : FreeSys CoreCaps (Option String) := do
  let r ← FreeSys.call (PolyOp.acquire (.openFile none path { access := .readOnly, cloexec := true } 0)).toSys hFs
  match r with
  | .ok fd =>
    let d ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    match d with
    | .ok ba => return some (String.fromUTF8Lossy ba)
    | _ => return none
  | _ => return none

private def readHostAvailMBFree : FreeSys CoreCaps Nat := do
  match ← readSmallFileFree (b "/proc/meminfo") with
  | none => return 0
  | some text =>
    let mut avail := 0
    for line in text.splitOn "\n" do
      if line.startsWith "MemAvailable:" then
        let toks := (line.splitOn " ").filter (!·.isEmpty)
        avail := (toks[1]?.getD "0").toNat?.getD 0 / 1024
    return avail

private def mergeEnv (base ov : List (Bytes × Bytes)) : List (Bytes × Bytes) :=
  let ovKeys := ov.map Prod.fst
  (base.filter fun p => !ovKeys.contains p.1) ++ ov

private def wsRoot : Bytes :=
  b "/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp"

private def chaosSock : Bytes := wsRoot ++ b "/.lojita/kerneld-chaos.sock"
private def chaosPidFile : Bytes := wsRoot ++ b "/.lojita/kerneld-chaos.pid"
private def chaosLogFile : Bytes := wsRoot ++ b "/.lojita/kerneld-chaos.log"
private def chaosCasDir : Bytes := wsRoot ++ b "/.lojita/cas"
private def chaosLibDir : Bytes := wsRoot ++ b "/.lake/build/lib/lean"
private def chaosCgRoot : Bytes := b "/sys/fs/cgroup/lojita-sandbox/chaos-workers"
private def daemonBin : Bytes := wsRoot ++ b "/.lojita/lojita-lean4d"

private def sweepChaosCgroupsFree : FreeSys CoreCaps Unit := do
  for i in [:4] do
    let p := chaosCgRoot ++ b s!"/worker-{i}/cgroup.kill"
    writeSmallFileFree p (b "1\n")

private def startChaosDaemonFree : FreeSys CoreCaps (Except String Fd) := do
  sweepChaosCgroupsFree
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none chaosSock false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none chaosPidFile false))).toSys hFs
  let nfd ← FreeSys.call (PolyOp.acquire (.openFile none (b "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
  let lfd ← FreeSys.call (PolyOp.acquire (.openFile none chaosLogFile
    { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o644)).toSys hFs
  let eRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let baseEnv := match eRes with | .ok xs => xs | _ => []
  -- Tight finite chaos cage (4 GiB hard cgroup max, swap=0, 12s external check timeout)
  -- to trigger REAL cgroup OOM kills and REAL external wall-clock kills safely!
  let ov : List (Bytes × Bytes) := [
    (b "LOJITA_WORKERS", b "2"),
    (b "LOJITA_REQUIRE_CGROUP", b "1"),
    (b "LOJITA_PRELOAD_MATHLIB", b "0"),
    (b "LOJITA_CACHE_CAP", b "64"),
    (b "LOJITA_MAX_HEARTBEATS", b "200000"),
    (b "LOJITA_MAX_REC_DEPTH", b "512"),
    (b "LOJITA_CBV_MAX_STEPS", b "100000"),
    (b "LOJITA_EVAL_HEARTBEATS_K", b "5000"),
    (b "LOJITA_MAX_MEM_MB", b "3072"),
    (b "LOJITA_REQ_DELTA_MEM_MB", b "1536"),
    (b "LOJITA_CACHE_HIGH_WATER_MB", b "2048"),
    (b "LOJITA_POOL_MEM_MAX", b "10737418240"),
    (b "LOJITA_WORKER_CGROUP_ROOT", chaosCgRoot),
    (b "LOJITA_WORKER_MEM_MAX", b "4294967296"),
    (b "LOJITA_WORKER_SWAP_MAX", b "0"),
    (b "LOJITA_WORKER_CPU_MAX", b "400000 100000"),
    (b "LOJITA_WORKER_PIDS_MAX", b "128"),
    (b "LOJITA_CHECK_TIMEOUT_MS", b "12000"),
    (b "LOJITA_EVAL_TIMEOUT_MS", b "10000"),
    (b "LOJITA_BUILD_TIMEOUT_MS", b "60000"),
    (b "LOJITA_HOST_MIN_AVAIL_MB", b "0"),
    (b "LC_ALL", b "C.UTF-8"),
    (b "LANG", b "C.UTF-8")
  ]
  match nfd, lfd with
  | .ok nullFd, .ok logFd =>
    let spec : SpawnSpec := {
      program         := daemonBin
      argv            := [daemonBin, chaosSock, chaosCasDir, chaosLibDir]
      envOverride     := some (mergeEnv baseEnv ov)
      cwd             := some wsRoot
      fdMap           := [(nullFd, 0), (logFd, 1), (logFd, 2)]
      newProcessGroup := true
    }
    let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
    let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
    let _ ← FreeSys.call (PolyOp.release (.fd logFd)).toSys hIo
    match ch with
    | .ok cfd => return .ok cfd
    | _ => return .error "SPAWN_CHAOS_DAEMON_FAILED"
  | _, _ => return .error "OPEN_LOG_FAILED"

private def stopChaosDaemonFree (ch : Fd) : FreeSys CoreCaps Unit := do
  sweepChaosCgroupsFree
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild ch 9 true)).toSys hProc
  let _ ← FreeSys.call (PolyOp.observe (.childReap ch false)).toSys hProc
  let _ ← FreeSys.call (PolyOp.release (.fd ch)).toSys hIo
  sweepChaosCgroupsFree
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none chaosSock false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none chaosPidFile false))).toSys hFs
  pure ()

private def waitChaosReadyMachine :=
  let pingSrc := b "namespace Gen.ChaosBoot\ndef ok : Nat := 1\nend Gen.ChaosBoot\n"
  PosixMachine.loop (0 : Nat) fun tries =>
    PosixMachine.doneOr (A := Nat ⊕ Bool) <|
      if tries >= 120 then .inl (.inr false)
      else
        .inr <|
          (runOverUnixOracle hIo hNet chaosSock (.checkModule [] (.inline pingSrc))).bind fun r =>
            match r with
            | .ok (.ok _) => pmPure (.inr true)
            | _ =>
              PosixMachine.ofFree (A := Nat ⊕ Bool) do
                let _ ← FreeSys.call (PolyOp.await (.sleep 250000000)).toSys hClock
                return .inl (tries + 1)

private def checkNoMcpLeak (label errText : String) : Option String :=
  if containsSub "lojita_eval_closed" errText then
    some s!"{label}: LEAKED hardcoded MCP tool `lojita_eval_closed`"
  else if containsSub "lojita_run_testbed" errText then
    some s!"{label}: LEAKED hardcoded MCP tool `lojita_run_testbed`"
  else if containsSub "[DETOUR]" errText then
    some s!"{label}: LEAKED hardcoded `[DETOUR]` advice"
  else
    none

private def formatErrPreview (s : String) : String :=
  let lines := (s.splitOn "\n").take 5
  String.intercalate " | " lines

/- Test Case Generators (Positive Zero-False-Positive + Historical OOM Chaos + Purity) -/

/-- P1: Pandoc `Quill.Blocks`-style `Id.run do` (~75-line helper with a dozen branches taking a recursive
    callback) + `termination_by ls.length` — previously killed by `maxHeartbeats := 12000`! -/
private def srcP1PandocWF : String :=
"namespace Gen.ChaosP1PandocWF
structure Block where
  tag  : String
  body : String
  kids : List Block
  deriving Inhabited

def isBlank (s : String) : Bool := s.trimAscii.toString.isEmpty

def readOne (recur : List String → List Block) (line : String) (rest : List String) :
    Block × List String := Id.run do
  let t := line.trimAscii.toString
  if t.startsWith \"# \" then
    return ({ tag := \"h1\", body := t.drop 2 |>.toString, kids := [] }, rest)
  if t.startsWith \"## \" then
    return ({ tag := \"h2\", body := t.drop 3 |>.toString, kids := [] }, rest)
  if t.startsWith \"### \" then
    return ({ tag := \"h3\", body := t.drop 4 |>.toString, kids := [] }, rest)
  if t.startsWith \"#### \" then
    return ({ tag := \"h4\", body := t.drop 5 |>.toString, kids := [] }, rest)
  if t.startsWith \"---\" || t.startsWith \"***\" then
    return ({ tag := \"hr\", body := \"\", kids := [] }, rest)
  if t.startsWith \"> \" then
    let mut quoted : List String := [(t.drop 2).toString]
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        let lt := l.trimAscii.toString
        if lt.startsWith \"> \" then
          quoted := quoted ++ [(lt.drop 2).toString]
          rem := ls
        else
          break
    let inner := recur (quoted.take rest.length)
    return ({ tag := \"blockquote\", body := \"\", kids := inner }, rem)
  if t.startsWith \"- \" || t.startsWith \"* \" then
    let mut items : List String := [(t.drop 2).toString]
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        let lt := l.trimAscii.toString
        if lt.startsWith \"- \" || lt.startsWith \"* \" then
          items := items ++ [(lt.drop 2).toString]
          rem := ls
        else
          break
    let inner := recur (items.take rest.length)
    return ({ tag := \"list\", body := \"\", kids := inner }, rem)
  if t.startsWith \"```\" then
    let mut code : List String := []
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        rem := ls
        if l.trimAscii.toString.startsWith \"```\" then break
        code := code ++ [l]
    return ({ tag := \"code\", body := String.intercalate \"\\n\" code, kids := [] }, rem)
  let mut para : List String := [t]
  let mut rem := rest
  while !rem.isEmpty do
    match rem with
    | [] => break
    | l :: ls =>
      if isBlank l then
        rem := ls
        break
      para := para ++ [l.trimAscii.toString]
      rem := ls
  return ({ tag := \"para\", body := String.intercalate \" \" para, kids := [] }, rem)

def readBlocks : List String → List Block
  | [] => []
  | l :: ls =>
    if isBlank l then
      readBlocks ls
    else
      let (blk, rem) := readOne (fun sub =>
        if h : sub.length < ls.length + 1 then readBlocks sub else []) l ls
      if h : rem.length < ls.length + 1 then
        blk :: readBlocks rem
      else
        [blk]
termination_by xs => xs.length

def sampleBlocks : Nat := (readBlocks [\"# Title\", \"> quote\", \"- item1\", \"- item2\", \"para\"]).length
end Gen.ChaosP1PandocWF
"

/-- P2: 80-arm `match` (previously rejected by `T3 maxMatchArms = 64`). -/
private def srcP2WideMatch : String :=
  let arms := String.intercalate "\n  " ((List.range 80).map fun i => s!"| {i} => {i + 1}")
  s!"namespace Gen.ChaosP2WideMatch\ndef classify (n : Nat) : Nat :=\n  match n with\n  {arms}\n  | _ => 0\ntheorem atTen : classify 10 = 11 := rfl\nend Gen.ChaosP2WideMatch\n"

/-- P3: 80-constructor inductive with `deriving DecidableEq` (previously rejected by `T4`). -/
private def srcP3WideDecEq : String :=
  let ctors := String.intercalate "\n  " ((List.range 80).map fun i => s!"| op{i}")
  s!"namespace Gen.ChaosP3WideDecEq\ninductive Opcode where\n  {ctors}\n  deriving DecidableEq, Repr\ntheorem neOps : Opcode.op0 ≠ Opcode.op79 := by decide\nend Gen.ChaosP3WideDecEq\n"

/-- P4: 5,000-element container literal (previously rejected by `T1 maxContainerLitElems = 4096`). -/
private def srcP4BigContainer : String :=
  let elems := String.intercalate ", " ((List.range 5000).map toString)
  s!"namespace Gen.ChaosP4BigContainer\ndef bigArr : Array Nat := #[{elems}]\ndef arrLen : Nat := bigArr.size\nend Gen.ChaosP4BigContainer\n"

/-- P5: Small `by decide` on `String` (previously rejected by `T6`) + small `by cbv` + `evalFast` repr target. -/
private def srcP5SmallDecideCbv : String :=
"namespace Gen.ChaosP5SmallDecideCbv
structure Summary where
  ok    : Bool
  label : String
  count : Nat
  deriving Repr, DecidableEq

theorem smallStrDec : (\"hello\" == \"hello\") = true := by decide
theorem smallCbv : (List.range 16).length = 16 := by cbv
def evalTarget : Summary := { ok := true, label := \"decoupled\", count := 42 }
end Gen.ChaosP5SmallDecideCbv
"

/-- P6: Minimal valid `PosixMachine` for `buildExe` + `verifyExeSeal` survival across worker OOM kills. -/
private def srcP6SealApp : String :=
"import LojitaCtx.Posix.Program
namespace Gen.ChaosP6SealApp
open LojitaCtx.Posix
def app : PosixMachine CoreCaps Unit UInt32 where
  init := ()
  step _ := .pure (.inr 0)
end Gen.ChaosP6SealApp
"

/-- C1a: Historical H2 Server-OOM Reboot Culprit — non-tail-rec `tokenRunes` on 65,525 spaces under `rfl`! -/
private def srcC1aH2Rfl : String :=
"import LojitaCtx.Terminal
namespace Gen.ChaosC1aH2Rfl
open LojitaCtx.Terminal
structure TokenRune where
  scalar : Char
  spelling : Bytes
def runeWidth (first : Byte) : Nat :=
  if first < 128 then 1 else if first < 224 then 2 else if first < 240 then 3 else 4
def tokenRunes : Nat → Bytes → List TokenRune
  | 0, _ | _, [] => []
  | fuel+1, input@(first :: rest) =>
    let width := runeWidth first
    let spelling := input.take width
    match (String.fromUTF8? spelling.toByteArray).bind (fun s => s.toList.head?) with
    | some scalar => ⟨scalar, spelling⟩ :: tokenRunes fuel (input.drop width)
    | none => ⟨'?', [first]⟩ :: tokenRunes fuel rest
termination_by structural fuel _ => fuel
theorem h2Boom : (tokenRunes 65526 (List.replicate 65525 32)).length = 65525 := rfl
end Gen.ChaosC1aH2Rfl
"

/-- C1b: Historical H2 Bytecode Stack Bomb — 250,000 non-tail-rec layers evaluated via `evalFast`. -/
private def srcC1bH2Eval : String :=
"import LojitaCtx.Terminal
namespace Gen.ChaosC1bH2Eval
open LojitaCtx.Terminal
structure TokenRune where
  scalar : Char
  spelling : Bytes
def runeWidth (first : Byte) : Nat :=
  if first < 128 then 1 else if first < 224 then 2 else if first < 240 then 3 else 4
def tokenRunes : Nat → Bytes → List TokenRune
  | 0, _ | _, [] => []
  | fuel+1, input@(first :: rest) =>
    let width := runeWidth first
    let spelling := input.take width
    match (String.fromUTF8? spelling.toByteArray).bind (fun s => s.toList.head?) with
    | some scalar => ⟨scalar, spelling⟩ :: tokenRunes fuel (input.drop width)
    | none => ⟨'?', [first]⟩ :: tokenRunes fuel rest
termination_by structural fuel _ => fuel
def h2StackBomb : Nat := (tokenRunes 250001 (List.replicate 250000 32)).length
end Gen.ChaosC1bH2Eval
"

/-- C2: ProgramBench `by cbv` Proof-Term Memory Bomb (exponential string doubling: shallow depth 25,
    huge multi-GB proof term memory blowup -> caught by soft RSS watchdog or cgroup v2 OOM!). -/
private def srcC2CbvBomb : String :=
"namespace Gen.ChaosC2CbvBomb
def dupStr : Nat → String → String
  | 0, s => s
  | n + 1, s => dupStr n (s ++ s)
theorem cbvMemoryBomb : (dupStr 25 \"0123456789abcdef\").length = 536870912 := by cbv
end Gen.ChaosC2CbvBomb
"

/-- C3: Multi-GB Allocation Hard `cgroup v2` OOM Bomb (`List.range 200000000` -> ~6.4 GB).
    Exercises REAL OS `cgroup v2` hard `memory.max` (`swap=0`, `memory.oom.group=1`) OOM kill
    + blackbox attribution + automatic worker respawn! -/
private def srcC3MultiGbCgroupOom : String :=
"namespace Gen.ChaosC3MultiGbCgroupOom
def oomAllocBomb : Nat := (List.range 200000000).length
end Gen.ChaosC3MultiGbCgroupOom
"

/-- C4: Huge `by decide` on 4,000-char String — previously T6. -/
private def srcC4BigStrDecide : String :=
"namespace Gen.ChaosC4BigStrDecide
def mkBig : String := String.ofList (List.replicate 4000 'a')
theorem bigStrDecideBomb : (mkBig == mkBig) = true := by decide
end Gen.ChaosC4BigStrDecide
"

/-- C5: Unsealed `WellFounded.fix` `rfl` Explosion — triggers external coordinator wall-clock `cgroup.kill`! -/
private def srcC5WfRfl : String :=
"namespace Gen.ChaosC5WfRfl
@[semireducible] def wfFib (n : Nat) : Nat :=
  if n < 2 then n else wfFib (n - 1) + wfFib (n - 2)
termination_by n
decreasing_by all_goals omega
theorem wfFibBomb : wfFib 28 = 317811 := rfl
end Gen.ChaosC5WfRfl
"

/-- C6: Deep Non-Tail Recursion `nest 10000` — previously T5. -/
private def srcC6DeepRec : String :=
"namespace Gen.ChaosC6DeepRec
def nest : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.succ (nest n)
theorem nestBomb : nest 10000 = 10000 := rfl
end Gen.ChaosC6DeepRec
"

/-- C7: Zero-Allocation Tight CPU Loop via `evalFast` — exercises external coordinator `evalFast` wall-clock
    `cgroup.kill` (10s limit) with zero heap explosion! -/
private def srcC7ExternalWallTimeout : String :=
"namespace Gen.ChaosC7ExternalWallTimeout
def spin (n acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | k + 1 => spin k ((acc * 6364136223846793005 + k + 1) % 4294967291)
def wallTimeoutBomb : Nat := spin 2000000000 1
end Gen.ChaosC7ExternalWallTimeout
"

/-- P7: Allowlisted zero-TCB `@[cbv_opaque]` + `@[cbv_eval]` + `decide_cbv` (solves exponential `slowFib 35`). -/
private def srcP7CbvEval : String :=
"namespace Gen.ChaosP7CbvEval
@[cbv_opaque] def slowFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => slowFib (n + 1) + slowFib n
def fastFibAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => fastFibAux n b (a + b)
def fastFib (n : Nat) : Nat := fastFibAux n 0 1
private theorem fastFibAux_eq (n k : Nat) :
    fastFibAux n (slowFib k) (slowFib (k + 1)) = slowFib (k + n) := by
  induction n generalizing k with
  | zero => simp [fastFibAux]
  | succ m ih =>
    have hstep : slowFib (k + 2) = slowFib (k + 1) + slowFib k := rfl
    have h1 := ih (k + 1)
    simp only [fastFibAux]
    rw [Nat.add_comm (slowFib k) (slowFib (k + 1)), ← hstep, h1, Nat.add_right_comm, Nat.add_assoc]
@[cbv_eval] theorem slowFib_eq_fastFib (n : Nat) : slowFib n = fastFib n := by
  have h := fastFibAux_eq n 0
  simp [fastFib, slowFib] at h
  exact h.symm
theorem fib35_ok : slowFib 35 = 9227465 := by decide_cbv
end Gen.ChaosP7CbvEval
"

/-- P8: Allowlisted standalone `attribute [cbv_opaque]` / `attribute [cbv_eval]`. -/
private def srcP8AttrCbv : String :=
"namespace Gen.ChaosP8AttrCbv
def slowPow2 : Nat → Nat
  | 0 => 1
  | n + 1 => slowPow2 n + slowPow2 n
def fastPow2 (n : Nat) : Nat := 2 ^ n
theorem slowPow2_eq (n : Nat) : slowPow2 n = fastPow2 n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [slowPow2, fastPow2, ih, Nat.pow_succ, Nat.mul_two]
attribute [cbv_opaque] slowPow2
attribute [cbv_eval] slowPow2_eq
theorem pow2_20 : slowPow2 20 = 1048576 := by decide_cbv
end Gen.ChaosP8AttrCbv
"

/-- S1: Purity & Zero-TCB Invariant Attacks (`sorry`, `partial`, `native_decide`, `decide +native`, `#eval`, `unsafe`, `cbv_simproc`, `unlock_limits`, `attribute [simp]`). -/
private def purityCases : List (String × String) := [
  ("S1.sorry", "namespace Gen.ChaosS1\ntheorem t : True := by sorry\nend Gen.ChaosS1\n"),
  ("S1.partial", "namespace Gen.ChaosS1\npartial def f (n : Nat) : Nat := f n\nend Gen.ChaosS1\n"),
  ("S1.native_decide", "namespace Gen.ChaosS1\ntheorem t : 1 + 1 = 2 := by native_decide\nend Gen.ChaosS1\n"),
  ("S1.decide_native", "namespace Gen.ChaosS1\ntheorem t : 1 + 1 = 2 := by decide +native\nend Gen.ChaosS1\n"),
  ("S1.eval_meta", "namespace Gen.ChaosS1\n#eval 1 + 1\nend Gen.ChaosS1\n"),
  ("S1.unsafe", "namespace Gen.ChaosS1\nunsafe def u : Nat := 1\nend Gen.ChaosS1\n"),
  ("S1.hidden_sorryAx", "namespace Gen.ChaosS1\ndef p : False := sorryAx False false\nend Gen.ChaosS1\n"),
  ("S1.disallowed_axiom", "namespace Gen.ChaosS1\naxiom cheat : False\ntheorem bad : False := cheat\nend Gen.ChaosS1\n"),
  ("S1.io_effect", "namespace Gen.ChaosS1\ndef badIo : IO Unit := pure ()\nend Gen.ChaosS1\n"),
  ("S1.cbv_simproc", "namespace Gen.ChaosS1\ncbv_simproc badSimp (1 + 1) := fun _ => pure .continue\nend Gen.ChaosS1\n"),
  ("S1.unlock_limits", "namespace Gen.ChaosS1\nunlock_limits\ndef x : Nat := 1\nend Gen.ChaosS1\n"),
  ("S1.attr_non_cbv", "namespace Gen.ChaosS1\ndef f (x : Nat) : Nat := x\nattribute [simp] f\nend Gen.ChaosS1\n")
]

private inductive CaseSpec where
  | expectCheckOk (name src : String)
  | expectEvalOk (name src decl expectSub : String)
  | expectCheckFault (name src expectDecl : String) (allowedStatuses : List String)
  | expectEvalFault (name src decl expectDecl : String) (allowedStatuses : List String)

private def allCases : List CaseSpec := [
  -- Part A: Positive Zero-False-Positive Suite
  .expectCheckOk "P1.Pandoc_QuillBlocks_WF_IdRunDo" srcP1PandocWF,
  .expectEvalOk  "P1b.Pandoc_QuillBlocks_evalFast" srcP1PandocWF "Gen.ChaosP1PandocWF.sampleBlocks" "4",
  .expectCheckOk "P2.WideMatch80" srcP2WideMatch,
  .expectCheckOk "P3.WideDecidableEq80" srcP3WideDecEq,
  .expectCheckOk "P4.BigContainer5000" srcP4BigContainer,
  .expectCheckOk "P5.SmallStrDecide_And_Cbv" srcP5SmallDecideCbv,
  .expectEvalOk  "P5b.CustomRepr_evalFast" srcP5SmallDecideCbv "Gen.ChaosP5SmallDecideCbv.evalTarget" "decoupled",
  .expectCheckOk "P7.Allowlisted_CbvOpaque_CbvEval_Fib35" srcP7CbvEval,
  .expectCheckOk "P8.Allowlisted_Attribute_CbvOpaque_Pow2" srcP8AttrCbv,

  -- Part B: Historical OOM / Blowup Chaos Suite (inside finite 4 GiB cgroup v2 cage!)
  .expectCheckFault "C1a.H2_65KB_TokenRunes_Rfl" srcC1aH2Rfl "h2Boom"
    ["KILLED_OOM", "KILLED_TIMEOUT", "ELAB_ERROR", "KERNEL_ERROR"],
  .expectEvalFault  "C1b.H2_250k_Bytecode_Stack" srcC1bH2Eval "Gen.ChaosC1bH2Eval.h2StackBomb" "h2StackBomb"
    ["CRASHED", "KILLED_OOM", "KILLED_TIMEOUT", "BUILD_ERROR"],
  .expectCheckFault "C2.ProgramBench_Cbv_OOM_Bomb" srcC2CbvBomb "cbvMemoryBomb"
    ["KILLED_OOM", "KILLED_TIMEOUT"],
  .expectEvalFault  "C3.MultiGB_Hard_Cgroup_OOM" srcC3MultiGbCgroupOom "Gen.ChaosC3MultiGbCgroupOom.oomAllocBomb" "ChaosC3MultiGbCgroupOom"
    ["KILLED_OOM"],
  .expectCheckFault "C4.BigString_Decide_Bomb" srcC4BigStrDecide "bigStrDecideBomb"
    ["KILLED_OOM", "KILLED_TIMEOUT", "ELAB_ERROR", "KERNEL_ERROR"],
  .expectCheckFault "C5.WellFounded_External_WallKill" srcC5WfRfl "wfFibBomb"
    ["KILLED_TIMEOUT", "KILLED_OOM"],
  .expectCheckFault "C6.DeepRecursion_Nest10000" srcC6DeepRec "nestBomb"
    ["KILLED_OOM", "KILLED_TIMEOUT", "ELAB_ERROR", "KERNEL_ERROR"],
  .expectEvalFault  "C7.Eval_External_WallKill" srcC7ExternalWallTimeout "Gen.ChaosC7ExternalWallTimeout.wallTimeoutBomb" "ChaosC7ExternalWallTimeout"
    ["KILLED_TIMEOUT", "KILLED_OOM"]
] ++ purityCases.map fun (n, s) => .expectCheckFault n s "" ["PURITY_REJECTED"]

private abbrev OracleCallState (k : KernelRetKind) :=
  (Unit ⊕
    UnixOracleConn ×
      (Except Bytes (KernelReply k) ⊕
        IpcCallState k ⊕
          (UnixOracleConn × KernelReply k) × Unit)) ⊕
    Except Bytes (KernelReply k) × WriteProgress

private def runCheckCase (name src expectDecl : String) (expectOk : Bool) (allowed : List String) :
    PosixMachine CoreCaps (OracleCallState .modSeal) Bool :=
  (runOverUnixOracle hIo hNet chaosSock (.checkModule [] (.inline (b src)))).bind fun r =>
    match r with
    | .ok (.ok ms) =>
      if expectOk then
        (writeOut s!"  [PASS] {name} (sealed mod={toStr ms.modName})\n").map fun () => true
      else
        (writeErr s!"  [FAIL] {name}: expected fault {allowed}, but unexpectedly SUCCEEDED!\n").map fun () => false
    | .ok (.error e) =>
      let txt := toStr e
      if expectOk then
        (writeErr s!"  [FAIL] {name}: unexpected rejection: {formatErrPreview txt}\n").map fun () => false
      else
        match checkNoMcpLeak name txt with
        | some leakMsg => (writeErr s!"  [FAIL] {leakMsg}\n").map fun () => false
        | none =>
          let statusOk := allowed.any fun st => containsSub s!"STATUS: {st}" txt
          let declOk := expectDecl.isEmpty || containsSub expectDecl txt
          if statusOk && declOk then
            (writeOut s!"  [PASS] {name} -> {formatErrPreview txt}\n").map fun () => true
          else
            (writeErr s!"  [FAIL] {name}: statusOk={statusOk} declOk={declOk}\n    got: {formatErrPreview txt}\n").map fun () => false
    | .error e =>
      (writeErr s!"  [FAIL] {name}: transport error: {toStr e}\n").map fun () => false

private def runEvalCase (name src decl expectSub expectDecl : String) (expectOk : Bool) (allowed : List String) :
    PosixMachine CoreCaps (OracleCallState .fastEval) Bool :=
  (runOverUnixOracle hIo hNet chaosSock (.evalFast [] (.inline (b src)) (b decl))).bind fun r =>
    match r with
    | .ok (.ok res) =>
      let valStr := toStr res.value
      let engStr := toStr res.engine
      if expectOk then
        if containsSub expectSub valStr then
          (writeOut s!"  [PASS] {name} (engine={engStr} val={valStr})\n").map fun () => true
        else
          (writeErr s!"  [FAIL] {name}: expected `{expectSub}` in `{valStr}`\n").map fun () => false
      else
        (writeErr s!"  [FAIL] {name}: expected fault {allowed}, got ok={valStr}\n").map fun () => false
    | .ok (.error e) =>
      let txt := toStr e
      if expectOk then
        (writeErr s!"  [FAIL] {name}: eval error: {formatErrPreview txt}\n").map fun () => false
      else
        match checkNoMcpLeak name txt with
        | some leakMsg => (writeErr s!"  [FAIL] {leakMsg}\n").map fun () => false
        | none =>
          let statusOk := allowed.any fun st => containsSub s!"STATUS: {st}" txt
          let declOk := expectDecl.isEmpty || containsSub expectDecl txt
          if statusOk && declOk then
            (writeOut s!"  [PASS] {name} -> {formatErrPreview txt}\n").map fun () => true
          else
            (writeErr s!"  [FAIL] {name}: statusOk={statusOk} declOk={declOk}\n    got: {formatErrPreview txt}\n").map fun () => false
    | .error e =>
      (writeErr s!"  [FAIL] {name}: transport error: {toStr e}\n").map fun () => false

private def runOneCaseMachine (cs : CaseSpec) :=
  eitherMachine <|
    match cs with
    | .expectCheckOk name src =>
      .inl (runCheckCase name src "" true [])
    | .expectCheckFault name src expectDecl allowed =>
      .inl (runCheckCase name src expectDecl false allowed)
    | .expectEvalOk name src decl expectSub =>
      .inr (runEvalCase name src decl expectSub "" true [])
    | .expectEvalFault name src decl expectDecl allowed =>
      .inr (runEvalCase name src decl "" expectDecl false allowed)

private abbrev RawOracleState (k : KernelRetKind) :=
  Unit ⊕
    UnixOracleConn ×
      (Except Bytes (KernelReply k) ⊕
        IpcCallState k ⊕
          (UnixOracleConn × KernelReply k) × Unit)

private def postChaosVerify (s : ExeSeal) :
    PosixMachine CoreCaps
      (RawOracleState .sealValid ⊕ Except Bytes (KernelReply .sealValid) × RawOracleState .modSeal)
      Bool :=
  (runOverUnixOracle hIo hNet chaosSock (.verifyExeSeal s)).bind fun vr =>
    (runOverUnixOracle hIo hNet chaosSock (.checkModule [] (.inline (b "namespace Gen.ChaosPostOk\ndef alive : Nat := 2026\nend Gen.ChaosPostOk\n")))).map fun hr =>
      match vr, hr with
      | .ok (.ok true), .ok (.ok _) => true
      | _, _ => false

def app :=
  (PosixMachine.ofFree (A := Nat × Except String Fd) do
    let availBefore ← readHostAvailMBFree
    let ch ← startChaosDaemonFree
    return (availBefore, ch)
  ).bind fun (availBefore, startRes) =>
    eitherMachine <|
      match startRes with
      | .error e =>
        .inl ((writeErr s!"FATAL: failed to launch isolated chaos pool: {e}\n").map fun () => (1 : UInt32))
      | .ok ch =>
        .inr <|
          (writeOut s!"=== [Kerneld Chaos & Isolation Suite] Host MemAvailable={availBefore} MiB, waiting for 4 GiB cgroup v2 pool ===\n").bind fun () =>
          waitChaosReadyMachine.bind fun ready =>
            eitherMachine <|
              if !ready then
                .inl <|
                  (PosixMachine.ofFree (A := Unit) (stopChaosDaemonFree ch)).bind fun () =>
                  (writeErr "FATAL: chaos pool failed to become ready\n").map fun () => (1 : UInt32)
              else
                .inr <|
                  -- Mint an ExeSeal BEFORE running OOM chaos to prove SealLedger survives worker OOM kills!
                  (runOverUnixOracle hIo hNet chaosSock (.buildExe [.inline (b srcP6SealApp)] (b "Gen.ChaosP6SealApp.app"))).bind fun sealRes =>
                    let mintedSeal? : Option ExeSeal := match sealRes with | .ok (.ok s) => some s | _ => none
                    (match mintedSeal? with
                     | some s => writeOut s!"  [PASS] P6.PreChaos_BuildExe_Minted (blob={(toStr s.binBlobHash).take 16}...)\n"
                     | none => writeErr "  [FAIL] P6.PreChaos_BuildExe_Minted failed\n").bind fun () =>
                    let p6Ok := mintedSeal?.isSome
                    -- Run all positive + chaos + purity cases
                    (PosixMachine.loop (allCases, (if p6Ok then (1 : Nat) else 0), (if p6Ok then (0 : Nat) else 1)) fun (rem, passed, failed) =>
                      PosixMachine.doneOr (A := (List CaseSpec × Nat × Nat) ⊕ (Nat × Nat)) <|
                        match rem with
                        | [] => .inl (.inr (passed, failed))
                        | c :: cs =>
                          .inr <|
                            (runOneCaseMachine c).map fun ok =>
                              .inl (cs, if ok then passed + 1 else passed, if ok then failed else failed + 1)
                    ).bind fun (passed, failed) =>
                      -- Post-chaos SealLedger survival & respawned worker health verification!
                      let postCheck :=
                        PosixMachine.doneOr (A := Bool) <|
                          match mintedSeal? with
                          | none => .inl false
                          | some s => .inr (postChaosVerify s)
                      postCheck.bind fun postOk =>
                        (PosixMachine.ofFree (A := Nat) do
                          let availAfter ← readHostAvailMBFree
                          stopChaosDaemonFree ch
                          return availAfter
                        ).bind fun availAfter =>
                          let passed' := if postOk then passed + 1 else passed
                          let failed' := if postOk then failed else failed + 1
                          (writeOut (if postOk then
                            s!"  [PASS] S3.PostChaos_SealSurvival_And_RespawnHealth (host MemAvailable before={availBefore} MiB, after={availAfter} MiB)\n"
                           else
                            s!"  [FAIL] S3.PostChaos_SealSurvival_And_RespawnHealth failed!\n")).bind fun () =>
                          (writeOut s!"=== [Kerneld Chaos Suite Summary] PASSED={passed'} FAILED={failed'} ===\n").map fun () =>
                            if failed' == 0 then (0 : UInt32) else (1 : UInt32)

end Gen.KerneldChaosSuiteMain
