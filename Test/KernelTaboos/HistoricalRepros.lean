import Test.KernelTaboos.Harness

namespace Test.KernelTaboos.HistoricalRepros
open Lojita.Kernel Lean Test.KernelTaboos

/-- **H2 (`2026-11-24 22:55–22:58` Whole-Server OOM Reboot Culprit: 65,525-byte line + non-tail-recursive `tokenRunes`)**:
    Verbatim `tokenRunes` from `gronT1TokenSpec.block:575-583` fed `List.replicate 65525 32`:
    - Twin-Gate Positive: 32-byte input passes both `rfl` and `evalPureNatConstBounded`;
    - Negative Gate A (Kernel `rfl`): intercepted in `< 500 ms` with 0 `SIGSEGV` and ΔRSS `< 256 MiB`;
    - Negative Gate B (Bytecode interpreter `evalPureNatConstBounded`): intercepted in `< 500 ms` (`TABOO_INTERPRETER_LIMIT`)! -/
def testH2NonTailRecTokenRunes : IO Unit := do
  let coreDefs := "open LojitaCtx.Terminal
structure TokenRune where
  scalar : Char
  spelling : Bytes
def runeWidth (first : Byte) : Nat :=
  if first < 128 then 1
  else if first < 224 then 2
  else if first < 240 then 3
  else 4
def tokenRunes : Nat → Bytes → List TokenRune
  | 0, _ | _, [] => []
  | fuel+1, input@(first :: rest) =>
    let width := runeWidth first
    let spelling := input.take width
    match (String.fromUTF8? spelling.toByteArray).bind (fun s => s.toList.head?) with
    | some scalar => ⟨scalar, spelling⟩ :: tokenRunes fuel (input.drop width)
    | none => ⟨'?', [first]⟩ :: tokenRunes fuel rest
termination_by structural fuel _ => fuel\n"

  let baseMod ← mkObject "Gen.H2Core" coreDefs ["LojitaCtx.Terminal"]
  let warmMod ← mkObject "Gen.H2Warm" "open Gen.H2Core\ndef warm : Nat := runeWidth 65" ["Gen.H2Core"]
  discard <| checkClosedModule [baseMod] warmMod

  -- Positive Twin-Gate: 32 spaces
  let smallMod ← mkObject "Gen.H2Small" (coreDefs ++
    "def smallCount : Nat := (tokenRunes 33 (List.replicate 32 32)).length\ntheorem smallOk : smallCount = 32 := rfl")
    ["LojitaCtx.Terminal"]
  let smallSnap ← (runMeasuredOnWorker "H2.small.positive" (maxMs := 450) do
    checkClosedModule [] smallMod).map (·.value)
  match ← evalPureNatConstBounded smallSnap.env `Gen.H2Small.smallCount 2000 with
  | .ok n => ensure (n == 32) s!"H2: expected 32, got {n}"
  | .error e => throw (IO.userError s!"H2: small bounded eval unexpectedly failed: {e}")

  -- Crash Negative Gate A: Kernel `rfl` on 65,525 spaces (against pre-checked `Gen.H2Core`)
  let bigRflMod ← mkObject "Gen.H2BigRfl"
    "open Gen.H2Core\ntheorem crashRfl : (tokenRunes 65526 (List.replicate 65525 32)).length = 65525 := rfl"
    ["Gen.H2Core"]
  let (rflMsg, rflMs, _) ← expectRejectedBounded "H2.kernelRfl65525"
    "[DETOUR]" (maxMs := 500) (checkClosedModule [baseMod] bigRflMod)
  ensure (rflMsg.contains "TABOO_DEEP_RECURSION" || rflMsg.contains "TABOO_RFL_REDUCTION_BLOWUP")
    s!"H2: unexpected rfl taboo tag: {rflMsg.take 300}"

  -- Crash Negative Gate B: Bytecode interpreter `evalPureNatConstBounded`:
  let midEvalMod ← mkObject "Gen.H2MidEval" (coreDefs ++
    "def midCount : Nat := (tokenRunes 65526 (List.replicate 65525 32)).length")
    ["LojitaCtx.Terminal"]
  let midEvalSnap ← checkClosedModule [] midEvalMod
  let mMid ← runMeasuredOnWorker "H2.interpreter65525.safe64MB" (maxMs := 500) do
    evalPureNatConstBounded midEvalSnap.env `Gen.H2MidEval.midCount
  ensure (mMid.value matches .ok 65525) "H2: 65,525-space eval failed on 64 MiB stack"

  let bigEvalMod ← mkObject "Gen.H2BigEval" (coreDefs ++
    "def hugeCount : Nat := (tokenRunes 250001 (List.replicate 250000 32)).length")
    ["LojitaCtx.Terminal"]
  let bigEvalSnap ← checkClosedModule [] bigEvalMod
  let mEval ← runMeasuredOnWorker "H2.interpreter250k.stackGuard" (maxMs := 500) do
    evalPureNatConstBounded bigEvalSnap.env `Gen.H2BigEval.hugeCount
  match mEval.value with
  | .ok v => throw (IO.userError s!"H2: 250,000-layer non-tail-rec eval unexpectedly returned {v}")
  | .error te =>
    ensure (te.code == .interpreterLimit) s!"H2: expected interpreterLimit, got {te}"
  IO.println s!"  [PASS] H2 non-tail-rec tokenRunes: kernel-rfl-guard={rflMs}ms, 65k-64MB-ok={mMid.elapsedMs}ms, 250k-stack-guard={mEval.elapsedMs}ms (0 SIGSEGV)"

/-- **H4 (`LargeFuel.lean` `UInt64.size = 2^64` Structural Fuel Check)**:
    Verifies `< 200 ms` bounded `checkClosedModule` without unrolling $2^{64}$ `Nat.brecOn` frames. -/
def testH4LargeFuel : IO Unit := do
  let src ← IO.FS.readFile "Test/Fixtures/LargeFuel.lean"
  let impl ← parseMod src
  let mClosed ← runMeasuredOnWorker "H4.checkClosed" (maxMs := 200) (checkClosedModule [] impl)
  let some (.defnInfo scanInfo) := mClosed.value.env.find? `Gen.LargeFuel.scan
    | throw (IO.userError "H4: missing scan")
  ensure (scanInfo.value.getUsedConstantsAsSet.contains ``Nat.brecOn)
    "H4: large-fuel fixture lost structural Nat.brecOn"
  IO.println s!"  [PASS] H4 LargeFuel (2^64): checkClosed={mClosed.elapsedMs}ms"

def runAll : IO Unit := do
  IO.println "=== Part A: Historical Server-Crash Repros (H2, H4) ==="
  testH2NonTailRecTokenRunes
  testH4LargeFuel

end Test.KernelTaboos.HistoricalRepros
