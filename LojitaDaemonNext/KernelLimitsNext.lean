import Lojita.Kernel.ResidentImport
import Lean.Compiler.Options
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.ToDecl
import LojitaSys.Lean4d.NixConfig

namespace LojitaDaemonNext.Kernel
open Lean Lojita.Kernel LojitaSys.Lean4d.NixConfig

/-- Pure, LLM-agnostic and MCP-agnostic objective fault classifications emitted by `lojita-kerneld`. -/
inductive FaultKind where
  | killedOom
  | killedTimeout
  | crashed
  | elabError
  | kernelError
  | purityRejected
  | buildError
  deriving BEq, Repr, Inhabited

def FaultKind.tag : FaultKind → String
  | .killedOom      => "KILLED_OOM"
  | .killedTimeout  => "KILLED_TIMEOUT"
  | .crashed        => "CRASHED"
  | .elabError      => "ELAB_ERROR"
  | .kernelError    => "KERNEL_ERROR"
  | .purityRejected => "PURITY_REJECTED"
  | .buildError     => "BUILD_ERROR"

/-- Structured factual receipt emitted on failure.
    Contains ONLY compiler and OS resource telemetry — zero hardcoded tool names or LLM prescriptions. -/
structure KernelFault where
  kind        : FaultKind
  stage       : String := "unknown"
  decl        : String := ""
  line        : Nat := 0
  offset      : Nat := 0
  wallMs      : Option Nat := none
  rssPeakMiB  : Option Nat := none
  rssDeltaMiB : Option Nat := none
  limitMiB    : Option Nat := none
  detail      : String
  deriving Repr, Inhabited

def KernelFault.format (f : KernelFault) : String := Id.run do
  let mut lines : Array String := #[
    s!"STATUS: {f.kind.tag}",
    s!"STAGE: {f.stage}"
  ]
  if !f.decl.isEmpty || f.line > 0 || f.offset > 0 then
    let mut locParts : Array String := #[]
    if !f.decl.isEmpty then locParts := locParts.push f.decl
    if f.line > 0 then locParts := locParts.push s!"line={f.line}"
    if f.offset > 0 then locParts := locParts.push s!"byte={f.offset}"
    lines := lines.push s!"DECL: {String.intercalate " " locParts.toList}"
  let mut usageParts : Array String := #[]
  if let some w := f.wallMs then usageParts := usageParts.push s!"wall_ms={w}"
  if let some p := f.rssPeakMiB then usageParts := usageParts.push s!"rss_peak_mib={p}"
  if let some d := f.rssDeltaMiB then usageParts := usageParts.push s!"rss_delta_mib={d}"
  if let some l := f.limitMiB then usageParts := usageParts.push s!"limit_mib={l}"
  if !usageParts.isEmpty then
    lines := lines.push s!"USAGE: {String.intercalate " " usageParts.toList}"
  lines := lines.push s!"DETAIL: {f.detail}"
  return String.intercalate "\n" lines.toList

instance : ToString KernelFault := ⟨KernelFault.format⟩

/-! ### Blackbox Progress Slot (Observable Outside the Isolation Cage Even After SIGKILL/OOM) -/

structure StageProgress where
  stage : String := "idle"
  decl  : String := ""
  line  : Nat := 0
  deriving Repr, Inhabited

private initialize stageFilePathRef : IO.Ref (Option System.FilePath) ← IO.mkRef none

private def getStageFilePath : IO (Option System.FilePath) := do
  if let some p ← stageFilePathRef.get then
    return some p
  match ← IO.getEnv "LOJITA_STAGE_FILE" with
  | some s =>
    let t := s.trimAscii.toString
    if t.isEmpty then return none
    let p := System.FilePath.mk t
    stageFilePathRef.set (some p)
    return some p
  | none => return none

private def sanitizeField (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '|' || c == '\n' || c == '\r' then ' ' else c)

/-- Record the current compilation stage / declaration into the worker's external blackbox slot.
    Cost is a single small overwrite (~microseconds), enabling exact post-mortem attribution
    by the coordinator even if the worker is terminated via `SIGKILL` / cgroup OOM / `SIGSEGV`. -/
def recordStageProgress (stage : String) (decl : String := "") (line : Nat := 0) : IO Unit := do
  if let some p ← getStageFilePath then
    try
      IO.FS.writeFile p s!"{sanitizeField stage}|{sanitizeField decl}|{line}\n"
    catch _ =>
      pure ()

def clearStageProgress : IO Unit :=
  recordStageProgress "idle" "" 0

def readStageProgressFrom (p : System.FilePath) : IO StageProgress := do
  try
    let text := (← IO.FS.readFile p).trimAscii.toString
    let parts := text.splitOn "|"
    return {
      stage := parts[0]?.getD "unknown"
      decl  := parts[1]?.getD ""
      line  := (parts[2]?.getD "0").toNat?.getD 0
    }
  catch _ =>
    return {}

/-! ### Environment-Driven Generous Standard Limits (No Hardcoded Deployment Budgets) -/

def readEnvNat (key : String) (defaultVal : Nat) (minVal : Nat := 0) : IO Nat := do
  match ← IO.getEnv key with
  | some s =>
    let t := s.trimAscii.toString
    if t.isEmpty then return max minVal defaultVal
    return max minVal (t.toNat?.getD defaultVal)
  | none => return max minVal defaultVal

/-- Standard Lean 4.36.0 official elaboration options:
    - `Elab.async := false` keeps errors deterministic and cancellation responsive on the worker thread;
    - `compiler.postponeCompile := true` skips LCNF/IR passes during `checkModule` (zero-false-positive speedup);
    - Official Lean 4 defaults: `maxHeartbeats = 200000`, `maxRecDepth = 512`, `cbv.maxSteps = 100000`,
      `synthInstance.maxHeartbeats = 20000`, `simp.maxSteps = 100000`.
    Resource safety is enforced by the external OS `cgroup v2` cage and 3-tier RSS watchdog. -/
def mkElabOptions (maxHeartbeats : Nat := 200000) (maxRecDepth : Nat := 512)
    (cbvMaxSteps : Nat := 100000) (synthMaxHeartbeats : Nat := 20000)
    (simpMaxSteps : Nat := 100000) : Options := ({} : Options)
  |>.setBool `Elab.async false
  |>.setBool `autoImplicit true
  |>.setBool `linter.all false
  |>.setBool `compiler.postponeCompile true
  |>.setBool `pp.deepTerms false
  |>.set `pp.deepTerms.threshold (32 : Nat)
  |>.set `pp.maxSteps (512 : Nat)
  |>.setBool `pp.proofs false
  |>.set `maxRecDepth maxRecDepth
  |>.set `maxHeartbeats maxHeartbeats
  |>.set `cbv.maxSteps cbvMaxSteps
  |>.set `synthInstance.maxHeartbeats synthMaxHeartbeats
  |>.set `simp.maxSteps simpMaxSteps

def safeElabOptions : Options := mkElabOptions

def readElabOptions : IO Options := do
  let hb ← readEnvNat "LOJITA_MAX_HEARTBEATS" 200000 1000
  let rd ← readEnvNat "LOJITA_MAX_REC_DEPTH" 512 256
  let cbv ← readEnvNat "LOJITA_CBV_MAX_STEPS" 100000 1000
  let synth ← readEnvNat "LOJITA_SYNTH_MAX_HEARTBEATS" 20000 1000
  let simp ← readEnvNat "LOJITA_SIMP_MAX_STEPS" 100000 1000
  return mkElabOptions hb rd cbv synth simp

/-- Options used during LCNF/IR materialization and native C code generation. -/
def mkCodeGenOptions (maxHeartbeats : Nat := 400000) (maxRecDepth : Nat := 2048) : Options :=
  safeElabOptions
    |>.setBool `compiler.postponeCompile false
    |>.set `maxRecDepth maxRecDepth
    |>.set `maxHeartbeats maxHeartbeats

def codeGenOptions : Options := mkCodeGenOptions

def readCodeGenOptions : IO Options := do
  let hb ← readEnvNat "LOJITA_CODEGEN_MAX_HEARTBEATS" 400000 10000
  let rd ← readEnvNat "LOJITA_CODEGEN_MAX_REC_DEPTH" 2048 512
  return mkCodeGenOptions hb rd

/-- Persistent environment extension recording declaration groups whose LCNF codegen was deferred
    while `compiler.postponeCompile = true`. -/
initialize deferredCompileGroupsExt :
    SimplePersistentEnvExtension (Array Name) (Array (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun _ => #[]
    addEntryFn    := fun acc grp => acc.push grp
  }

private initialize origCompileRef : IO.Ref (Option (Array Name → Options → CoreM Unit)) ←
  IO.mkRef none

private initialize limitsInitLock : Std.Mutex Bool ← Std.Mutex.new false

/-- Lightweight computability input check mirroring `Lean.Compiler.LCNF.Main`:
    keeps `isNoncomputable` exact without running heavy LCNF optimization/IR passes during `checkModule`. -/
private def checkComputableInputsOnly (declNames : Array Name) : CoreM Unit := do
  Core.withCurrHeartbeats do
    let declNames ← declNames.filterM Compiler.LCNF.shouldGenerateCode
    if declNames.isEmpty then return
    Compiler.LCNF.CompilerM.run do
      for declName in declNames do
        discard <| Compiler.LCNF.toDecl declName

/-- Run the original full LCNF + IR compiler on `declNames`. -/
def runFullCompileDecls (declNames : Array Name) (baseOpts : Options := {}) : CoreM Unit := do
  let some orig ← origCompileRef.get
    | (← Lean.compileDeclsRef.get) declNames baseOpts
  withOptions (Compiler.compiler.postponeCompile.set · false) do
    orig declNames baseOpts

/-- Read strictly normalized 3-tier memory limits `(softMaxMiB, reqDeltaMiB, highWaterMiB)`
    enforcing `highWaterMiB < softMaxMiB < cgroupMemMiB` so L1 GC always fires before Lean's C++ limit. -/
def readNormalizedMemoryTiers (defaultSoftMB : Nat := 3072) (defaultDeltaMB : Nat := 2048)
    (defaultHighMB : Nat := 2048) : IO (Nat × Nat × Nat) := do
  let rawSoft ← readEnvNat "LOJITA_MAX_MEM_MB" defaultSoftMB 384
  let rawDelta ← readEnvNat "LOJITA_REQ_DELTA_MEM_MB" defaultDeltaMB 256
  let rawHigh ← readEnvNat "LOJITA_CACHE_HIGH_WATER_MB" defaultHighMB 256
  match ← IO.getEnv "LOJITA_WORKER_MEM_MAX" with
  | some s =>
    match s.trimAscii.toString.toNat? with
    | some cgBytes =>
      if cgBytes > 0 then
        return normalizeMemoryTiers cgBytes rawSoft rawDelta rawHigh
      else
        let effHigh := min rawHigh (max 256 (rawSoft - max 128 (rawSoft / 8)))
        return (rawSoft, min rawDelta rawSoft, effHigh)
    | none =>
      let effHigh := min rawHigh (max 256 (rawSoft - max 128 (rawSoft / 8)))
      return (rawSoft, min rawDelta rawSoft, effHigh)
  | none =>
    let effHigh := min rawHigh (max 256 (rawSoft - max 128 (rawSoft / 8)))
    return (rawSoft, min rawDelta rawSoft, effHigh)

def readMaxMemMB (defaultMB : Nat := 3072) : IO Nat := do
  let (s, _, _) ← readNormalizedMemoryTiers defaultMB 2048 2048
  return s

def readReqDeltaMemMB (defaultMB : Nat := 2048) : IO Nat := do
  let (_, d, _) ← readNormalizedMemoryTiers 3072 defaultMB 2048
  return d

def readCacheHighWaterMB (defaultMB : Nat := 2048) : IO Nat := do
  let (_, _, h) ← readNormalizedMemoryTiers 3072 2048 defaultMB
  return h

/-- One-time idempotent process initialization of Lean 4 C++ runtime limits & LCNF deferral hook. -/
def initKernelLimits (stackMB : Nat := 64) (maxMemMB : Nat := 3072) : IO Unit :=
  limitsInitLock.atomically do
    if ← get then return
    let effMemMB ← readMaxMemMB maxMemMB
    setRuntimeThreadStackBytes ((stackMB * 1024 * 1024).toUSize)
    setRuntimeMaxMemoryBytes ((effMemMB * 1024 * 1024).toUSize)
    let orig ← Lean.compileDeclsRef.get
    origCompileRef.set (some orig)
    Lean.compileDeclsRef.set fun declNames baseOpts => do
      let opts ← getOptions
      if Compiler.compiler.postponeCompile.get opts then
        let env ← getEnv
        let isInd := declNames.any fun n => (env.find? n).any (· matches .inductInfo _)
        if isInd || declNames.any (isMarkedMeta env) then
          orig declNames baseOpts
        else
          checkComputableInputsOnly declNames
          modifyEnv (deferredCompileGroupsExt.addEntry · declNames)
      else
        orig declNames baseOpts
    set true

/-- Read current process resident set size (RSS) in KiB from `/proc/self/statm` on Linux. -/
def readProcessRssKB : IO Nat := do
  try
    let text ← IO.FS.readFile "/proc/self/statm"
    let fields := (text.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
    let some rssPagesStr := fields[1]? | return 0
    let some pages := rssPagesStr.toNat? | return 0
    return pages * 4
  catch _ =>
    return 0

/-- Read host-wide `MemAvailable` in MiB from `/proc/meminfo` (used by the coordinator's
    external emergency fire-brigade check). Returns `none` if unreadable. -/
def readHostAvailMemMB : IO (Option Nat) := do
  try
    let text ← IO.FS.readFile "/proc/meminfo"
    for line in text.splitOn "\n" do
      if line.startsWith "MemAvailable:" then
        let toks := (line.splitOn " ").filter (!·.isEmpty)
        if let some kb := (toks[1]?.getD "").toNat? then
          return some (kb / 1024)
    return none
  catch _ =>
    return none

structure WatchdogOutcome (α : Type) where
  result      : Except IO.Error α
  reason?     : Option String
  wallMs      : Nat
  rssPeakMiB  : Nat
  rssDeltaMiB : Nat
  limitMiB    : Nat

/-- Soft in-worker RSS watchdog backed by `IO.CancelToken`.
    Runs INSIDE the OS `cgroup v2` hard memory cage: preempts slow memory growth gracefully
    so the worker preserves its warm LRU caches whenever possible, while the external `cgroup v2`
    `memory.max` + `swap=0` + coordinator wall-clock `cgroup.kill` acts as the unbypassable backstop. -/
def withRssCancelWatchdog {α : Type} (act : IO.CancelToken → IO α) : IO (WatchdogOutcome α) := do
  let (maxMemMB, reqDeltaMB, _) ← readNormalizedMemoryTiers 3072 2048 2048
  let maxRssKB := maxMemMB * 1024
  let reqDeltaKB := reqDeltaMB * 1024
  let startMs ← IO.monoMsNow
  let rssBeforeKB ← readProcessRssKB
  let peakKBRef ← IO.mkRef rssBeforeKB
  let tk ← IO.CancelToken.new
  let doneRef ← IO.mkRef false
  let reasonRef ← IO.mkRef (none : Option String)
  let watchdog ← IO.asTask (prio := .dedicated) do
    repeat
      if ← doneRef.get then break
      let curKB ← readProcessRssKB
      peakKBRef.modify (max · curKB)
      if curKB > maxRssKB then
        reasonRef.set (some s!"worker RSS {curKB / 1024} MiB exceeded soft ceiling {maxMemMB} MiB")
        tk.set
        break
      if curKB > rssBeforeKB && (curKB - rssBeforeKB) > reqDeltaKB then
        reasonRef.set (some s!"single-request RSS growth {(curKB - rssBeforeKB) / 1024} MiB exceeded soft cap {reqDeltaMB} MiB (total {curKB / 1024} MiB)")
        tk.set
        break
      IO.sleep 40
  let res ← try
    let v ← act tk
    pure (Except.ok v)
  catch e =>
    pure (Except.error e)
  doneRef.set true
  discard <| IO.wait watchdog
  let curAfterKB ← readProcessRssKB
  let peakKB := max (← peakKBRef.get) curAfterKB
  let deltaKB := if peakKB > rssBeforeKB then peakKB - rssBeforeKB else 0
  let endMs ← IO.monoMsNow
  let reason? ← reasonRef.get
  return {
    result      := res
    reason?     := reason?
    wallMs      := endMs - startMs
    rssPeakMiB  := peakKB / 1024
    rssDeltaMiB := deltaKB / 1024
    limitMiB    := maxMemMB
  }

end LojitaDaemonNext.Kernel
