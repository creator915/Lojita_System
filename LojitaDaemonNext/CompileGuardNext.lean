import Lean
import Lean.Compiler.LCNF.EmitC
import LojitaDaemonNext.KernelGuardNext
import LojitaDaemonNext.SyntaxTriageNext
import LojitaDaemonNext.ElabGuardNext

namespace LojitaDaemonNext.Kernel
open Lean Lojita.Kernel

/-- Elaborated module snapshot cached inside the resident compiler (`Driver`). -/
structure Snapshot where
  id              : Nat
  contentHash     : String := ""
  mod             : LeanMod
  env             : Environment
  axioms          : NameSet
  declaredAxioms  : NameSet
  constants       : Array Name
  contextModules  : NameSet
  extraAmbient    : Array Name := #[]
  images          : Array (Name × ModuleData)
  largeFuelDefs   : NameSet := {}
  deriving Nonempty

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Fast `ByteArray`-native FIPS 180-4 SHA-256 returning a 64-char lowercase hex string. -/
def sha256HexBA (msg : ByteArray) : String := Id.run do
  let len := msg.size
  let rem := (len + 1) % 64
  let zeroCount := if rem <= 56 then 56 - rem else 120 - rem
  let totalLen := len + 1 + zeroCount + 8
  let mut padded := ByteArray.emptyWithCapacity totalLen
  padded := padded ++ msg
  padded := padded.push 0x80
  for _ in [:zeroCount] do
    padded := padded.push 0
  let bitLen : UInt64 := len.toUInt64 * 8
  padded := padded.push (bitLen >>> 56).toUInt8
  padded := padded.push (bitLen >>> 48).toUInt8
  padded := padded.push (bitLen >>> 40).toUInt8
  padded := padded.push (bitLen >>> 32).toUInt8
  padded := padded.push (bitLen >>> 24).toUInt8
  padded := padded.push (bitLen >>> 16).toUInt8
  padded := padded.push (bitLen >>> 8).toUInt8
  padded := padded.push bitLen.toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w := Array.replicate 64 (0 : UInt32)
  let numBlocks := padded.size / 64
  for b in [:numBlocks] do
    let base := b * 64
    for j in [:16] do
      let o := base + j * 4
      let word :=
        (padded[o]!.toUInt32 <<< 24) |||
        (padded[o + 1]!.toUInt32 <<< 16) |||
        (padded[o + 2]!.toUInt32 <<< 8) |||
        padded[o + 3]!.toUInt32
      w := w.set! j word
    for t in [16:64] do
      let w2 := w[t - 2]!
      let w15 := w[t - 15]!
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      w := w.set! t (s1 + w[t - 7]! + s0 + w[t - 16]!)
    let mut a := h0
    let mut bb := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7
    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
      let t2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := bb
      bb := a
      a := t1 + t2
    h0 := h0 + a
    h1 := h1 + bb
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh
  let chars := "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity 64
  for word in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    for shift in #[28, 24, 20, 16, 12, 8, 4, 0] do
      let nib := ((word >>> shift.toUInt32) &&& 0xf).toNat
      out := out.push chars[nib]!
  return String.fromUTF8! out

/-- Fast FIPS 180-4 SHA-256 over a UTF-8 `String`. -/
def sha256HexStr (s : String) : String :=
  sha256HexBA s.toUTF8

/-- Deduplicate resident `ModuleData` images by module name while preserving topological order. -/
def dedupImages (all : Array (Name × ModuleData)) : Array (Name × ModuleData) := Id.run do
  let mut images := #[]
  let mut seen : NameSet := {}
  for (n, data) in all do
    unless seen.contains n do
      seen := seen.insert n
      images := images.push (n, data)
  return images

/-- Infer the closed machine's private state type and require the exact process capabilities. -/
def checkEntryType (snap : Snapshot) (entry : Name) : MetaM Unit := do
  let info ← getConstInfo entry
  let state ← Meta.mkFreshExprMVar (mkSort (.succ .zero))
  let wanted := mkApp3 (mkConst `LojitaCtx.Posix.PosixMachine)
    (mkConst `LojitaCtx.Posix.CoreCaps) state (mkConst ``UInt32)
  unless snap.constants.contains entry && !isPrivateName entry && info.levelParams.isEmpty &&
      (← Meta.isDefEq info.type wanted) && !(← instantiateMVars wanted).hasMVar do
    throwError "ENTRY_TYPE_MISMATCH: {entry} has type {info.type}, expected {wanted}"

/-- Measure maximum single-function line span in an emitted `.c` file so oversized functions
    degrade automatically from `-O2` to `-O1 -fno-var-tracking-assignments` (T10). -/
def measureMaxCFunctionLines (cSrc : String) : Nat := Id.run do
  let mut inFunc := false
  let mut curLines := 0
  let mut maxLines := 0
  for line in cSrc.splitOn "\n" do
    if !inFunc then
      if line == "{" || line.endsWith ") {" then
        inFunc := true
        curLines := 1
    else
      curLines := curLines + 1
      if line == "}" then
        if curLines > maxLines then maxLines := curLines
        inFunc := false
        curLines := 0
  if curLines > maxLines then maxLines := curLines
  return maxLines

/-- Select safe C optimization flags based on `.c` byte size and single-function line count (T10).
    - `< 128 KiB` and max function `< 3000` lines → `-O2`
    - `≥ 128 KiB` or max function `≥ 3000` lines → `-O1 -fno-var-tracking-assignments` -/
def selectCcOptFlags (cSrc : String) : String × Array String :=
  let bytes := cSrc.utf8ByteSize
  let maxFn := measureMaxCFunctionLines cSrc
  if bytes < 131072 && maxFn < 3000 then
    ("-O2", #["-O2"])
  else
    ("-O1", #["-O1", "-fno-var-tracking-assignments"])

/-- Execute `cc` wrapped in `timeout -k 2 <timeoutSec>` so pathological C optimizer blowup
    can never hang the host process (T10). -/
def runCcBounded (args : Array String) (timeoutSec : Nat := 30) : IO Unit := do
  let fullArgs := #["-k", "2", toString timeoutSec, "cc"] ++ args
  let result ← IO.Process.output { cmd := "timeout", args := fullArgs }
  if result.exitCode == 124 || result.exitCode == 137 then
    let te : TabooError := {
      code   := .ccBlowup
      detail := s!"cc exceeded {timeoutSec}s wall-clock limit"
    }
    throw (IO.userError (toString te))
  unless result.exitCode == 0 do
    throw (IO.userError s!"NATIVE_BUILD_ERROR: cc ({result.exitCode})\n{result.stderr}{result.stdout}")

/-- Materialize deferred LCNF + IR declarations on an environment elaborated with `postponeCompile := true`,
    running inside a dedicated 64 MiB worker thread with bounded `codeGenOptions`, then emit C source. -/
def materializeAndEmitC (env : Environment) (outPath : System.FilePath) :
    IO (Environment × String × Nat) := do
  initKernelLimits
  let (res, watchdogReason?) ← withRssCancelWatchdog fun tk => do
    let task ← IO.asTask (prio := .dedicated) do
      let ctx : Core.Context := {
        fileName := env.mainModule.toString
        fileMap  := default
        options  := codeGenOptions
        maxHeartbeats := Core.getMaxHeartbeats codeGenOptions
        maxRecDepth   := 4096
        cancelTk?     := some tk
      }
      let groups := deferredCompileGroupsExt.getState env
      let action : CoreM String := do
        for grp in groups do
          Core.withCurrHeartbeats do
            runFullCompileDecls grp
        Core.withCurrHeartbeats do
          Compiler.LCNF.emitC (← getEnv).mainModule
      try
        let (cSrc, st) ← action.toIO ctx { env }
        IO.FS.writeFile outPath cSrc
        let (optTag, _) := selectCcOptFlags cSrc
        return (st.env, optTag, cSrc.utf8ByteSize)
      catch e =>
        let msg := toString e
        if msg.contains "deterministic timeout" || msg.contains "heartbeats" ||
           msg.contains "deep recursion" || msg.contains "maximum recursion depth" ||
           msg.contains "excessive memory" || msg.contains "interrupted" then
          let te : TabooError := { code := .lcnfCompileBlowup, detail := msg }
          throw (IO.userError (toString te))
        throw e
    IO.ofExcept (← IO.wait task)
  match res, watchdogReason? with
  | .ok v, none => return v
  | _, some reason =>
    throw (IO.userError (toString ({ code := .excessiveMemory, detail := reason : TabooError })))
  | .error e, none => throw e

/-- Materialize deferred LCNF + IR declarations without emitting `.c` (used when a content-addressed `.o`
    already exists on disk and only `ModuleData` is needed for downstream modules). -/
def materializeIrOnly (env : Environment) : IO Environment := do
  initKernelLimits
  let (res, watchdogReason?) ← withRssCancelWatchdog fun tk => do
    let task ← IO.asTask (prio := .dedicated) do
      let ctx : Core.Context := {
        fileName := env.mainModule.toString
        fileMap  := default
        options  := codeGenOptions
        maxHeartbeats := Core.getMaxHeartbeats codeGenOptions
        maxRecDepth   := 4096
        cancelTk?     := some tk
      }
      let groups := deferredCompileGroupsExt.getState env
      let action : CoreM Unit := do
        for grp in groups do
          Core.withCurrHeartbeats do
            runFullCompileDecls grp
      try
        let (_, st) ← action.toIO ctx { env }
        return st.env
      catch e =>
        let msg := toString e
        if msg.contains "deterministic timeout" || msg.contains "heartbeats" ||
           msg.contains "deep recursion" || msg.contains "maximum recursion depth" ||
           msg.contains "excessive memory" || msg.contains "interrupted" then
          let te : TabooError := { code := .lcnfCompileBlowup, detail := msg }
          throw (IO.userError (toString te))
        throw e
    IO.ofExcept (← IO.wait task)
  match res, watchdogReason? with
  | .ok v, none => return v
  | _, some reason =>
    throw (IO.userError (toString ({ code := .excessiveMemory, detail := reason : TabooError })))
  | .error e, none => throw e

private def readCcJobs : IO Nat := do
  match ← IO.getEnv "LOJITA_CC_JOBS" with
  | some s => return max 1 (min 16 (s.trimAscii.toString.toNat?.getD 8))
  | none   => return 8

/-- Compile `.c` files using a dynamic LPT (largest-first) worker pool (default 8 workers, configurable via
    `LOJITA_CC_JOBS`) with adaptive per-file optimization flags (`-O2` vs `-O1`), returning results in original order. -/
def buildObjectsAdaptive (sources : Array System.FilePath) (timeoutSec : Nat := 30) :
    IO (Array (String × String)) := do
  if sources.isEmpty then return #[]
  let baseFlags := #[
    "-I", (toolchainRoot / "include").toString,
    "-ffp-contract=off",
    "-ffunction-sections",
    "-fdata-sections"
  ]
  let mut items : Array (Nat × System.FilePath × String × String × Array String × Nat) :=
    Array.mkEmpty sources.size
  for (src, idx) in sources.zipIdx do
    let cText ← IO.FS.readFile src
    let (optTag, optFlags) := selectCcOptFlags cText
    let obj := (src.withExtension "o").toString
    items := items.push (idx, src, obj, optTag, optFlags, cText.utf8ByteSize)
  -- LPT scheduling: compile the largest `.c` files first to eliminate tail-latency bubbles
  let sorted := items.qsort fun a b => a.2.2.2.2.2 > b.2.2.2.2.2
  let maxJobs := min (← readCcJobs) sorted.size
  let nextCursor ← Std.Mutex.new (0 : Nat)
  let results ← Std.Mutex.new (Array.replicate sources.size (none : Option (String × String)))
  let firstErr ← Std.Mutex.new (none : Option IO.Error)
  let mut workers : Array (Task (Except IO.Error Unit)) := Array.mkEmpty maxJobs
  for _ in [:maxJobs] do
    let w ← IO.asTask (prio := .dedicated) do
      repeat
        let hasErr ← firstErr.atomically do return (← get).isSome
        if hasErr then break
        let pos ← nextCursor.atomically do
          let i ← get
          set (i + 1)
          return i
        if pos >= sorted.size then break
        let (origIdx, src, obj, optTag, optFlags, _) := sorted[pos]!
        try
          runCcBounded (optFlags ++ baseFlags ++ #["-c", src.toString, "-o", obj]) timeoutSec
          results.atomically <| modify fun arr => arr.set! origIdx (some (obj, optTag))
        catch e =>
          firstErr.atomically <| modify fun cur => cur.or (some e)
          break
    workers := workers.push w
  for w in workers do
    IO.ofExcept (← IO.wait w)
  if let some err ← firstErr.atomically (do get) then
    throw err
  let done ← results.atomically do get
  let mut out : Array (String × String) := Array.mkEmpty sources.size
  for entry? in done do
    match entry? with
    | some p => out := out.push p
    | none   => throw (IO.userError "NATIVE_BUILD_ERROR: missing compiled object result")
  return out

/-- Safely compile and evaluate a closed pure `Nat` constant in-memory on a dedicated worker thread
    guarded by `setThreadStackSize(64MB)`, `setMaxMemory`, and `setRuntimeMaxHeartbeats` (Historical Repro H2). -/
def evalPureNatConstBounded (env : Environment) (declName : Name)
    (maxHeartbeatsK : Nat := 1000) : IO (Except TabooError Nat) := do
  let some info := env.checked.get.find? declName
    | return .error { code := .interpreterLimit, detail := s!"constant `{declName}` not found" }
  unless info.levelParams.isEmpty && info.type.isConstOf ``Nat do
    return .error { code := .interpreterLimit, detail := s!"constant `{declName}` does not have closed type `Nat`" }
  initKernelLimits
  -- Step 1: Compile IR on a dedicated worker thread with codeGenOptions
  let compileTask ← IO.asTask (prio := .dedicated) do
    let ctx : Core.Context := {
      fileName := env.mainModule.toString
      fileMap  := default
      options  := codeGenOptions
      maxHeartbeats := Core.getMaxHeartbeats codeGenOptions
      maxRecDepth   := 4096
    }
    let groups := deferredCompileGroupsExt.getState env
    let (_, st) ← (do
      for grp in groups do
        Core.withCurrHeartbeats (runFullCompileDecls grp)
      if groups.isEmpty then
        Core.withCurrHeartbeats (runFullCompileDecls #[declName])
    : CoreM Unit).toIO ctx { env }
    return st.env
  let compiledEnv ← match ← IO.wait compileTask with
    | .ok e => pure e
    | .error err =>
      return .error { code := .lcnfCompileBlowup, detail := toString err }
  -- Step 2: Run `evalConstCoreGuarded` on a dedicated 64 MiB worker thread so C++ `lean::throwable`
  -- (`stack_space_exception` / `memory_exception`) is caught and converted into `TabooError` cleanly!
  let evalOpts := codeGenOptions.set `maxHeartbeats maxHeartbeatsK
  runBoundedTask (maxHeartbeatsK * 1000).toUSize do
    let res := unsafe evalConstCoreGuarded Nat compiledEnv evalOpts declName
    match res with
    | .ok v    => return v
    | .error e => throw (IO.userError e)

/-- Try to elaborate & IR-compile a type-checked `String` wrapper `_lojita_eval_wire` for any closed
    printable/Repr declaration `declName` in an already-IR-materialized `compiledEnv`. -/
private def buildEvalWireEnv (compiledEnv : Environment) (declName : Name) : IO (Option Environment) := do
  let q := s!"_root_.{declName}"
  let candidates : Array String := #[
    s!"def _lojita_eval_wire : String := _root_.reprStr ({q})",
    s!"def _lojita_eval_wire : String := _root_.toString ({q})",
    s!"def _lojita_eval_wire : String := _root_.reprStr (ByteArray.toList ({q}))"
  ]
  for src in candidates do
    match Parser.runParserCategory compiledEnv `command src with
    | .error _ => continue
    | .ok cmd =>
      try
        let res ← elabCommandsGuarded compiledEnv src #[cmd] false codeGenOptions
        if let some ci := res.env.checked.get.find? `_lojita_eval_wire then
          if ci.levelParams.isEmpty && ci.type.isConstOf ``String then
            return some res.env
      catch _ =>
        continue
  return none

/-- General high-performance bounded bytecode evaluator for ANY closed monomorphic computable declaration
    (`Nat`, `Bool`, `String`, `Int`, `Char`, `UInt*`, `ByteArray`, `List`, `Array`, `Option`, `Prod`,
    and any user type with `Repr` or `ToString`).
    Requires `compiledEnv` to already have IR materialized for all transitive user dependencies
    (see `DriverNext.materializeIrEnvForEval`), eliminating LCNF missing-IR panics. -/
def evalClosedExprBounded (compiledEnv : Environment) (declName : Name)
    (maxHeartbeatsK : Nat := 2000) : IO (Except TabooError String) := do
  let some info := compiledEnv.checked.get.find? declName
    | return .error { code := .interpreterLimit, detail := s!"constant `{declName}` not found" }
  unless info.levelParams.isEmpty do
    return .error { code := .interpreterLimit, detail := s!"constant `{declName}` must be universe-monomorphic" }
  initKernelLimits
  let evalOpts := codeGenOptions.set `maxHeartbeats maxHeartbeatsK
  let hbLimit := (maxHeartbeatsK * 1000).toUSize
  let ty := info.type
  if ty.isConstOf ``Nat then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded Nat compiledEnv evalOpts declName with
      | .ok v    => return toString v
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``Bool then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded Bool compiledEnv evalOpts declName with
      | .ok v    => return toString v
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``String then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded String compiledEnv evalOpts declName with
      | .ok v    => return reprStr v
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``Int then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded Int compiledEnv evalOpts declName with
      | .ok v    => return toString v
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``Char then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded Char compiledEnv evalOpts declName with
      | .ok v    => return reprStr v
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``UInt8 then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded UInt8 compiledEnv evalOpts declName with
      | .ok v    => return toString v.toNat
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``UInt16 then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded UInt16 compiledEnv evalOpts declName with
      | .ok v    => return toString v.toNat
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``UInt32 then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded UInt32 compiledEnv evalOpts declName with
      | .ok v    => return toString v.toNat
      | .error e => throw (IO.userError e)
  else if ty.isConstOf ``UInt64 then
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded UInt64 compiledEnv evalOpts declName with
      | .ok v    => return toString v.toNat
      | .error e => throw (IO.userError e)
  else
    let some wireEnv ← buildEvalWireEnv compiledEnv declName
      | return .error {
          code := .interpreterLimit
          detail := s!"EVAL_FAST_UNSUPPORTED: `{declName}` has no `Repr`/`ToString` instance for bytecode serialization"
        }
    runBoundedTask hbLimit do
      match unsafe evalConstCoreGuarded String wireEnv evalOpts `_lojita_eval_wire with
      | .ok v    => return v
      | .error e => throw (IO.userError e)

end LojitaDaemonNext.Kernel
