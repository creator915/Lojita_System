import Lean.Elab.Import
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Cache.Spec
import LojitaSys.Resource.ElementSpec
import LojitaSys.Lean4d.NixConfig
import LojitaDaemonNext.NixCacheBridge
import LojitaDaemonNext.ServerDaemonNext

namespace LojitaDaemonNext.WorkerPoolNext
open System LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Lojita.Kernel
open LojitaSys.Cache.Spec LojitaSys.Resource.ElementSpec LojitaSys.Lean4d.NixConfig
open LojitaDaemonNext.NixCacheBridge
open LojitaDaemonNext.Kernel LojitaDaemonNext.ServerDaemonNext

private def strToBytes (s : String) : Bytes := s.toUTF8.data.toList
private def bytesToStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray
private theorem hIoCore : .fdIoCap ∈ CoreCaps := List.Mem.head _

private def runFreeSysIO {A : Type} : FreeSys CoreCaps A → IO A
  | .pure v => return v
  | .step op _ next => do runFreeSysIO (next (← Lojita.Runtime.WorldRunner.perform [] op))

private partial def runPosixMachineIO {S A : Type} (m : PosixMachine CoreCaps S A) : IO A :=
  let rec go (st : S) : IO A := do
    match ← runFreeSysIO (m.step st) with
    | .inl st' => go st'
    | .inr res => return res
  go m.init

private def tryWriteFile (p : FilePath) (content : String) : IO Bool := do
  try
    IO.FS.writeFile p content
    return true
  catch _ =>
    return false

/-- Configure ONLY `cfg.cgroupRoot` (this daemon's own `poolCap`).
    STRICT BOUNDARY: NEVER mutates `parent/memory.max` — parent sandbox budgets belong to outer Admin. -/
private def ensureCgroupRoot (cfg : Lean4dNixConfig) : IO Bool := do
  let root := FilePath.mk cfg.cgroupRoot
  try
    if let some parent := root.parent then
      if parent.toString != "/sys/fs/cgroup" && parent.toString != "/" then
        if !(← parent.pathExists) then
          IO.FS.createDirAll parent
        -- Only ensure controllers are delegated if not already enabled; never touch parent memory.max!
        discard <| tryWriteFile (parent / "cgroup.subtree_control") "+memory +cpu +pids\n"
    IO.FS.createDirAll root
    discard <| tryWriteFile (root / "memory.max") s!"{cfg.poolCap.memBytes}\n"
    discard <| tryWriteFile (root / "memory.swap.max") "0\n"
    discard <| tryWriteFile (root / "pids.max") s!"{cfg.poolCap.pids}\n"
    if cfg.poolCap.cpuUsPer100ms > 0 then
      discard <| tryWriteFile (root / "cpu.max") s!"{cfg.poolCap.cpuUsPer100ms} 100000\n"
    discard <| tryWriteFile (root / "cgroup.subtree_control") "+memory +cpu +pids\n"
    return true
  catch _ =>
    return false

private def setupWorkerCgroup (cfg : Lean4dNixConfig) (idx : Nat) (lp : LaneProfile) :
    IO (Option FilePath) := do
  let cgDir := FilePath.mk cfg.cgroupRoot / s!"worker-{idx}"
  try
    IO.FS.createDirAll cgDir
    -- Kill any stragglers left over from a previous coordinator crash
    discard <| tryWriteFile (cgDir / "cgroup.kill") "1\n"
    let okMem ← tryWriteFile (cgDir / "memory.max") s!"{lp.budget.memBytes}\n"
    let okSwap ← tryWriteFile (cgDir / "memory.swap.max") s!"{lp.swapMaxBytes}\n"
    -- Atomic group OOM kill: if worker or any child `cc` OOMs, kill the entire worker cgroup as one unit
    discard <| tryWriteFile (cgDir / "memory.oom.group") "1\n"
    discard <| tryWriteFile (cgDir / "pids.max") s!"{lp.budget.pids}\n"
    if lp.budget.cpuUsPer100ms > 0 then
      discard <| tryWriteFile (cgDir / "cpu.max") s!"{lp.budget.cpuUsPer100ms} 100000\n"
    if okMem && okSwap then
      return some cgDir
    else
      return none
  catch _ =>
    return none

private def readCgroupNatFile (cgDir? : Option FilePath) (fileName : String) : IO Nat := do
  let some cgDir := cgDir? | return 0
  try
    let text := (← IO.FS.readFile (cgDir / fileName)).trimAscii.toString
    return text.toNat?.getD 0
  catch _ =>
    return 0

private def readCgroupMemBytes (cgDir? : Option FilePath) : IO Nat :=
  readCgroupNatFile cgDir? "memory.current"

private def readCgroupOomKills (cgDir? : Option FilePath) : IO Nat := do
  let some cgDir := cgDir? | return 0
  try
    let text ← IO.FS.readFile (cgDir / "memory.events")
    for line in text.splitOn "\n" do
      let toks := (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
      if toks[0]? == some "oom_kill" then
        if let some n := (toks[1]?.getD "0").toNat? then
          return n
    return 0
  catch _ =>
    return 0

private def killWorkerCgroup (cgDir? : Option FilePath) : IO Unit := do
  if let some cgDir := cgDir? then
    discard <| tryWriteFile (cgDir / "cgroup.kill") "1\n"

private structure WorkerProc where
  child? : Option (IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit }) := none
  pid    : UInt32 := 0
  cgDir? : Option FilePath := none

private structure WorkerSlot where
  idx       : Nat
  lane      : LaneProfile
  sockPath  : FilePath
  stageFile : FilePath
  busy      : IO.Ref Bool
  lock      : Std.Mutex WorkerProc

private def waitSockReady (sockPath : FilePath) (maxWaitMs : Nat := 60000) : IO Bool := do
  let sockBytes := strToBytes sockPath.toString
  let mut waited := 0
  while waited < maxWaitMs do
    if ← sockPath.pathExists then
      match ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true) with
      | .ok (fd : Fd) =>
        let ok ← match ← Lojita.Runtime.WorldRunner.perform [] (.connectSock fd (.unix sockBytes)) with
          | .ok () => pure true
          | _      => pure false
        discard <| Lojita.Runtime.WorldRunner.perform [] (.close fd)
        if ok then return true
      | _ => pure ()
    IO.sleep 50
    waited := waited + 50
  return false

private def csvAmbients (xs : List String) : String :=
  if xs.isEmpty then "none" else String.intercalate "," xs

private def spawnWorkerInSlot (selfExe : FilePath) (cfg : Lean4dNixConfig) (lp : LaneProfile)
    (casDir libPath : FilePath) (idx : Nat) (sockPath stageFile : FilePath) : IO WorkerProc := do
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then
    try IO.FS.removeFile sockPath catch _ => pure ()
  discard <| tryWriteFile stageFile "boot||0\n"
  let cgDir? ← setupWorkerCgroup cfg idx lp
  if cfg.requireCgroup && cgDir?.isNone then
    throw (IO.userError s!"[lojita-lean4d] FATAL: failed to configure hard cgroup v2 cage at {cfg.cgroupRoot}/worker-{idx} (require_cgroup=1)")
  let workerEnv : Array (String × Option String) := #[
    ("LOJITA_STAGE_FILE",           some stageFile.toString),
    ("LOJITA_CACHE_DIR",            some cfg.diskStoreDir),
    ("LOJITA_CACHE_DISK_L2",        some (if cfg.enableDiskL2 then "1" else "0")),
    ("LOJITA_DISK_L2_MAX_MIB",      some (toString (cfg.poolCap.diskBytes / (1024 * 1024)))),
    ("LOJITA_EVICT_STRATEGY",       some cfg.evictPolicy.toString),
    ("LOJITA_CACHE_ROUTING",        some cfg.routingMode.toString),
    ("LOJITA_CACHE_EVICT_TARGET_PCT", some (toString cfg.evictTargetPct)),
    ("LOJITA_CACHE_MAX_DEAD_DRAFTS", some (toString cfg.maxDeadDraftsPerSlot)),
    ("LOJITA_CACHE_CAP",            some (toString lp.maxEntries)),
    ("LOJITA_CACHE_MAX_REGIONS",    some (toString lp.maxMappedRegions)),
    ("LOJITA_WORKER_MEM_MAX",       some (toString lp.budget.memBytes)),
    ("LOJITA_MAX_MEM_MB",           some (toString lp.softMaxMemMiB)),
    ("LOJITA_REQ_DELTA_MEM_MB",     some (toString lp.reqDeltaMemMiB)),
    ("LOJITA_CACHE_HIGH_WATER_MB",  some (toString lp.highWaterMiB)),
    ("LOJITA_MAX_HEARTBEATS",       some (toString lp.maxHeartbeats)),
    ("LOJITA_MAX_REC_DEPTH",        some (toString lp.maxRecDepth)),
    ("LOJITA_CBV_MAX_STEPS",        some (toString lp.cbvMaxSteps)),
    ("LOJITA_SYNTH_MAX_HEARTBEATS", some (toString lp.synthMaxHeartbeats)),
    ("LOJITA_SIMP_MAX_STEPS",       some (toString lp.simpMaxSteps)),
    ("LOJITA_PRELOAD_AMBIENTS",     some (csvAmbients lp.preloadAmbients)),
    ("LOJITA_PRELOAD_MATHLIB",      some (if lp.preloadAmbients.contains "Mathlib" then "1" else "0"))
  ]
  let child ← IO.Process.spawn {
    cmd    := selfExe.toString
    args   := #["--worker", sockPath.toString, casDir.toString, libPath.toString]
    env    := workerEnv
    stdin  := .null
    stdout := .inherit
    stderr := .inherit
  }
  if let some cgDir := cgDir? then
    let placed ← tryWriteFile (cgDir / "cgroup.procs") s!"{child.pid}\n"
    unless placed do
      try discard <| child.kill catch _ => pure ()
      try discard <| child.wait catch _ => pure ()
      if cfg.requireCgroup then
        throw (IO.userError s!"[lojita-lean4d] FATAL: failed to place worker-{idx} pid={child.pid} into {cgDir}/cgroup.procs")
      else
        IO.eprintln s!"[lojita-lean4d] WARNING: failed to place worker-{idx} pid={child.pid} into {cgDir}"
  let readyWaitMs := if lp.preloadAmbients.isEmpty then 60000 else 300000
  let ready ← waitSockReady sockPath readyWaitMs
  unless ready do
    killWorkerCgroup cgDir?
    try discard <| child.kill catch _ => pure ()
    try discard <| child.wait catch _ => pure ()
    throw (IO.userError s!"[lojita-lean4d] worker-{idx} ({lp.lane.toString}) failed to become ready at {sockPath} within {readyWaitMs}ms")
  return { child? := some child, pid := child.pid, cgDir? }

private def teardownWorkerProc (wp : WorkerProc) : IO Unit := do
  killWorkerCgroup wp.cgDir?
  if let some ch := wp.child? then
    try discard <| ch.kill catch _ => pure ()
    try discard <| ch.wait catch _ => pure ()

private inductive ForwardOutcome where
  | reply (payload : Bytes) (peakMemBytes : Nat)
  | timedOut (peakMemBytes : Nat)
  | hostMemEmergency (peakMemBytes : Nat) (hostAvailMB : Nat)
  | disconnected (peakMemBytes : Nat)

/-- Send one framed raw `KernelOp` to an isolated worker and wait for the framed reply with:
    - 50 ms `ppoll` external wall-clock timeout supervision (`timeoutMs = 0` disables wall timeout);
    - live per-request cgroup memory peak sampling;
    - optional host-wide `MemAvailable` preemption (disabled when `hostMinAvailMB = 0`). -/
private def forwardRawFrameBounded (sockPath : FilePath) (cgDir? : Option FilePath)
    (rawReq : Bytes) (timeoutMs : Nat) (hostMinAvailMB : Nat) : IO ForwardOutcome := do
  let startMs ← IO.monoMsNow
  let mut peakMem ← readCgroupMemBytes cgDir?
  let .ok (fd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | return .disconnected peakMem
  try
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.connectSock fd (.unix (strToBytes sockPath.toString)))
      | return .disconnected peakMem
    let okSend ← runPosixMachineIO (sendWireFrameMachine hIoCore fd rawReq)
    unless okSend do return .disconnected peakMem
    let mut hdrBuf : ByteArray := ByteArray.emptyWithCapacity 4
    let mut expectedLen? : Option Nat := none
    let mut bodyBuf : ByteArray := ByteArray.empty
    let mut tickCount : Nat := 0
    repeat
      let curMem ← readCgroupMemBytes cgDir?
      if curMem > peakMem then peakMem := curMem
      let elapsed := (← IO.monoMsNow) - startMs
      if timeoutMs > 0 && elapsed > timeoutMs then
        return .timedOut peakMem
      tickCount := tickCount + 1
      if hostMinAvailMB > 0 && tickCount % 4 == 0 then
        if let some availMB ← readHostAvailMemMB then
          if availMB < hostMinAvailMB then
            return .hostMemEmergency peakMem availMB
      let pollRes ← Lojita.Runtime.WorldRunner.perform [] (.ppoll [⟨fd, 1⟩] (some 50) false)
      match pollRes with
      | .ok ([revents] : List Nat) =>
        if revents &&& 1 != 0 then
          match expectedLen? with
          | none =>
            let need := 4 - hdrBuf.size
            match ← Lojita.Runtime.WorldRunner.perform [] (.read fd need) with
            | .ok (chunk : ByteArray) =>
              if chunk.isEmpty then
                return .disconnected peakMem
              hdrBuf := hdrBuf ++ chunk
              if hdrBuf.size == 4 then
                match readU32be hdrBuf.data.toList with
                | some (len, _) =>
                  if len > maxWireFrameBytes then
                    return .disconnected peakMem
                  if len == 0 then
                    return .reply [] peakMem
                  expectedLen? := some len
                  bodyBuf := ByteArray.emptyWithCapacity len
                | none => return .disconnected peakMem
            | _ => return .disconnected peakMem
          | some len =>
            let need := len - bodyBuf.size
            let chunkReq := min 65536 need
            match ← Lojita.Runtime.WorldRunner.perform [] (.read fd chunkReq) with
            | .ok (chunk : ByteArray) =>
              if chunk.isEmpty then
                return .disconnected peakMem
              bodyBuf := bodyBuf ++ chunk
              if bodyBuf.size >= len then
                return .reply bodyBuf.data.toList peakMem
            | _ => return .disconnected peakMem
        else if revents &&& (8 ||| 16) != 0 then
          return .disconnected peakMem
      | .err .EINTR => pure ()
      | _ => return .disconnected peakMem
    return .disconnected peakMem
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close fd)

private def timeoutForOp (lp : LaneProfile) : KernelOp → Nat
  | .checkModule ..   => lp.checkTimeoutMs
  | .evalFast ..      => lp.evalTimeoutMs
  | .buildExe ..      => lp.buildTimeoutMs
  | .verifyExeSeal .. => 5000

structure PoolCoordinator where
  selfExe       : FilePath
  casDir        : FilePath
  libPath       : FilePath
  cfg           : Lean4dNixConfig
  ledger        : Std.Mutex SealLedger
  rrCursor      : Std.Mutex Nat
  casSlotCache  : Std.Mutex (Std.HashMap String String)
  casHeavyCache : Std.Mutex (Std.HashMap String Bool)
  slimSlots     : Array WorkerSlot
  heavySlots    : Array WorkerSlot

private def readModRefPrefix (casDir : FilePath) (r : ModRef) (maxBytes : Nat := 4096) : IO String := do
  match r with
  | .inline src => return bytesToStr (src.take maxBytes)
  | .casBlob sha =>
    let shaStr := bytesToStr sha
    try
      let raw ← IO.FS.readBinFile (casDir / "blob" / shaStr)
      let prefixBytes := if raw.size > maxBytes then raw.extract 0 maxBytes else raw
      return String.fromUTF8Lossy prefixBytes
    catch _ =>
      return ""

/-- Use official `Lean.Parser.parseHeader` (`mkEmptyEnvironment`, zero `.olean` loading) +
    `Lean.Elab.headerToImports` to detect whether any leading `import` touches `heavyRoots`
    with 100% compiler-exact comment & syntax handling (bounded prefix prevents hostile payloads). -/
private def sourceTouchesHeavyRootsIO (heavyRoots : List String) (src : String) : IO Bool := do
  if heavyRoots.isEmpty then return false
  try
    let input := Lean.Parser.mkInputContext src "<route>"
    let (header, _, _) ← Lean.Parser.parseHeader input
    let imps := Lean.Elab.headerToImports header (includeInit := false)
    return imps.any fun imp => heavyRoots.contains imp.module.getRoot.toString
  catch _ =>
    return false

private def modRefTouchesHeavy (coord : PoolCoordinator) (r : ModRef) : IO Bool := do
  if coord.cfg.heavyImportRoots.isEmpty then return false
  match r with
  | .inline src =>
    let txt := bytesToStr (src.take 65536)
    sourceTouchesHeavyRootsIO coord.cfg.heavyImportRoots txt
  | .casBlob sha =>
    let shaStr := bytesToStr sha
    let cached? ← coord.casHeavyCache.atomically do return (← get)[shaStr]?
    if let some b := cached? then return b
    let txt ← readModRefPrefix coord.casDir r 65536
    let isH ← sourceTouchesHeavyRootsIO coord.cfg.heavyImportRoots txt
    coord.casHeavyCache.atomically do
      let m ← get
      let m' := if m.size >= 4096 then ({} : Std.HashMap String Bool) else m
      set (m'.insert shaStr isH)
    return isH

private def opTouchesHeavyRoots (coord : PoolCoordinator) (op : KernelOp) : IO Bool := do
  if coord.heavySlots.isEmpty then return false
  let refs : List ModRef := match op with
    | .checkModule deps m   => m :: deps
    | .evalFast deps m _    => m :: deps
    | .buildExe deps _      => deps
    | .verifyExeSeal _      => []
  for r in refs do
    if ← modRefTouchesHeavy coord r then
      return true
  return false

/-- Resolve a STABLE module/slot name hint so edits to a file (`checkModule` via `.casBlob` or
    `.inline`, followed by `evalFast` and `buildExe`) always stick to the SAME warm worker slot
    instead of bouncing across cold workers on every content-SHA change. -/
private def resolveStableSlotHint (coord : PoolCoordinator) (op : KernelOp) : IO String := do
  match op with
  | .checkModule _ (.inline src) =>
    let txt := bytesToStr (src.take 2048)
    return (extractStableSlotFromSource txt).getD (bytesToStr (src.take 96))
  | .checkModule _ (.casBlob sha) =>
    let shaStr := bytesToStr sha
    let cached? ← coord.casSlotCache.atomically do return (← get)[shaStr]?
    if let some slot := cached? then
      return slot
    let txt ← readModRefPrefix coord.casDir (.casBlob sha) 2048
    let slot := (extractStableSlotFromSource txt).getD shaStr
    coord.casSlotCache.atomically do
      let m ← get
      let m' := if m.size >= 4096 then ({} : Std.HashMap String String) else m
      set (m'.insert shaStr slot)
    return slot
  | .buildExe _ entry =>
    return slotFromDeclName (bytesToStr entry)
  | .evalFast _ _ decl =>
    return slotFromDeclName (bytesToStr decl)
  | .verifyExeSeal _ =>
    return "_seal"

private def pickFromPool (coord : PoolCoordinator) (pool : Array WorkerSlot) (op : KernelOp) :
    IO WorkerSlot := do
  if hPos : 0 < pool.size then
    if pool.size == 1 then
      return pool[0]
    if coord.cfg.routingMode == .roundRobin then
      let cur ← coord.rrCursor.atomically do
        let c ← get
        set ((c + 1) % pool.size)
        return c
      let idx := cur % pool.size
      have hIdx : idx < pool.size := Nat.mod_lt _ hPos
      return pool[idx]
    let slotHint ← resolveStableSlotHint coord op
    let pref := computeStickySlot coord.cfg.routingMode pool.size slotHint % pool.size
    have hPref : pref < pool.size := Nat.mod_lt _ hPos
    if !(← pool[pref].busy.get) then
      return pool[pref]
    for off in [1:pool.size] do
      let j := (pref + off) % pool.size
      have hJ : j < pool.size := Nat.mod_lt _ hPos
      if !(← pool[j].busy.get) then
        return pool[j]
    let cur ← coord.rrCursor.atomically do
      let c ← get
      set ((c + 1) % pool.size)
      return c
    let idx := cur % pool.size
    have hIdx : idx < pool.size := Nat.mod_lt _ hPos
    return pool[idx]
  else
    throw (IO.userError "lojita-lean4d: zero workers in selected lane")

private def pickSlot (coord : PoolCoordinator) (op : KernelOp) : IO WorkerSlot := do
  let needsHeavy ← opTouchesHeavyRoots coord op
  if needsHeavy && !coord.heavySlots.isEmpty then
    pickFromPool coord coord.heavySlots op
  else if !coord.slimSlots.isEmpty then
    pickFromPool coord coord.slimSlots op
  else if !coord.heavySlots.isEmpty then
    pickFromPool coord coord.heavySlots op
  else
    throw (IO.userError "lojita-lean4d: zero workers configured")

private def recordMintedSeal (coord : PoolCoordinator) (op : KernelOp) (rawRep : Bytes) : IO Unit := do
  match op with
  | .checkModule .. =>
    if let some (.ok mSeal) := decodeKernelReply .modSeal rawRep then
      coord.ledger.atomically <| modify fun L =>
        if L.mintedMods.contains mSeal then L else { L with mintedMods := mSeal :: L.mintedMods }
  | .buildExe .. =>
    if let some (.ok eSeal) := decodeKernelReply .exeSeal rawRep then
      coord.ledger.atomically <| modify fun L =>
        if L.mintedExes.contains eSeal then L else { L with mintedExes := eSeal :: L.mintedExes }
  | _ => pure ()

private def limitMiBOf (lp : LaneProfile) : Option Nat :=
  some (lp.budget.memBytes / (1024 * 1024))

private def respawnSlot (coord : PoolCoordinator) (slot : WorkerSlot) (wp : WorkerProc)
    (reasonTag : String) : IO WorkerProc := do
  teardownWorkerProc wp
  try
    let wpNew ← spawnWorkerInSlot coord.selfExe coord.cfg slot.lane coord.casDir coord.libPath
      slot.idx slot.sockPath slot.stageFile
    IO.println s!"[lojita-lean4d] RESPAWNED worker-{slot.idx} ({slot.lane.lane.toString}) pid={wpNew.pid} (reason={reasonTag})"
    (← IO.getStdout).flush
    return wpNew
  catch e =>
    IO.eprintln s!"[lojita-lean4d] ERROR respawning worker-{slot.idx} ({slot.lane.lane.toString}): {e}"
    return ({ cgDir? := wp.cgDir? } : WorkerProc)

private def dispatchPooledReq (coord : PoolCoordinator) (rawReq : Bytes) : IO Bytes := do
  let some op := decodeKernelOp rawReq
    | return wireMalformedReqErr
  -- Fast path: `verifyExeSeal` answered directly by Coordinator's authoritative SealLedger (< 0.1 ms)
  match op with
  | .verifyExeSeal cand =>
    let isMinted ← coord.ledger.atomically do return (← get).mintedExes.contains cand
    return encodeKernelReply .sealValid (.ok isMinted)
  | _ =>
    let slot ← pickSlot coord op
    let timeoutMs := timeoutForOp slot.lane op
    slot.busy.set true
    try
      slot.lock.atomically do
        let wp ← get
        discard <| tryWriteFile slot.stageFile "dispatch||0\n"
        let startMs ← IO.monoMsNow
        let memBefore ← readCgroupMemBytes wp.cgDir?
        let oomBefore ← readCgroupOomKills wp.cgDir?
        let outcome ← forwardRawFrameBounded slot.sockPath wp.cgDir? rawReq timeoutMs coord.cfg.hostMinAvailMiB
        let wallMs := (← IO.monoMsNow) - startMs
        match outcome with
        | .reply repBytes _ =>
          recordMintedSeal coord op repBytes
          return repBytes
        | .timedOut peakMem =>
          let prog ← readStageProgressFrom slot.stageFile
          let deltaMiB := if peakMem > memBefore then (peakMem - memBefore) / (1024 * 1024) else 0
          let wpNew ← respawnSlot coord slot wp "wall_timeout"
          set wpNew
          let fault : KernelFault := {
            kind        := .killedTimeout
            stage       := prog.stage
            decl        := prog.decl
            line        := prog.line
            wallMs      := some wallMs
            rssPeakMiB  := some (peakMem / (1024 * 1024))
            rssDeltaMiB := some deltaMiB
            limitMiB    := limitMiBOf slot.lane
            detail      := s!"worker-{slot.idx} ({slot.lane.lane.toString}) killed externally via cgroup.kill after exceeding wall-clock timeout ({timeoutMs} ms); fresh worker respawned"
          }
          return encodeKernelReply op.retKind (.error (strToBytes (toString fault)))
        | .hostMemEmergency peakMem hostAvailMB =>
          let prog ← readStageProgressFrom slot.stageFile
          let deltaMiB := if peakMem > memBefore then (peakMem - memBefore) / (1024 * 1024) else 0
          let wpNew ← respawnSlot coord slot wp "host_low_mem"
          set wpNew
          let fault : KernelFault := {
            kind        := .killedOom
            stage       := prog.stage
            decl        := prog.decl
            line        := prog.line
            wallMs      := some wallMs
            rssPeakMiB  := some (peakMem / (1024 * 1024))
            rssDeltaMiB := some deltaMiB
            limitMiB    := limitMiBOf slot.lane
            detail      := s!"worker-{slot.idx} ({slot.lane.lane.toString}) preempted via cgroup.kill: host MemAvailable ({hostAvailMB} MiB) dropped below floor ({coord.cfg.hostMinAvailMiB} MiB); fresh worker respawned"
          }
          return encodeKernelReply op.retKind (.error (strToBytes (toString fault)))
        | .disconnected peakMem =>
          IO.sleep 60
          let prog ← readStageProgressFrom slot.stageFile
          let oomAfter ← readCgroupOomKills wp.cgDir?
          let wasOom : Bool := decide (oomAfter > oomBefore)
          let finalPeak := max peakMem (← readCgroupMemBytes wp.cgDir?)
          let deltaMiB := if finalPeak > memBefore then (finalPeak - memBefore) / (1024 * 1024) else 0
          let wpNew ← respawnSlot coord slot wp (if wasOom then "cgroup_oom" else "crash")
          set wpNew
          let fault : KernelFault :=
            if wasOom then
              { kind        := .killedOom
                stage       := prog.stage
                decl        := prog.decl
                line        := prog.line
                wallMs      := some wallMs
                rssPeakMiB  := some (finalPeak / (1024 * 1024))
                rssDeltaMiB := some deltaMiB
                limitMiB    := limitMiBOf slot.lane
                detail      := s!"worker-{slot.idx} ({slot.lane.lane.toString}) terminated by cgroup v2 hard memory ceiling (memory.max={slot.lane.budget.memBytes} bytes, swap={slot.lane.swapMaxBytes}, oom_kill={oomAfter}); host unaffected and fresh worker respawned" }
            else
              { kind        := .crashed
                stage       := prog.stage
                decl        := prog.decl
                line        := prog.line
                wallMs      := some wallMs
                rssPeakMiB  := some (finalPeak / (1024 * 1024))
                rssDeltaMiB := some deltaMiB
                limitMiB    := limitMiBOf slot.lane
                detail      := s!"worker-{slot.idx} ({slot.lane.lane.toString}) exited unexpectedly (crash/signal); fresh worker respawned" }
          return encodeKernelReply op.retKind (.error (strToBytes (toString fault)))
    finally
      slot.busy.set false

private def servePooledClientConn (coord : PoolCoordinator) (clientFd : Fd) : IO Unit := do
  try
    let mut rdr : BufReader := { fd := clientFd }
    repeat
      let (reqOpt, rdr') ← runPosixMachineIO (recvWireFrameMachine hIoCore rdr)
      rdr := rdr'
      let some reqBytes := reqOpt | break
      let repPayload ← dispatchPooledReq coord reqBytes
      let ok ← runPosixMachineIO (sendWireFrameMachine hIoCore clientFd repPayload)
      unless ok do break
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close clientFd)

def runPoolCoordinatorForever (selfExe sockPath casDir libPath : FilePath)
    (pidFile? : Option FilePath := none) : IO UInt32 := do
  let cfg ← loadLean4dNixConfigIO (casDir / "nix-mod-store").toString
  match cfg.validate with
  | .error e => throw (IO.userError s!"[lojita-lean4d] FATAL config validation failed: {e}")
  | .ok ()   => pure ()
  let linkedCustom? ← DriverNext.registeredCustomEvictNameIO
  if let some want := cfg.evictPolicy.customName? then
    if linkedCustom? != some want then
      throw (IO.userError s!"[lojita-lean4d] FATAL: config requires evict_strategy=custom:{want}, but generation binary links custom={linkedCustom?.getD "none"}")
  let genHash := generationHash cfg
  IO.FS.createDirAll casDir
  if cfg.enableDiskL2 && !cfg.diskStoreDir.isEmpty then
    ensureDiskStoreDirs (FilePath.mk cfg.diskStoreDir)
  let cgReady ← ensureCgroupRoot cfg
  if cfg.requireCgroup && !cgReady then
    throw (IO.userError s!"[lojita-lean4d] FATAL: failed to initialize cgroup v2 root {cfg.cgroupRoot} (require_cgroup=1)")
  let sockTag := (sha256HexStr sockPath.toString).take 8 |>.toString
  let candDir := (sockPath.parent.getD ".") / s!"w-{sockTag}"
  let workerSockDir : FilePath :=
    if (candDir / "99.s").toString.utf8ByteSize < 104 then candDir
    else FilePath.mk s!"/tmp/ljw-{sockTag}"
  IO.FS.createDirAll workerSockDir
  let mut laneSpecs : Array LaneProfile := Array.mkEmpty cfg.totalWorkers
  for _ in [:cfg.slim.count] do
    laneSpecs := laneSpecs.push cfg.slim
  for _ in [:cfg.heavy.count] do
    laneSpecs := laneSpecs.push cfg.heavy
  let mut spawnTasks : Array (Nat × LaneProfile × FilePath × FilePath × Task (Except IO.Error WorkerProc)) :=
    Array.mkEmpty laneSpecs.size
  for (lp, i) in laneSpecs.zipIdx do
    let wSock := workerSockDir / s!"{i}.s"
    let wStage := workerSockDir / s!"{i}.st"
    let t ← IO.asTask (prio := .dedicated) do
      spawnWorkerInSlot selfExe cfg lp casDir libPath i wSock wStage
    spawnTasks := spawnTasks.push (i, lp, wSock, wStage, t)
  let mut slimSlots : Array WorkerSlot := Array.mkEmpty cfg.slim.count
  let mut heavySlots : Array WorkerSlot := Array.mkEmpty cfg.heavy.count
  for (i, lp, wSock, wStage, t) in spawnTasks do
    let wp ← IO.ofExcept (← IO.wait t)
    let slot : WorkerSlot := {
      idx       := i
      lane      := lp
      sockPath  := wSock
      stageFile := wStage
      busy      := ← IO.mkRef false
      lock      := ← Std.Mutex.new wp
    }
    match lp.lane with
    | .slim  => slimSlots := slimSlots.push slot
    | .heavy => heavySlots := heavySlots.push slot
  let coord : PoolCoordinator := {
    selfExe, casDir, libPath, cfg
    ledger        := ← Std.Mutex.new {}
    rrCursor      := ← Std.Mutex.new 0
    casSlotCache  := ← Std.Mutex.new {}
    casHeavyCache := ← Std.Mutex.new {}
    slimSlots
    heavySlots
  }
  if let some p := sockPath.parent then IO.FS.createDirAll p
  if ← sockPath.pathExists then IO.FS.removeFile sockPath
  let .ok (listenFd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.socketEx true false false true)
    | throw (IO.userError "lojita-lean4d: socketEx failed")
  try
    let sockBytes := strToBytes sockPath.toString
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.bindSock listenFd (.unix sockBytes))
      | throw (IO.userError s!"lojita-lean4d: bindSock failed on {sockPath}")
    let .ok () ← Lojita.Runtime.WorldRunner.perform [] (.listenSock listenFd 256)
      | throw (IO.userError "lojita-lean4d: listenSock failed")
    let pid ← IO.Process.getPID
    if let some pf := pidFile? then
      if let some p := pf.parent then IO.FS.createDirAll p
      IO.FS.writeFile pf s!"{pid}\n"
    let slimMiB := cfg.slim.budget.memBytes / (1024 * 1024)
    let heavyMiB := cfg.heavy.budget.memBytes / (1024 * 1024)
    let poolMiB := cfg.poolCap.memBytes / (1024 * 1024)
    IO.println s!"[lojita-lean4d] READY pid={pid} gen={genHash.take 12} slim={cfg.slim.count}x{slimMiB}MiB heavy={cfg.heavy.count}x{heavyMiB}MiB(preload={csvAmbients cfg.heavy.preloadAmbients}) poolCap={poolMiB}MiB cgroup={cgReady} root={cfg.cgroupRoot} evict={cfg.evictPolicy.toString} linkedCustom={linkedCustom?.getD "none"} routing={cfg.routingMode.toString} l2={cfg.enableDiskL2} hostFloor={cfg.hostMinAvailMiB}MiB sock={sockPath} cas={casDir}"
    (← IO.getStdout).flush
    repeat
      match ← Lojita.Runtime.WorldRunner.perform [] (.ppoll [⟨listenFd, 1⟩] (some 250) false) with
      | .ok ([revents] : List Nat) =>
        if revents &&& 1 != 0 then
          if let .ok (cfd : Fd) ← Lojita.Runtime.WorldRunner.perform [] (.acceptSock listenFd false true) then
            discard <| IO.asTask (prio := .dedicated) (servePooledClientConn coord cfd)
      | _ => pure ()
    return 0
  finally
    discard <| Lojita.Runtime.WorldRunner.perform [] (.close listenFd)
    for slot in slimSlots do
      slot.lock.atomically do teardownWorkerProc (← get)
    for slot in heavySlots do
      slot.lock.atomically do teardownWorkerProc (← get)

end LojitaDaemonNext.WorkerPoolNext
