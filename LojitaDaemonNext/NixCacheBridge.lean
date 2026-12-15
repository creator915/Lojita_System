import Lean
import Lojita.Kernel.ResidentImport
import LojitaDaemonNext.KernelLimitsNext
import LojitaDaemonNext.CompileGuardNext
import LojitaSys.Cache.Spec
import LojitaSys.Lean4d.NixConfig

namespace LojitaDaemonNext.NixCacheBridge
open Lean System Lojita.Kernel LojitaDaemonNext.Kernel LojitaSys.Cache.Spec LojitaSys.Lean4d.NixConfig

/- ## 1. Declarative Nix Generation Configuration Loading -/

private def resolveConfFilePathIO (defaultGenPath : FilePath := ".lojita/generations/current/lean4d.conf") :
    IO (Option FilePath) := do
  if let some p := (← IO.getEnv "LOJITA_LEAN4D_CONF") then
    let t := p.trimAscii.toString
    if !t.isEmpty && (← (FilePath.mk t).pathExists) then
      return some (FilePath.mk t)
  if ← defaultGenPath.pathExists then
    return some defaultGenPath
  if let some p := (← IO.getEnv "LOJITA_CACHE_CONF") then
    let t := p.trimAscii.toString
    if !t.isEmpty && (← (FilePath.mk t).pathExists) then
      return some (FilePath.mk t)
  return none

/-- Load full declarative `Lean4dNixConfig` from `LOJITA_LEAN4D_CONF` or active Nix generation
    `.lojita/generations/current/lean4d.conf` (fallback `LOJITA_CACHE_CONF` / defaults), plus
    optional environment overrides, enforcing strict normalization. -/
def loadLean4dNixConfigIO (defaultDiskDir : String := "")
    (defaultGenPath : FilePath := ".lojita/generations/current/lean4d.conf") :
    IO Lean4dNixConfig := do
  let mut cfg : Lean4dNixConfig := { defaultLean4dConfig with diskStoreDir := defaultDiskDir }
  if let some confFile ← resolveConfFilePathIO defaultGenPath then
    let txt ← IO.FS.readFile confFile
    cfg := parseLean4dNixConfig txt cfg
  -- Optional env overrides (for isolated test pools & dynamic launch overrides)
  if let some s := ← IO.getEnv "LOJITA_WORKER_CGROUP_ROOT" then
    let t := s.trimAscii.toString
    if !t.isEmpty then cfg := { cfg with cgroupRoot := t }
  if let some s := ← IO.getEnv "LOJITA_REQUIRE_CGROUP" then
    let t := s.trimAscii.toString
    if t == "0" || t == "false" then cfg := { cfg with requireCgroup := false }
    else if t == "1" || t == "true" then cfg := { cfg with requireCgroup := true }
  if let some s := ← IO.getEnv "LOJITA_POOL_MEM_MAX" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with poolCap := { cfg.poolCap with memBytes := n } }
  if let some s := ← IO.getEnv "LOJITA_POOL_CPU_US" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with poolCap := { cfg.poolCap with cpuUsPer100ms := n } }
  if let some s := ← IO.getEnv "LOJITA_POOL_PIDS_MAX" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with poolCap := { cfg.poolCap with pids := n } }
  if let some s := ← IO.getEnv "LOJITA_HOST_MIN_AVAIL_MB" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with hostMinAvailMiB := n }
  if let some s := ← IO.getEnv "LOJITA_SLIM_WORKERS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with count := n } }
  if let some s := ← IO.getEnv "LOJITA_HEAVY_WORKERS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with heavy := { cfg.heavy with count := n } }
  -- Legacy `LOJITA_WORKERS` override (sets slim=N, heavy=0 unless LOJITA_HEAVY_WORKERS explicitly set)
  if (← IO.getEnv "LOJITA_SLIM_WORKERS").isNone then
    if let some s := ← IO.getEnv "LOJITA_WORKERS" then
      if let some n := s.trimAscii.toString.toNat? then
        let hCount := match ← IO.getEnv "LOJITA_HEAVY_WORKERS" with
          | some hs => hs.trimAscii.toString.toNat?.getD 0
          | none    => 0
        cfg := { cfg with slim := { cfg.slim with count := n }, heavy := { cfg.heavy with count := hCount } }
  if let some s := ← IO.getEnv "LOJITA_WORKER_MEM_MAX" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with memBytes := n } } }
  if let some s := ← IO.getEnv "LOJITA_WORKER_CPU_MAX" then
    let tok := ((s.trimAscii.toString.splitOn " ").headD "").trimAscii.toString
    if let some n := tok.toNat? then
      cfg := { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with cpuUsPer100ms := n } } }
  if let some s := ← IO.getEnv "LOJITA_WORKER_PIDS_MAX" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with pids := n } } }
  if let some s := ← IO.getEnv "LOJITA_CHECK_TIMEOUT_MS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with checkTimeoutMs := n } }
  if let some s := ← IO.getEnv "LOJITA_EVAL_TIMEOUT_MS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with evalTimeoutMs := n } }
  if let some s := ← IO.getEnv "LOJITA_BUILD_TIMEOUT_MS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with buildTimeoutMs := n } }
  if let some s := ← IO.getEnv "LOJITA_EVICT_STRATEGY" then
    if let some p := EvictPolicyKind.ofString? s then
      cfg := { cfg with evictPolicy := p }
  if let some s := ← IO.getEnv "LOJITA_CACHE_ROUTING" then
    if let some rm := RoutingMode.ofString? s then
      cfg := { cfg with routingMode := rm }
  if let some s := ← IO.getEnv "LOJITA_CACHE_CAP" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with maxEntries := max 1 n } }
  if let some s := ← IO.getEnv "LOJITA_CACHE_HIGH_WATER_MB" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with highWaterMiB := max 256 n } }
  if let some s := ← IO.getEnv "LOJITA_MAX_MEM_MB" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with softMaxMemMiB := max 384 n } }
  if let some s := ← IO.getEnv "LOJITA_REQ_DELTA_MEM_MB" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with reqDeltaMemMiB := max 256 n } }
  if let some s := ← IO.getEnv "LOJITA_MAX_HEARTBEATS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with maxHeartbeats := max 1000 n } }
  if let some s := ← IO.getEnv "LOJITA_MAX_REC_DEPTH" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with maxRecDepth := max 256 n } }
  if let some s := ← IO.getEnv "LOJITA_CBV_MAX_STEPS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with slim := { cfg.slim with cbvMaxSteps := max 1000 n } }
  if let some s := ← IO.getEnv "LOJITA_CACHE_DISK_L2" then
    let t := s.trimAscii.toString
    if t == "0" || t == "false" then cfg := { cfg with enableDiskL2 := false }
    else if t == "1" || t == "true" then cfg := { cfg with enableDiskL2 := true }
  if let some s := ← IO.getEnv "LOJITA_CACHE_DIR" then
    let t := s.trimAscii.toString
    if !t.isEmpty then cfg := { cfg with diskStoreDir := t }
  if cfg.diskStoreDir.isEmpty && !defaultDiskDir.isEmpty then
    cfg := { cfg with diskStoreDir := defaultDiskDir }
  return cfg.normalized

def loadEvictPolicyIO : IO EvictPolicyKind := do
  if let some s := ← IO.getEnv "LOJITA_EVICT_STRATEGY" then
    if let some p := EvictPolicyKind.ofString? s then
      return p
  if let some confFile ← resolveConfFilePathIO then
    let txt ← IO.FS.readFile confFile
    return (parseLean4dNixConfig txt).evictPolicy
  return .deadDraftFirstLfuLru

def loadDiskL2MaxBytesIO : IO Nat := do
  if let some s := ← IO.getEnv "LOJITA_DISK_L2_MAX_MIB" then
    if let some m := s.trimAscii.toString.toNat? then
      return m * 1024 * 1024
  return defaultLean4dConfig.poolCap.diskBytes

/-- Resolve effective per-worker `CacheConfig` from declarative Nix config + env overrides,
    clamping `highWaterMiB` strictly below `softMaxMemMiB` to guarantee L1 GC fires before C++ limit. -/
def loadCacheConfigIO (defaultDiskDir : String := "") : IO CacheConfig := do
  let mut cfg : CacheConfig := { diskStoreDir := defaultDiskDir, highWaterMiB := 2048 }
  if let some confPath := (← IO.getEnv "LOJITA_CACHE_CONF") then
    let p := confPath.trimAscii.toString
    if !p.isEmpty then
      if ← (FilePath.mk p).pathExists then
        let txt ← IO.FS.readFile p
        cfg := parseCacheConfig txt cfg
  if let some s := ← IO.getEnv "LOJITA_CACHE_CAP" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with maxEntries := max 1 n }
  if let some s := ← IO.getEnv "LOJITA_CACHE_HIGH_WATER_MB" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with highWaterMiB := max 256 n }
  if let some s := ← IO.getEnv "LOJITA_CACHE_EVICT_TARGET_PCT" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with evictTargetPct := min 95 (max 10 n) }
  if let some s := ← IO.getEnv "LOJITA_CACHE_MAX_DEAD_DRAFTS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with maxDeadDraftsPerSlot := n }
  if let some s := ← IO.getEnv "LOJITA_CACHE_DISK_L2" then
    let t := s.trimAscii.toString
    if t == "0" || t == "false" then
      cfg := { cfg with enableDiskL2 := false }
    else if t == "1" || t == "true" then
      cfg := { cfg with enableDiskL2 := true }
  if let some s := ← IO.getEnv "LOJITA_CACHE_DIR" then
    let t := s.trimAscii.toString
    if !t.isEmpty then
      cfg := { cfg with diskStoreDir := t }
  if let some s := ← IO.getEnv "LOJITA_CACHE_MAX_REGIONS" then
    if let some n := s.trimAscii.toString.toNat? then
      cfg := { cfg with maxMappedRegions := max 16 n }
  if let some s := ← IO.getEnv "LOJITA_CACHE_ROUTING" then
    if let some rm := RoutingMode.ofString? s then
      cfg := { cfg with routingMode := rm }
  if cfg.diskStoreDir.isEmpty && !defaultDiskDir.isEmpty then
    cfg := { cfg with diskStoreDir := defaultDiskDir }
  let (_, _, clampedHigh) ← readNormalizedMemoryTiers 3072 2048 cfg.highWaterMiB
  return { cfg with highWaterMiB := min cfg.highWaterMiB clampedHigh }

/- ## 2. Lossless `Lean.Name` Codec for Nix Disk Manifests -/

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def escapeSeg (s : String) : String := Id.run do
  let mut out := ""
  for b in s.toUTF8.data do
    let c := b.toNat
    if (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 95 || c == 45 || c == 39 then
      out := out.push (Char.ofNat c)
    else
      out := out.push '%' |>.push (hexChar (c / 16)) |>.push (hexChar (c % 16))
  return out

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if n >= 48 && n <= 57 then some (n - 48)
  else if n >= 97 && n <= 102 then some (n - 87)
  else if n >= 65 && n <= 70 then some (n - 55)
  else none

private def unescapeSeg (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : ByteArray := ByteArray.emptyWithCapacity cs.size
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '%' && i + 2 < cs.size then
      match hexVal cs[i + 1]!, hexVal cs[i + 2]! with
      | some hi, some lo =>
        out := out.push (hi * 16 + lo).toUInt8
        i := i + 3
      | _, _ =>
        out := out.push cs[i]!.toNat.toUInt8
        i := i + 1
    else
      out := out.push cs[i]!.toNat.toUInt8
      i := i + 1
  return String.fromUTF8! out

/-- Losslessly encode any `Lean.Name` (preserving both `.str` and `.num` components). -/
def encodeLeanName (n : Name) : String :=
  let rec go : Name → List String → List String
    | .anonymous, acc => acc
    | .str p s, acc   => go p (("s:" ++ escapeSeg s) :: acc)
    | .num p k, acc   => go p (("n:" ++ toString k) :: acc)
  String.intercalate "/" (go n [])

/-- Decode a string produced by `encodeLeanName`. -/
def decodeLeanName (s : String) : Name :=
  if s.isEmpty then .anonymous
  else
    (s.splitOn "/").foldl (init := Name.anonymous) fun acc seg =>
      if seg.startsWith "s:" then
        Name.str acc (unescapeSeg (seg.drop 2).toString)
      else if seg.startsWith "n:" then
        Name.num acc ((seg.drop 2).toString.toNat?.getD 0)
      else
        acc

def encodeNameSet (ns : NameSet) : List String :=
  (ns.foldl (fun acc n => acc.push (encodeLeanName n)) #[]).toList

def decodeNameSet (xs : List String) : NameSet :=
  xs.foldl (fun acc s => acc.insert (decodeLeanName s)) {}

def encodeNameArray (xs : Array Name) : List String :=
  (xs.map encodeLeanName).toList

def decodeNameArray (xs : List String) : Array Name :=
  (xs.map decodeLeanName).toArray

/- ## 3. Shared Cross-Worker Nix Disk Store (Write-Once Atomic Artifacts) -/

def ensureDiskStoreDirs (storeDir : FilePath) : IO Unit := do
  IO.FS.createDirAll (storeDir / "elab")
  IO.FS.createDirAll (storeDir / "ir")
  IO.FS.createDirAll (storeDir / "meta")
  IO.FS.createDirAll (storeDir / "obj")
  IO.FS.createDirAll (storeDir / "roots")

private def removeQuiet (p : FilePath) : IO Unit := do
  try
    if ← p.pathExists then IO.FS.removeFile p
  catch _ =>
    pure ()

private initialize l2BudgetCheckCounter : IO.Ref Nat ← IO.mkRef 0
private initialize l2BudgetExceeded : IO.Ref Bool ← IO.mkRef false

private def dirBytesSum (dir : FilePath) : IO Nat := do
  if !(← dir.pathExists) then return 0
  let mut tot : Nat := 0
  try
    for entry in ← dir.readDir do
      let md ← entry.path.metadata
      tot := tot + md.byteSize.toNat
  catch _ =>
    pure ()
  return tot

/-- Non-destructive L2 disk budget guard: samples store size every 32 writes and skips adding
    new L2 blobs when `maxBytes > 0` is exceeded (never deletes existing L2 entries from workers,
    preserving L1/L2 structural isolation — offline GC is run via `lojita-cache-ctl gc`). -/
def l2DiskWithinBudgetIO (storeDir : FilePath) (maxBytes : Nat) : IO Bool := do
  if maxBytes == 0 then return true
  let cnt ← l2BudgetCheckCounter.modifyGet fun c => (c, c + 1)
  if cnt % 32 != 0 then
    return !(← l2BudgetExceeded.get)
  let bElab ← dirBytesSum (storeDir / "elab")
  let bIr   ← dirBytesSum (storeDir / "ir")
  let bObj  ← dirBytesSum (storeDir / "obj")
  let exceeded := bElab + bIr + bObj >= maxBytes
  l2BudgetExceeded.set exceeded
  return !exceeded

/-- Persist an elaborated `ModuleData` + canonical `DiskMeta` atomically into `<storeDir>`.
    Uses a unique per-hash module tag so `CompactedRegion` mmap base addresses never collide. -/
def saveElabToDisk (storeDir : FilePath) (meta0 : DiskMeta) (md : ModuleData)
    (maxDiskBytes : Nat := 0) : IO Unit := do
  try
    ensureDiskStoreDirs storeDir
    let key := meta0.key
    let finalOlean := storeDir / "elab" / s!"{key}.olean"
    let finalMeta  := storeDir / "meta" / s!"{key}.meta"
    if (← finalOlean.pathExists) && (← finalMeta.pathExists) then
      return
    if !(← l2DiskWithinBudgetIO storeDir maxDiskBytes) then
      return
    let pid ← IO.Process.getPID
    let ns ← IO.monoNanosNow
    let tmpOlean := storeDir / "elab" / s!"{key}.{pid}.{ns}.tmp"
    let tmpMeta  := storeDir / "meta" / s!"{key}.{pid}.{ns}.tmp"
    try
      let mmapTag := Name.mkSimple s!"lojita_ca_e_{key.take 20}"
      saveModuleData tmpOlean mmapTag md
      let oleanBytes ← IO.FS.readBinFile tmpOlean
      let elabSha := sha256HexBA oleanBytes
      IO.FS.rename tmpOlean finalOlean
      let nowMs ← IO.monoMsNow
      let metaFull : DiskMeta := { meta0 with elabSha, tsMs := nowMs }
      IO.FS.writeFile tmpMeta (renderDiskMeta metaFull)
      IO.FS.rename tmpMeta finalMeta
    finally
      removeQuiet tmpOlean
      removeQuiet tmpMeta
  catch _ =>
    pure ()

/-- Load & integrity-verify an elaborated `ModuleData` + `DiskMeta` from `<storeDir>`.
    Returns `(DiskMeta, ModuleData, CompactedRegion)` on verified hit. -/
def loadElabFromDisk (storeDir : FilePath) (toolchain key expectedSlot : String)
    (expectedDeps : List ContentKey) : IO (Option (DiskMeta × ModuleData × CompactedRegion)) := do
  try
    let metaPath  := storeDir / "meta" / s!"{key}.meta"
    let oleanPath := storeDir / "elab" / s!"{key}.olean"
    if !(← metaPath.pathExists) || !(← oleanPath.pathExists) then
      return none
    let txt ← IO.FS.readFile metaPath
    let some dm := parseDiskMeta txt | return none
    unless dm.key == key && dm.toolchain == toolchain &&
           dm.slotName == expectedSlot && dm.deps == expectedDeps &&
           !dm.elabSha.isEmpty do
      return none
    let rawBytes ← IO.FS.readBinFile oleanPath
    unless sha256HexBA rawBytes == dm.elabSha do
      return none
    let (md, region) ← readModuleData oleanPath
    return some (dm, md, region)
  catch _ =>
    return none

/-- Persist an IR-materialized `ModuleData` atomically into `<storeDir>/ir/<key>.{olean,sha}`
    so `evalFast` and `buildExe` reuse IR across all workers without re-running LCNF. -/
def saveIrToDisk (storeDir : FilePath) (key : ContentKey) (md : ModuleData)
    (maxDiskBytes : Nat := 0) : IO Unit := do
  try
    ensureDiskStoreDirs storeDir
    let finalOlean := storeDir / "ir" / s!"{key}.olean"
    let finalSha   := storeDir / "ir" / s!"{key}.sha"
    if (← finalOlean.pathExists) && (← finalSha.pathExists) then
      return
    if !(← l2DiskWithinBudgetIO storeDir maxDiskBytes) then
      return
    let pid ← IO.Process.getPID
    let ns ← IO.monoNanosNow
    let tmpOlean := storeDir / "ir" / s!"{key}.{pid}.{ns}.tmp"
    let tmpSha   := storeDir / "ir" / s!"{key}.{pid}.{ns}.sha.tmp"
    try
      let mmapTag := Name.mkSimple s!"lojita_ca_i_{key.take 20}"
      saveModuleData tmpOlean mmapTag md
      let rawBytes ← IO.FS.readBinFile tmpOlean
      let irSha := sha256HexBA rawBytes
      IO.FS.rename tmpOlean finalOlean
      IO.FS.writeFile tmpSha (irSha ++ "\n")
      IO.FS.rename tmpSha finalSha
    finally
      removeQuiet tmpOlean
      removeQuiet tmpSha
  catch _ =>
    pure ()

/-- Load & integrity-verify an IR-materialized `ModuleData` from `<storeDir>/ir/<key>.{olean,sha}`. -/
def loadIrFromDisk (storeDir : FilePath) (key : ContentKey) :
    IO (Option (ModuleData × CompactedRegion)) := do
  try
    let oleanPath := storeDir / "ir" / s!"{key}.olean"
    let shaPath   := storeDir / "ir" / s!"{key}.sha"
    if !(← oleanPath.pathExists) || !(← shaPath.pathExists) then
      return none
    let expectedSha := (← IO.FS.readFile shaPath).trimAscii.toString
    if expectedSha.isEmpty then return none
    let rawBytes ← IO.FS.readBinFile oleanPath
    unless sha256HexBA rawBytes == expectedSha do
      return none
    let (md, region) ← readModuleData oleanPath
    return some (md, region)
  catch _ =>
    return none

end LojitaDaemonNext.NixCacheBridge
