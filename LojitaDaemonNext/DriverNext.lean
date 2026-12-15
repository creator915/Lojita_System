import LojitaCtx.Ambient
import Lojita.Kernel.ResidentImport
import Lojita.Kernel.AxiomGuard
import Lojita.Kernel.GroundEval
import LojitaSys.Cache.Spec
import LojitaSys.Resource.ElementSpec
import LojitaSys.Lean4d.NixConfig
import LojitaDaemonNext.ExtCount
import LojitaDaemonNext.KernelLimitsNext
import LojitaDaemonNext.KernelGuardNext
import LojitaDaemonNext.SyntaxTriageNext
import LojitaDaemonNext.ElabGuardNext
import LojitaDaemonNext.CompileGuardNext
import LojitaDaemonNext.NixCacheBridge

namespace LojitaDaemonNext.DriverNext
open Lean Elab Lojita.Kernel LojitaDaemonNext.Kernel
open LojitaSys.Cache.Spec LojitaSys.Resource.ElementSpec LojitaSys.Lean4d.NixConfig
open LojitaDaemonNext.NixCacheBridge

private structure CompiledModEntry where
  md      : ModuleData
  objPath : System.FilePath
  optTag  : String

private structure Resident where
  lib              : System.FilePath
  imports          : ImportState
  base             : Environment
  extCount         : Nat × Nat := (0, 0)
  cacheCfg         : CacheConfig := {}
  evictPolicy      : EvictPolicyKind := .deadDraftFirstLfuLru
  evictStrat       : EvictStrategy Snapshot := evictDeadDraftFirstLfuLru
  diskMaxBytes     : Nat := defaultLean4dConfig.poolCap.diskBytes
  worldRunnerReady : Bool := false
  /-- Primary Nix-style content-addressed DAG store (key = contentHash, explicit deps,
      liveHeads, dead-draft reclamation, leaf-only closure-preserving GC via pluggable `EvictStrategy`). -/
  modules          : CaStore Snapshot := CaStore.empty
  /-- Satellite maps pruned in strict lockstep with `modules` evictions. -/
  ambientEnvs      : Std.HashMap (Array Name) Environment := {}
  parents          : Std.HashMap (Array Name × Array String) Environment := {}
  compiledMods     : Std.HashMap String CompiledModEntry := {}
  irMods           : Std.HashMap String ModuleData := {}
  /-- CompactedRegions backing L2 disk `.olean` artifacts (deduped by `"e:"/"i:" ++ contentHash`). -/
  diskRegions      : Std.HashMap String (ModuleData × CompactedRegion) := {}
  stats            : CacheStats := {}
  preludeAudit     : PreludeAudit := default

private initialize session : IO.Ref (Option Resident) ← IO.mkRef none
private initialize driverLock : Std.Mutex Unit ← Std.Mutex.new ()
private initialize nextSnapshotId : IO.Ref Nat ← IO.mkRef 1
private initialize customEvictStrategyRef : IO.Ref (Option (String × EvictStrategy Snapshot)) ← IO.mkRef none

/-- Register a NixOS-generation-linked custom `EvictStrategy Snapshot` at daemon boot. -/
def registerCustomEvictStrategy (name : String) (strat : EvictStrategy Snapshot) : IO Unit :=
  customEvictStrategyRef.set (some (name, strat))

def registeredCustomEvictNameIO : IO (Option String) := do
  return (← customEvictStrategyRef.get).map Prod.fst

private def isAmbientName (n : Name) : Bool :=
  LojitaCtx.Ambient.isContextRoot n.getRoot.toString

private def pruneSatellites (r : Resident) (evicted : List ContentKey) : Resident :=
  if evicted.isEmpty then r
  else
    let evSet : Std.HashSet String := evicted.foldl (fun s k => s.insert k) {}
    let irMods' := evicted.foldl (fun m k => m.erase k) r.irMods
    let compiledMods' := evicted.foldl (fun m k => m.erase k) r.compiledMods
    let parents' := r.parents.fold (init := ({} : Std.HashMap (Array Name × Array String) Environment)) fun acc k v =>
      if k.2.any (fun h => evSet.contains h) then acc else acc.insert k v
    { r with
      irMods       := irMods'
      compiledMods := compiledMods'
      parents      := parents'
      stats        := { r.stats with leavesEvicted := r.stats.leavesEvicted + evicted.length }
    }

private def slimBaseImports : Array Import :=
  LojitaCtx.Ambient.preloadModules.toArray.map fun m => { module := m.toName }

private def dedupSortedNames (xs : Array Name) : Array Name := Id.run do
  let sorted := xs.qsort Name.quickLt
  let mut out : Array Name := #[]
  for n in sorted do
    if out.back? != some n then
      out := out.push n
  return out

private def extraBootAmbientsIO : IO (Array Name) := do
  match ← IO.getEnv "LOJITA_PRELOAD_AMBIENTS" with
  | some s =>
    let t := s.trimAscii.toString
    if t.isEmpty || t == "none" || t == "0" then
      return #[]
    let mut acc : Array Name := #[]
    for tok in t.splitOn "," do
      let m := tok.trimAscii.toString
      if !m.isEmpty && m != "none" then
        acc := acc.push m.toName
    return dedupSortedNames acc
  | none =>
    match ← IO.getEnv "LOJITA_PRELOAD_MATHLIB" with
    | some s => return if s.trimAscii.toString == "1" then #[`Mathlib] else #[]
    | none   => return #[]

private def snapshotWeight (snap : Snapshot) : Nat :=
  max 1 (snap.constants.size + snap.images.size * 16 + snap.extraAmbient.size * 256)

private def moduleRelPath (n : Name) (ext : String) : System.FilePath :=
  let comps := n.components.map fun
    | .str _ s => s
    | .num _ i => toString i
    | .anonymous => ""
  match comps with
  | [] => System.FilePath.mk ("." ++ ext)
  | h :: t =>
    let base := t.foldl (fun p s => p / s) (System.FilePath.mk h)
    base.addExtension ext

private partial def collectExportObjs (dir : System.FilePath) (acc : Array String) : IO (Array String) := do
  if !(← dir.pathExists) then return acc
  let mut res := acc
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then
      res ← collectExportObjs p res
    else if p.toString.endsWith ".c.o.export" && !p.toString.endsWith "/Main.c.o.export" then
      res := res.push p.toString
  return res

private def buildPkgDepsArchive (lib : System.FilePath) (neededMods : Array Name)
    (outArchive : System.FilePath) (ccTimeoutSec : Nat := 30) : IO (Option String) := do
  let pkgsDir := lib / ".." / ".." / ".." / "packages"
  if !(← pkgsDir.pathExists) then return none
  let cacheDir := lib / ".." / ".." / "pkg-obj-cache"
  let mut acc : Array String := #[]
  let mut pkgEntries : Array (String × System.FilePath) := #[]
  for entry in ← pkgsDir.readDir do
    let irDir := entry.path / ".lake" / "build" / "ir"
    if ← irDir.pathExists then
      pkgEntries := pkgEntries.push (entry.fileName, irDir)
      acc ← collectExportObjs irDir acc
  let mut toCompile : Array (System.FilePath × System.FilePath) := #[]
  for m in neededMods do
    let relC := moduleRelPath m "c"
    let relExport := moduleRelPath m "c.o.export"
    let relObj := moduleRelPath m "o"
    for (pkgName, irDir) in pkgEntries do
      let cFile := irDir / relC
      if ← cFile.pathExists then
        let exportObj := irDir / relExport
        if !(← exportObj.pathExists) then
          let cachedObj := cacheDir / pkgName / relObj
          if ← cachedObj.pathExists then
            acc := acc.push cachedObj.toString
          else
            toCompile := toCompile.push (cFile, cachedObj)
        break
  if !toCompile.isEmpty then
    let baseFlags := #[
      "-O1", "-DLEAN_EXPORTING",
      "-I", (toolchainRoot / "include").toString,
      "-ffp-contract=off", "-ffunction-sections", "-fdata-sections"
    ]
    for first in [0:toCompile.size:8] do
      let mut jobs := #[]
      let batch := toCompile.extract first (min (first + 8) toCompile.size)
      for (cFile, cachedObj) in batch do
        if let some parent := cachedObj.parent then
          IO.FS.createDirAll parent
        let tmpObj := cachedObj.addExtension s!"{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
        let job ← IO.asTask (prio := .dedicated) do
          try
            runCcBounded (baseFlags ++ #["-c", cFile.toString, "-o", tmpObj.toString]) ccTimeoutSec
            IO.FS.rename tmpObj cachedObj
          finally
            if ← tmpObj.pathExists then IO.FS.removeFile tmpObj
        jobs := jobs.push (cachedObj.toString, job)
      for (objPath, job) in jobs do
        IO.ofExcept (← IO.wait job)
        acc := acc.push objPath
  if acc.isEmpty then return none
  let res ← IO.Process.output { cmd := "ar", args := #["rcs", outArchive.toString] ++ acc }
  unless res.exitCode == 0 do
    throw (IO.userError s!"NATIVE_BUILD_ERROR: ar ({res.exitCode})\n{res.stderr}{res.stdout}")
  return some outArchive.toString

private def packageSearchPaths (lib : System.FilePath) : IO (List System.FilePath) := do
  let pkgsDir := lib / ".." / ".." / ".." / "packages"
  if !(← pkgsDir.pathExists) then return []
  let mut out : List System.FilePath := []
  for entry in ← pkgsDir.readDir do
    let leanDir := entry.path / ".lake" / "build" / "lib" / "lean"
    if ← leanDir.pathExists then
      out := leanDir :: out
  return out

private def start (lib : System.FilePath) : IO Resident := do
  initKernelLimits 64 3072
  let elabOpts ← readElabOptions
  let cacheCfg ← loadCacheConfigIO
  let evictPolicy ← loadEvictPolicyIO
  let customEvict? ← customEvictStrategyRef.get
  let evictStrat ← match resolveEvictStrategy customEvict? evictPolicy with
    | .ok st   => pure st
    | .error e => throw (IO.userError s!"[lojita-lean4d] FATAL: {e}")
  let diskMaxBytes ← loadDiskL2MaxBytesIO
  let extraPreloads ← extraBootAmbientsIO
  let bootImps := slimBaseImports ++ extraPreloads.map ({ module := · })
  let lib ← IO.FS.realPath lib
  let pkgPaths ← packageSearchPaths lib
  let (state, base, initAmbEnvs) ← withImportLock <| withImporting do
    searchPathRef.set (lib :: pkgPaths ++ (← getBuiltinSearchPath toolchainRoot))
    unsafe enableInitializersExecution
    let (_, state) ← (importModulesCore bootImps).run
    let mut ambMap : Std.HashMap (Array Name) Environment := {}
    if !extraPreloads.isEmpty then
      let fullEnv ← finalizeImport state bootImps elabOpts (trustLevel := 0)
        (leakEnv := false) (loadExts := true)
      ambMap := ambMap.insert extraPreloads fullEnv
      -- Pre-warm each individual preloaded root (e.g. #[`Mathlib], #[`Lean]) for <1 ms hits
      if extraPreloads.size > 1 then
        for m in extraPreloads do
          let imps1 := slimBaseImports.push { module := m }
          let sliced1 := sliceImportState state imps1
          let env1 ← finalizeImport sliced1 imps1 elabOpts (trustLevel := 0)
            (leakEnv := false) (loadExts := true)
          ambMap := ambMap.insert #[m] env1
    let slimState := sliceImportState state slimBaseImports
    let env ← finalizeImport slimState slimBaseImports elabOpts (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
    return (state, env, ambMap)
  let extCount ← getEnvExtensionCount
  let r : Resident := {
    lib, imports := state, base, extCount, cacheCfg, evictPolicy, evictStrat, diskMaxBytes
    modules      := CaStore.empty
    ambientEnvs  := initAmbEnvs
    parents      := {}
    compiledMods := {}
    irMods       := {}
    diskRegions  := {}
    stats        := {}
  }
  session.set (some r)
  return r

/-- Nix-style DAG-aware RSS cache GC: if resident RSS exceeds `cacheCfg.highWaterMiB`,
    peels ONLY certified `EvictCandidate`s via pluggable `evictPolicy` (`applyEvictStrategy`)
    down to `evictTargetPct`, never evicting an upstream dependency of any live cached module
    and NEVER touching L2 disk artifacts, pruning satellites in lockstep. -/
private def evictCacheIfOverWater : IO Unit := do
  if let some r ← session.get then
    let highWaterKB := r.cacheCfg.highWaterMiB * 1024
    let rssKB ← readProcessRssKB
    if rssKB > highWaterKB then
      let target := max 1 ((r.modules.size * r.cacheCfg.evictTargetPct) / 100)
      let (mods', evicted) := gcToTargetWithStrategy r.evictStrat r.modules target
      let r' := pruneSatellites { r with modules := mods' } evicted
      let r'' :=
        if evicted.isEmpty && r'.parents.size > 32 then
          { r' with parents := {} }
        else
          r'
      session.set (some r'')

private def resident : IO Resident := do
  if let some r ← session.get then return r
  start ".lake/build/lib/lean"

private def ioChecked {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a    => pure a
  | .error e => throw (IO.userError e)

private def ioPurityChecked {α : Type} (modName : String) (x : Except String α) : IO α :=
  match x with
  | .ok a    => pure a
  | .error e =>
    throw (IO.userError (toString ({
      kind   := .purityRejected
      stage  := "axiom_audit"
      decl   := modName
      detail := e : KernelFault
    })))

private def coreCtx (env : Environment) (opts : Options := safeElabOptions) : Core.Context := {
  fileName      := env.mainModule.toString
  fileMap       := default
  options       := opts
  maxHeartbeats := Core.getMaxHeartbeats opts
  maxRecDepth   := maxRecDepth.get opts
}

private def importedImages (deps : Array Snapshot) : Array (Name × ModuleData) :=
  dedupImages (deps.flatMap (·.images))

private def extraAmbientOf (base : Environment) (imports : List ImportSpec)
    (deps : Array Snapshot) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  for d in deps do
    for n in d.extraAmbient do
      unless seen.contains n do
        seen := seen.insert n
        out := out.push n
  for imp in imports do
    let n := imp.imod.toLeanName
    if isAmbientName n && (base.getModuleIdx? n).isNone && !seen.contains n then
      seen := seen.insert n
      out := out.push n
  return out.qsort Name.quickLt

private def syncResidentExtensions : IO Resident := do
  let r ← resident
  let cur ← getEnvExtensionCount
  if cur == r.extCount then
    return r
  let elabOpts ← readElabOptions
  let newBase ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let slimState := sliceImportState r.imports slimBaseImports
    finalizeImport slimState slimBaseImports elabOpts (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
  let cur2 ← getEnvExtensionCount
  let r' : Resident := {
    r with
    base         := newBase
    extCount     := cur2
    ambientEnvs  := {}
    parents      := {}
    modules      := CaStore.empty
    compiledMods := {}
    irMods       := {}
  }
  session.set (some r')
  return r'

private def ensureAmbientLoaded (mods : Array Name) : IO Resident := do
  let r ← syncResidentExtensions
  let missing := mods.filter fun n => !importStateContains r.imports n
  if missing.isEmpty then return r
  for n in missing do
    try
      discard (findOLean n)
    catch _ =>
      throw (IO.userError s!"UNKNOWN_IMPORT: {n}")
  let newState ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let imp := missing.map ({ module := · })
    Prod.snd <$> (importModulesCore imp).run r.imports
  let r' : Resident := { r with imports := newState }
  session.set (some r')
  syncResidentExtensions

private def ambientBaseEnv (extraAmbient : Array Name) : IO Environment := do
  let r ← syncResidentExtensions
  if extraAmbient.isEmpty then return r.base
  if let some env := r.ambientEnvs[extraAmbient]? then
    return env
  let r ← ensureAmbientLoaded extraAmbient
  let elabOpts ← readElabOptions
  let imports := slimBaseImports ++ extraAmbient.map ({ module := · })
  let env ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let sliced := sliceImportState r.imports imports
    finalizeImport sliced imports elabOpts (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
  let rSynced ← syncResidentExtensions
  let amb' :=
    if rSynced.ambientEnvs.size >= 32 then ({} : Std.HashMap (Array Name) Environment).insert extraAmbient env
    else rSynced.ambientEnvs.insert extraAmbient env
  session.set <| some { rSynced with ambientEnvs := amb' }
  return env

private def installGrammarResolver : IO Unit :=
  setAmbientGrammarResolver fun ambImports => do
    try
      driverLock.atomically do
        let r ← resident
        let sorted := (ambImports.filter fun n => (r.base.getModuleIdx? n).isNone).qsort Name.quickLt
        let mut dedup : Array Name := #[]
        for n in sorted do
          if dedup.back? != some n then
            dedup := dedup.push n
        let env ← ambientBaseEnv dedup
        return some env
    catch _ =>
      return none

def preload (lib : System.FilePath := ".lake/build/lib/lean") : IO Unit :=
  driverLock.atomically do
    initKernelLimits 64 3072
    if let some r ← session.get then
      unless (← IO.FS.realPath lib) == r.lib do
        throw (IO.userError "resident library path changed")
    else
      discard <| start lib
    installGrammarResolver

def close : IO Unit := driverLock.atomically do
  session.set none

private def parentEnv (extraAmbient : Array Name) (deps : Array Snapshot) : IO Environment := do
  if deps.isEmpty then return ← ambientBaseEnv extraAmbient
  let r ← syncResidentExtensions
  let depHashes := deps.map (·.contentHash)
  let key := (extraAmbient, depHashes)
  if let some env := r.parents[key]? then
    return env
  let r ← ensureAmbientLoaded extraAmbient
  let elabOpts ← readElabOptions
  let baseRoots := slimBaseImports ++ extraAmbient.map ({ module := · })
  let imports := baseRoots ++ deps.map (fun d => { module := d.mod.modName.toLeanName })
  let env ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let sliced := sliceImportState r.imports baseRoots
    importResidentImages sliced (importedImages deps) imports elabOpts
  let rLatest ← resident
  let parents' :=
    if rLatest.parents.size >= max 64 rLatest.cacheCfg.maxEntries then
      ({} : Std.HashMap (Array Name × Array String) Environment).insert key env
    else
      rLatest.parents.insert key env
  session.set <| some { rLatest with parents := parents' }
  return env

private def contextClosure (base : Environment) (imports : List ImportSpec)
    (deps : Array Snapshot) : Except String NameSet := do
  let mut names := deps.foldl (fun acc d => acc ++ d.contextModules) ({} : NameSet)
  let mut todo := imports.filterMap fun i =>
    let n := i.imod.toLeanName
    if isAmbientName n then some n else none
  repeat
    let n :: rest := todo | break
    todo := rest
    if n.getRoot == `Init || names.contains n then continue
    let some idx := base.getModuleIdx? n | throw s!"UNKNOWN_IMPORT: {n}"
    names := names.insert n
    todo := (base.header.moduleData[idx.toNat]!.imports.map (·.module)).toList ++ todo
  return names

private def verifyContextImports (env : Environment) (baseEnv : Environment)
    (constants : Array Name) (contextModules : NameSet) : Except String Unit := do
  let inherited := baseEnv.checked.get.constants
  for n in constants do
    if inherited.contains n then continue
    let some info := env.find? n | continue
    for used in info.getUsedConstantsAsSet do
      if let some origin := moduleOf? env used then
        if isAmbientName origin && !contextModules.contains origin then
          throw s!"UNDECLARED_IMPORT: {origin} used by {n}"

private def explicitAxioms (m : LeanMod) (cmds : Array Syntax) : NameSet := Id.run do
  let mut names := {}
  for cmd in cmds do
    let members := if cmd.isOfKind ``Parser.Command.mutual then cmd[1].getArgs else #[cmd]
    for member in members do
      if member.isOfKind ``Parser.Command.declaration && member[1].isOfKind ``Parser.Command.axiom then
        names := names.insert (m.modName.toLeanName ++ member[1][1][0].getId)
  return names

private def tryLoadSnapshotFromDiskL2 (r : Resident) (m : LeanMod) (deps : Array Snapshot)
    (contentHash : String) (depHashes : Array String) : IO (Option Snapshot) := do
  if !r.cacheCfg.enableDiskL2 || r.cacheCfg.diskStoreDir.isEmpty then
    return none
  let diskDir := System.FilePath.mk r.cacheCfg.diskStoreDir
  let slotName := m.modName.dotName
  let regionKey := "e:" ++ contentHash
  let canMap := r.diskRegions.contains regionKey || r.diskRegions.size < r.cacheCfg.maxMappedRegions
  if !canMap then
    return none
  let loaded? ← match r.diskRegions[regionKey]? with
    | some (mdCached, _) =>
      -- Metadata still verified from disk to guarantee toolchain/deps match
      let metaPath := diskDir / "meta" / s!"{contentHash}.meta"
      if !(← metaPath.pathExists) then pure none
      else
        let txt ← IO.FS.readFile metaPath
        match parseDiskMeta txt with
        | some dm =>
          if dm.key == contentHash && dm.toolchain == toolchainRoot.toString &&
             dm.slotName == slotName && dm.deps == depHashes.toList then
            pure (some (dm, mdCached, none))
          else pure none
        | none => pure none
    | none =>
      match ← loadElabFromDisk diskDir toolchainRoot.toString contentHash slotName depHashes.toList with
      | some (dm, md, reg) => pure (some (dm, md, some reg))
      | none => pure none
  let some (dm, md, newReg?) := loaded? | return none
  let extraAmbient := decodeNameArray dm.extraAmbient
  let _ ← ensureAmbientLoaded extraAmbient
  let r2 ← resident
  let modLeanName := m.modName.toLeanName
  let images := (importedImages deps).push (modLeanName, md)
  -- Zero-cost lazy placeholder env: intermediate deps only supply `images` to downstream `parentEnv`;
  -- full `Environment` is materialized on-demand via `ensureSnapshotEnv` only when needed (`evalFast`/`entryOwner`).
  let env := r2.base.setMainModule modLeanName
  let id ← nextSnapshotId.modifyGet fun i => (i, i + 1)
  let snap : Snapshot := {
    id, contentHash, mod := m, env
    axioms         := decodeNameSet dm.axioms
    declaredAxioms := decodeNameSet dm.declaredAxioms
    constants      := decodeNameArray dm.constants
    contextModules := decodeNameSet dm.contextModules
    extraAmbient
    images
    fromDiskL2     := true
  }
  let r3 ← resident
  let diskRegions' := match newReg? with
    | some reg => r3.diskRegions.insert regionKey (md, reg)
    | none     => r3.diskRegions
  let caEntry : CaEntry Snapshot := {
    key := contentHash, slotName, deps := depHashes.toList, sizeWeight := snapshotWeight snap, val := snap
  }
  let (mods', evicted) := putWithStrategy r3.evictStrat r3.modules caEntry
    r3.cacheCfg.maxEntries r3.cacheCfg.maxDeadDraftsPerSlot
  let r4 := pruneSatellites { r3 with modules := mods', diskRegions := diskRegions' } evicted
  session.set (some { r4 with stats := { r4.stats with l2DiskHits := r4.stats.l2DiskHits + 1 } })
  return some snap

private def elaborate (m : LeanMod) (deps : Array Snapshot) : IO Snapshot := do
  let r ← syncResidentExtensions
  let src := renderLeanMod m
  let depHashes := deps.map (·.contentHash)
  let depHashStr := String.intercalate "," depHashes.toList
  let contentHash := sha256HexStr s!"LOJITA_MOD_V2|{toolchainRoot}|{src}|{depHashStr}"
  -- L1: Nix content-addressed RAM DAG cache (touches transitive deps AFTER leaf!)
  let (hit?, mods') := r.modules.getAndTouch contentHash
  if let some entry := hit? then
    session.set (some { r with modules := mods', stats := { r.stats with l1Hits := r.stats.l1Hits + 1 } })
    return entry.val
  -- L2: Shared cross-worker Nix content-addressed disk store (survives OOM restarts & worker hops)
  if let some diskSnap ← tryLoadSnapshotFromDiskL2 r m deps contentHash depHashes then
    return diskSnap
  -- L1 & L2 Miss: Elaborate, typecheck, audit axioms, persist to L2, commit to L1 DAG store
  let r ← syncResidentExtensions
  let extraAmbient := extraAmbientOf r.base m.imports deps
  let ambBase ← ambientBaseEnv extraAmbient
  let (parsed, cmds) ← ioChecked ((readEnvelopeWithEnv ambBase src).mapError toString)
  unless parsed.modName == m.modName && parsed.imports.map (·.imod) == m.imports.map (·.imod) do
    throw (IO.userError "namespaceEnvelope: inconsistent module metadata")
  let ctxMods ← ioChecked (contextClosure ambBase parsed.imports deps)
  let base ← parentEnv extraAmbient deps
  let explicit := explicitAxioms parsed cmds
  let staged := deps.any (fun d => d.axioms.any (!trustedBaseAxioms.contains ·)) || !explicit.isEmpty
  let elabRes ← elabCommandsGuarded (base.setMainModule parsed.modName.toLeanName) src cmds staged
  let env := elabRes.env
  let modStr := parsed.modName.dotName
  recordStageProgress "axiom_audit" modStr 0
  let constants := env.checked.get.constants.foldStage2 (fun a n _ => a.push n) #[]
  let r ← resident
  let (axs, preludeAudit) ← ioPurityChecked modStr (auditRoots env constants (some ambBase) r.preludeAudit)
  if staged then
    for n in constants do
      if isNoncomputable env n && (env.find? n).any (· matches .defnInfo _) then
        let (footprint, _) ← ioPurityChecked modStr (auditRoots env #[n] none preludeAudit)
        let pending ← (do
          for ax in footprint do
            unless trustedBaseAxioms.contains ax || (← Meta.isProp (← getConstInfo ax).type) do
              return true
          return false : MetaM Bool).run' |>.toIO' (coreCtx env) { env }
        unless pending do
          throw (IO.userError (toString ({
            kind   := .purityRejected
            stage  := "axiom_audit"
            decl   := n.toString
            detail := s!"NONCOMPUTABLE_VIOLATION: {n}" : KernelFault
          })))
  let declared := constants.foldl (init := ({} : NameSet)) fun acc n =>
    if explicit.contains (privateToUserName n) && (env.find? n).any (· matches .axiomInfo _)
      then acc.insert n else acc
  ioPurityChecked modStr (verifyContextImports env base constants ctxMods)
  let r ← resident
  let modData ← mkModuleData env
  let images := (importedImages deps).push (env.mainModule, modData)
  let id ← nextSnapshotId.modifyGet fun i => (i, i + 1)
  let snap : Snapshot := {
    id, contentHash, mod := parsed, env, axioms := axs, declaredAxioms := declared
    constants, contextModules := ctxMods, extraAmbient, images, fromDiskL2 := false
  }
  -- Persist verified pure artifact into shared L2 Nix disk store (never cache staged axiom stubs)
  if !staged && r.cacheCfg.enableDiskL2 && !r.cacheCfg.diskStoreDir.isEmpty then
    let dm : DiskMeta := {
      key            := contentHash
      slotName       := modStr
      deps           := depHashes.toList
      toolchain      := toolchainRoot.toString
      axioms         := encodeNameSet axs
      declaredAxioms := encodeNameSet declared
      constants      := encodeNameArray constants
      contextModules := encodeNameSet ctxMods
      extraAmbient   := encodeNameArray extraAmbient
    }
    saveElabToDisk (System.FilePath.mk r.cacheCfg.diskStoreDir) dm modData r.diskMaxBytes
  let caEntry : CaEntry Snapshot := {
    key := contentHash, slotName := modStr, deps := depHashes.toList, sizeWeight := snapshotWeight snap, val := snap
  }
  let (mods', evicted) := putWithStrategy r.evictStrat r.modules caEntry
    r.cacheCfg.maxEntries r.cacheCfg.maxDeadDraftsPerSlot
  let r' := pruneSatellites { r with preludeAudit, modules := mods' } evicted
  session.set (some { r' with stats := { r'.stats with misses := r'.stats.misses + 1 } })
  return snap

private abbrev Bundle := NameMap Snapshot

private partial def visit (mods : NameMap LeanMod) (path : NameSet) (n : Name) :
    StateT (Bundle × Array Snapshot) IO Snapshot := do
  if let some s := (← get).1.find? n then return s
  if path.contains n then throw (IO.userError s!"IMPORT_CYCLE: {n}")
  let some m := mods.find? n | throw (IO.userError s!"UNKNOWN_IMPORT: {n}")
  let mut deps := #[]
  for i in m.imports do
    unless isAmbientName i.imod.toLeanName do
      deps := deps.push (← visit mods (path.insert n) i.imod.toLeanName)
  let snap ← elaborate m deps
  modify fun (b, topo) => (b.insert n snap, topo.push snap)
  return snap

private def preloadBatchAmbient (mods : List LeanMod) : IO Unit := do
  let r ← syncResidentExtensions
  let mut seen : NameSet := {}
  let mut extra : Array Name := #[]
  for m in mods do
    for imp in m.imports do
      let n := imp.imod.toLeanName
      if isAmbientName n && (r.base.getModuleIdx? n).isNone && !seen.contains n then
        seen := seen.insert n
        extra := extra.push n
  let sortedExtra := extra.qsort Name.quickLt
  if !sortedExtra.isEmpty then
    discard <| ambientBaseEnv sortedExtra

private def checkBundleOrdered (mods : List LeanMod) (staged : List QName) :
    IO (Bundle × Array Snapshot) := do
  preloadBatchAmbient mods
  let mut source := {}
  for m in mods do
    let n := m.modName.toLeanName
    if source.contains n then throw (IO.userError s!"DUPLICATE_MODULE: {n}")
    source := source.insert n m
  let (_, (snaps, topo)) ← (mods.forM fun m =>
    discard (visit source {} m.modName.toLeanName)).run ({}, #[])
  let allowed := staged.foldl
    (fun acc q => acc ++ ((snaps.find? q.toLeanName).map (·.declaredAxioms)).getD {})
    ({} : NameSet)
  for (_, s) in snaps do
    ioPurityChecked s.mod.modName.dotName (auditAxioms s.axioms allowed)
  return (snaps, topo)

private def checkBundle (mods : List LeanMod) (staged : List QName) : IO Bundle :=
  Prod.fst <$> checkBundleOrdered mods staged

private def checked (deps children : List LeanMod) (m : LeanMod) (spec : Bool) : IO Snapshot := do
  let mods := deps ++ children ++ [m]
  let snaps ← checkBundle mods ((if spec then mods else children).map (·.modName))
  unless spec do
    for d in deps do
      if let some snap := snaps.find? d.modName.toLeanName then
        ioPurityChecked d.modName.dotName (auditAxioms snap.axioms {})
  let some s := snaps.find? m.modName.toLeanName
    | throw (IO.userError "missing main module")
  return s

def checkClosedModule (deps : List LeanMod) (main : LeanMod) : IO Snapshot :=
  driverLock.atomically do
    try
      evictCacheIfOverWater
      let snap ← checked deps [] main false
      evictCacheIfOverWater
      return snap
    finally
      clearStageProgress

abbrev checkModule := checkClosedModule

private def tryLoadIrFromDiskL2 (rCur : Resident) (key : ContentKey) :
    IO (Option (ModuleData × Resident)) := do
  if !rCur.cacheCfg.enableDiskL2 || rCur.cacheCfg.diskStoreDir.isEmpty then
    return none
  let regionKey := "i:" ++ key
  if let some (mdCached, _) := rCur.diskRegions[regionKey]? then
    return some (mdCached, rCur)
  if rCur.diskRegions.size >= rCur.cacheCfg.maxMappedRegions then
    return none
  let diskDir := System.FilePath.mk rCur.cacheCfg.diskStoreDir
  match ← loadIrFromDisk diskDir key with
  | none => return none
  | some (md, reg) =>
    let rNext := {
      rCur with
      diskRegions := rCur.diskRegions.insert regionKey (md, reg)
      irMods      := rCur.irMods.insert key md
    }
    return some (md, rNext)

/-- Materialize a complete IR-compiled `Environment` for `main` and all its transitive user
    dependencies (`topoSnaps`), reusing L1 RAM `irMods`/`compiledMods` and L2 Nix disk IR store
    so repeated evaluations & cross-worker calls never re-run LCNF unnecessarily. -/
private def materializeIrEnvForEval (topoSnaps : Array Snapshot) (mainName : Name) :
    IO Environment := do
  let cgOpts ← readCodeGenOptions
  let mut rCur ← resident
  let mut irImages : NameMap (Array (Name × ModuleData)) := {}
  let mut mainCompiledEnv? : Option Environment := none
  for snap in topoSnaps do
    let modName := snap.env.mainModule
    let isMain := modName == mainName
    let userDeps := snap.mod.imports.filterMap fun imp =>
      if isAmbientName imp.imod.toLeanName then none
      else some imp.imod.toLeanName
    let upImgs := dedupImages (userDeps.toArray.flatMap fun dn => (irImages.find? dn).getD #[])
    let l1Md? : Option ModuleData :=
      rCur.irMods[snap.contentHash]? <|> (rCur.compiledMods[snap.contentHash]?.map (·.md))
    let cachedMd? ← match l1Md? with
      | some md => pure (some md)
      | none =>
        match ← tryLoadIrFromDiskL2 rCur snap.contentHash with
        | some (md, rNext) =>
          rCur := rNext
          pure (some md)
        | none => pure none
    match cachedMd? with
    | some md =>
      let allImgs := dedupImages (upImgs.push (modName, md))
      irImages := irImages.insert modName allImgs
      if isMain then
        let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
        let imports := baseRoots ++ #[{ module := modName }]
        let env0 ← withImportLock <| withImporting do
          unsafe enableInitializersExecution
          let sliced := sliceImportState rCur.imports baseRoots
          importResidentImages sliced allImgs imports cgOpts
        mainCompiledEnv? := some (env0.setMainModule modName)
    | none =>
      let envForIr ← if userDeps.isEmpty && !snap.fromDiskL2 then
          materializeIrOnly snap.env
        else do
          let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
          let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
          let base ← withImportLock <| withImporting do
            unsafe enableInitializersExecution
            let sliced := sliceImportState rCur.imports baseRoots
            importResidentImages sliced upImgs imports cgOpts
          let src := renderLeanMod snap.mod
          let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
          let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false (some cgOpts)
          pure elabRes.env
      let md ← mkModuleData envForIr
      if rCur.cacheCfg.enableDiskL2 && !rCur.cacheCfg.diskStoreDir.isEmpty then
        saveIrToDisk (System.FilePath.mk rCur.cacheCfg.diskStoreDir) snap.contentHash md rCur.diskMaxBytes
      rCur := { rCur with irMods := rCur.irMods.insert snap.contentHash md }
      let allImgs := dedupImages (upImgs.push (modName, md))
      irImages := irImages.insert modName allImgs
      if isMain then
        mainCompiledEnv? := some envForIr
  session.set (some rCur)
  let some compiledEnv := mainCompiledEnv?
    | throw (IO.userError s!"EVAL_FAST_INTERNAL: missing compiled environment for {mainName}")
  return compiledEnv

private def ensureSnapshotEnv (snap : Snapshot) : IO Environment := do
  if !snap.fromDiskL2 then
    return snap.env
  let r ← ensureAmbientLoaded snap.extraAmbient
  let elabOpts ← readElabOptions
  let modLeanName := snap.mod.modName.toLeanName
  let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
  let imports := baseRoots ++ #[{ module := modLeanName }]
  let env0 ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let sliced := sliceImportState r.imports baseRoots
    importResidentImages sliced snap.images imports elabOpts
  return env0.setMainModule modLeanName

def evalFastDecl (deps : List LeanMod) (main : LeanMod) (decl : QName) :
    IO (String × String) := driverLock.atomically do
  try
    evictCacheIfOverWater
    let mods := deps ++ [main]
    let (snaps, topoSnaps) ← checkBundleOrdered mods []
    for d in deps do
      if let some snap := snaps.find? d.modName.toLeanName then
        ioPurityChecked d.modName.dotName (auditAxioms snap.axioms {})
    let some snap := snaps.find? main.modName.toLeanName
      | throw (IO.userError "missing main module")
    let snapEnv ← ensureSnapshotEnv snap
    let n := decl.toLeanName
    let some info := snapEnv.checked.get.find? n
      | throw (IO.userError s!"EVAL_FAST_DECL_MISSING: {decl}")
    unless info.levelParams.isEmpty do
      throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} must be universe-monomorphic")
    let some val := info.value?
      | throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} has no defining body")
    -- Channel A1: Zero-compile pure heap ground evaluator (< 1 ms)
    recordStageProgress "eval_ground" decl.dotName 0
    if let some g := evalGround? snapEnv val then
      return ("ground", g.prettyShort)
    -- Channel A2: Full-type bounded IR bytecode evaluator
    let compiledEnv ← materializeIrEnvForEval topoSnaps main.modName.toLeanName
    let res ← evalClosedExprBounded compiledEnv n
    evictCacheIfOverWater
    match res with
    | .ok v    => return ("bytecode", v)
    | .error e => throw (IO.userError (toString e))
  finally
    clearStageProgress

private def entryOwner (bundle : Bundle) (entry : QName) : IO Snapshot := do
  let n := entry.toLeanName
  let some (_, owner) := bundle.toList.find? (fun (_, s) => s.constants.contains n)
    | throw (IO.userError s!"ENTRY_MISSING: {entry}")
  let ownerEnv ← ensureSnapshotEnv owner
  (checkEntryType owner n).run' |>.toIO' (coreCtx ownerEnv) { env := ownerEnv }
  return owner

private structure PendingObjBuild where
  idx         : Nat
  contentHash : String
  md          : ModuleData
  cPath       : System.FilePath

private structure ExeBuildPlan where
  topoNames      : Array Name
  cachedObjs     : Array (Option (String × String))
  toBuild        : Array PendingObjBuild
  mainC          : System.FilePath
  neededMods     : Array Name
  canSlimLink    : Bool
  rLib           : System.FilePath
  lib            : System.FilePath
  objCacheDir    : System.FilePath
  posixNativeObj : System.FilePath
  worldRunnerObj : System.FilePath
  extCountBefore : Nat × Nat

def compileVerifiedExeWithReport (deps : List LeanMod) (entry : QName)
    (outBin : System.FilePath) (ccTimeoutSec? : Option Nat := none) :
    IO (Array (Name × String)) := do
  let ccTimeoutSec ← match ccTimeoutSec? with
    | some t => pure t
    | none   => readEnvNat "LOJITA_CC_TIMEOUT_SEC" 60 5
  let cgOpts ← readCodeGenOptions
  try
    IO.FS.withTempDir fun dir => do
      -- Phase A: Lean elaboration + LCNF/IR + emitC under `driverLock` (releases lock before `cc` / link!)
      let plan : ExeBuildPlan ← driverLock.atomically do
        let r0 ← resident
        if !r0.worldRunnerReady then
          let rPre ← ensureAmbientLoaded #[`Lojita.Runtime.WorldRunner]
          let wrRoots := slimBaseImports.push { module := `Lojita.Runtime.WorldRunner }
          let _ ← withImportLock <| withImporting do
            unsafe enableInitializersExecution
            let sliced := sliceImportState rPre.imports wrRoots
            finalizeImport sliced wrRoots (← readElabOptions) (trustLevel := 0) (leakEnv := false) (loadExts := true)
          let rSynced ← syncResidentExtensions
          session.set (some { rSynced with worldRunnerReady := true })
        let (bundle, topoSnaps) ← checkBundleOrdered deps []
        let owner ← entryOwner bundle entry
        let r ← resident
        let lib := r.lib / ".."
        let objCacheDir :=
          if r.cacheCfg.enableDiskL2 && !r.cacheCfg.diskStoreDir.isEmpty then
            System.FilePath.mk r.cacheCfg.diskStoreDir / "obj"
          else
            r.lib / ".." / ".." / "obj-cache"
        IO.FS.createDirAll objCacheDir

        let mut rCur := r
        let mut cachedObjs : Array (Option (String × String)) := #[]
        let mut toBuild : Array PendingObjBuild := #[]
        let mut compiledImages : NameMap (Array (Name × ModuleData)) := {}
        let mut userModNames : NameSet := {}
        for (snap, idx) in topoSnaps.zipIdx do
          let modName := snap.env.mainModule
          userModNames := userModNames.insert modName
          let userDeps := snap.mod.imports.filterMap fun imp =>
            if isAmbientName imp.imod.toLeanName then none
            else some imp.imod.toLeanName
          let upImgs := dedupImages (userDeps.toArray.flatMap fun dn => (compiledImages.find? dn).getD #[])
          let hitEntry? := rCur.compiledMods[snap.contentHash]?
          let hit? ← match hitEntry? with
            | some e =>
              if ← e.objPath.pathExists then pure (some e) else pure none
            | none => pure none
          match hit? with
          | some e =>
            let allImgs := dedupImages (upImgs.push (modName, e.md))
            compiledImages := compiledImages.insert modName allImgs
            cachedObjs := cachedObjs.push (some (e.objPath.toString, e.optTag))
          | none =>
            let persistObj := objCacheDir / s!"mod-{snap.contentHash}.o"
            let diskHit ← persistObj.pathExists
            if diskHit then
              let cachedIrMd? ← match rCur.irMods[snap.contentHash]? with
                | some md => pure (some md)
                | none =>
                  match ← tryLoadIrFromDiskL2 rCur snap.contentHash with
                  | some (md, rNext) =>
                    rCur := rNext
                    pure (some md)
                  | none => pure none
              let md ← match cachedIrMd? with
                | some md => pure md
                | none =>
                  let envForC ← if userDeps.isEmpty && !snap.fromDiskL2 then do
                      materializeIrOnly snap.env
                    else do
                      let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
                      let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
                      let base ← withImportLock <| withImporting do
                        unsafe enableInitializersExecution
                        let sliced := sliceImportState rCur.imports baseRoots
                        importResidentImages sliced upImgs imports cgOpts
                      let src := renderLeanMod snap.mod
                      let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
                      let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false (some cgOpts)
                      pure elabRes.env
                  let md' ← mkModuleData envForC
                  if rCur.cacheCfg.enableDiskL2 && !rCur.cacheCfg.diskStoreDir.isEmpty then
                    saveIrToDisk (System.FilePath.mk rCur.cacheCfg.diskStoreDir) snap.contentHash md' rCur.diskMaxBytes
                  pure md'
              let allImgs := dedupImages (upImgs.push (modName, md))
              compiledImages := compiledImages.insert modName allImgs
              rCur := { rCur with compiledMods := rCur.compiledMods.insert snap.contentHash {
                md, objPath := persistObj, optTag := "cached"
              } }
              cachedObjs := cachedObjs.push (some (persistObj.toString, "cached"))
            else
              let cPath := dir / s!"module-{idx}.c"
              let envForC ← if userDeps.isEmpty && !snap.fromDiskL2 then do
                  let (compiledEnv, _, _) ← materializeAndEmitC snap.env cPath
                  pure compiledEnv
                else do
                  let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
                  let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
                  let base ← withImportLock <| withImporting do
                    unsafe enableInitializersExecution
                    let sliced := sliceImportState rCur.imports baseRoots
                    importResidentImages sliced upImgs imports cgOpts
                  let src := renderLeanMod snap.mod
                  let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
                  let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false (some cgOpts)
                  recordStageProgress "lcnf" modName.toString 0
                  let cSrc ← (Compiler.LCNF.emitC modName).toIO' (coreCtx elabRes.env cgOpts) { env := elabRes.env }
                  IO.FS.writeFile cPath cSrc
                  pure elabRes.env
              let md ← mkModuleData envForC
              if rCur.cacheCfg.enableDiskL2 && !rCur.cacheCfg.diskStoreDir.isEmpty then
                saveIrToDisk (System.FilePath.mk rCur.cacheCfg.diskStoreDir) snap.contentHash md rCur.diskMaxBytes
              let allImgs := dedupImages (upImgs.push (modName, md))
              compiledImages := compiledImages.insert modName allImgs
              cachedObjs := cachedObjs.push none
              toBuild := toBuild.push { idx, contentHash := snap.contentHash, md, cPath }

        let ownerName := owner.env.mainModule
        let ownerImgs := (compiledImages.find? ownerName).getD owner.images
        let wrapperBaseRoots := slimBaseImports ++ owner.extraAmbient.map ({ module := · }) ++
          #[{ module := `Lojita.Runtime.WorldRunner }]
        let wrapperImports := slimBaseImports ++ owner.extraAmbient.map ({ module := · }) ++
          #[{ module := ownerName }, { module := `Lojita.Runtime.WorldRunner }]
        let mainBase ← withImportLock <| withImporting do
          unsafe enableInitializersExecution
          let sliced := sliceImportState rCur.imports wrapperBaseRoots
          importResidentImages sliced ownerImgs wrapperImports cgOpts
        let wrapper := s!"def main (args : List String) : IO UInt32 := Lojita.Runtime.WorldRunner.processMain {entry} args"
        let cmd ← ioChecked (Parser.runParserCategory mainBase `command wrapper)
        let mainRes ← elabCommandsGuarded (mainBase.setMainModule `Main) wrapper #[cmd] false (some cgOpts)
        let mainC := dir / "main.c"
        recordStageProgress "lcnf" "Main" 0
        let mainCSrc ← (Compiler.LCNF.emitC `Main).toIO' (coreCtx mainRes.env cgOpts) { env := mainRes.env }
        IO.FS.writeFile mainC mainCSrc

        let neededMods := mainRes.env.header.modules.map (·.module)
        let usesLean := neededMods.any fun n => (`Lean).isPrefixOf n || (`Lake).isPrefixOf n
        let usesPkg := neededMods.any fun n =>
          let root := n.getRoot.toString
          !(["Init", "Std", "Lean", "Lake", "LojitaCtx", "Lojita"].contains root) &&
          !userModNames.contains n && n != `Main
        let runtimeIrDir := r.lib / ".." / ".." / "ir" / "Lojita" / "Runtime"
        let posixNativeObj := runtimeIrDir / "PosixNative.c.o.export"
        let worldRunnerObj := runtimeIrDir / "WorldRunner.c.o.export"
        let canSlimLink := !usesLean && !usesPkg &&
          (← posixNativeObj.pathExists) && (← worldRunnerObj.pathExists)

        session.set (some rCur)
        return {
          topoNames      := topoSnaps.map (·.env.mainModule)
          cachedObjs
          toBuild
          mainC
          neededMods
          canSlimLink
          rLib           := r.lib
          lib
          objCacheDir
          posixNativeObj
          worldRunnerObj
          extCountBefore := rCur.extCount
        }

      -- Phase B: External `cc -c` (8-core LPT pool) + `cc -static` link OUTSIDE `driverLock`!
      recordStageProgress "cc" entry.dotName 0
      let allNewSources := (plan.toBuild.map (·.cPath)).push plan.mainC
      let builtNew ← buildObjectsAdaptive allNewSources ccTimeoutSec
      let mainObjPath := builtNew.back!.1
      let mut finalModObjs : Array (String × String) := #[]
      let mut newEntries : Array (String × CompiledModEntry) := #[]
      let mut newIdx := 0
      for cached? in plan.cachedObjs do
        match cached? with
        | some p => finalModObjs := finalModObjs.push p
        | none =>
          let some pb := plan.toBuild[newIdx]?
            | throw (IO.userError "NATIVE_BUILD_ERROR: pending object index mismatch")
          let (tmpObj, optTag) := builtNew[newIdx]!
          newIdx := newIdx + 1
          let persistObj := plan.objCacheDir / s!"mod-{pb.contentHash}.o"
          if !(← persistObj.pathExists) then
            let tmpStage := persistObj.addExtension s!"{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
            try
              IO.FS.writeBinFile tmpStage (← IO.FS.readBinFile tmpObj)
              IO.FS.rename tmpStage persistObj
            finally
              if ← tmpStage.pathExists then IO.FS.removeFile tmpStage
          newEntries := newEntries.push (pb.contentHash, { md := pb.md, objPath := persistObj, optTag })
          finalModObjs := finalModObjs.push (persistObj.toString, optTag)

      let objPaths := (finalModObjs.map Prod.fst).push mainObjPath
      let report := plan.topoNames.zipIdx.map fun (mn, idx) =>
        (mn, (finalModObjs[idx]?.map Prod.snd).getD "-O2")

      recordStageProgress "link" entry.dotName 0
      let stage := outBin.addExtension s!"{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
      try
        if plan.canSlimLink then
          runCcBounded (#["-O2", "-static", "-Wl,--wrap=main"] ++ objPaths ++
            #[plan.posixNativeObj.toString, plan.worldRunnerObj.toString] ++ #[
            "-L", plan.lib.toString,
            "-L", (toolchainRoot / "lib/lean").toString,
            "-L", (toolchainRoot / "lib").toString,
            "-Wl,--start-group",
            "-llojita_LojitaCtx", "-lposix_host",
            "-lStd", "-lInit", "-lleanrt", "-lcadical",
            "-lc++", "-lc++abi", "-lunwind", "-lgmp", "-luv",
            "-lpthread", "-ldl", "-lrt", "-lm", "-lc",
            "-Wl,--end-group", "-Wl,--gc-sections",
            "-o", stage.toString
          ]) ccTimeoutSec
        else
          let pkgLibArgs ← match ← buildPkgDepsArchive plan.rLib plan.neededMods (dir / "libpkgdeps.a") ccTimeoutSec with
            | some a => pure #[a]
            | none   => pure #[]
          runCcBounded (#["-O2", "-static", "-Wl,--wrap=main"] ++ objPaths ++ #[
            "-L", plan.lib.toString,
            "-L", (toolchainRoot / "lib/lean").toString,
            "-L", (toolchainRoot / "lib").toString,
            "-Wl,--start-group",
            "-llojita_Lojita", "-llojita_LojitaCtx", "-lposix_host"
          ] ++ pkgLibArgs ++ #[
            "-lLake", "-lLean", "-lleancpp", "-lStd", "-lInit", "-lleanrt", "-lcadical",
            "-lc++", "-lc++abi", "-lunwind", "-lgmp", "-luv",
            "-lpthread", "-ldl", "-lrt", "-lm", "-lc",
            "-Wl,--end-group", "-Wl,--gc-sections",
            "-o", stage.toString
          ]) ccTimeoutSec
        IO.FS.rename stage outBin
      finally
        if ← stage.pathExists then IO.FS.removeFile stage

      -- Phase C: Brief cache commit under `driverLock`
      if !newEntries.isEmpty then
        driverLock.atomically do
          if let some rLatest ← session.get then
            if rLatest.extCount == plan.extCountBefore then
              let cmUpdated := newEntries.foldl (fun cm (h, e) => cm.insert h e) rLatest.compiledMods
              session.set (some { rLatest with compiledMods := cmUpdated })
          evictCacheIfOverWater
      return report
  finally
    clearStageProgress

def compileVerifiedExe (deps : List LeanMod) (entry : QName)
    (outBin : System.FilePath) : IO Unit :=
  discard <| compileVerifiedExeWithReport deps entry outBin

end LojitaDaemonNext.DriverNext
