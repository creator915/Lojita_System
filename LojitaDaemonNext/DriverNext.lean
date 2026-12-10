import LojitaCtx.Ambient
import Lojita.Kernel.ResidentImport
import Lojita.Kernel.AxiomGuard
import Lojita.Kernel.GroundEval
import LojitaDaemonNext.ExtCount
import LojitaDaemonNext.KernelLimitsNext
import LojitaDaemonNext.KernelGuardNext
import LojitaDaemonNext.SyntaxTriageNext
import LojitaDaemonNext.ElabGuardNext
import LojitaDaemonNext.CompileGuardNext

namespace LojitaDaemonNext.DriverNext
open Lean Elab Lojita.Kernel LojitaDaemonNext.Kernel

private structure ModuleKey where
  mod          : LeanMod
  dependencies : Array String
  deriving BEq, Hashable

/-- Bounded true-LRU cache with O(1) hit/touch via monotonic logical ticks.
    Keeps frequently reused foundational modules pinned while bounding resident memory. -/
private structure LruCache (α β : Type) [BEq α] [Hashable α] where
  capacity : Nat := 32
  tick     : Nat := 0
  entries  : Std.HashMap α (Nat × β) := {}

private def LruCache.empty {α β : Type} [BEq α] [Hashable α] (cap : Nat := 32) :
    LruCache α β :=
  { capacity := max 1 cap, tick := 0, entries := {} }

private def LruCache.get? {α β : Type} [BEq α] [Hashable α]
    (c : LruCache α β) (k : α) : Option β × LruCache α β :=
  match c.entries[k]? with
  | none => (none, c)
  | some (_, v) =>
    let t := c.tick + 1
    (some v, { c with tick := t, entries := c.entries.insert k (t, v) })

private def LruCache.insert {α β : Type} [BEq α] [Hashable α]
    (c : LruCache α β) (k : α) (v : β) : LruCache α β :=
  let t := c.tick + 1
  if c.entries.contains k || c.entries.size < c.capacity then
    { c with tick := t, entries := c.entries.insert k (t, v) }
  else
    let victim? := c.entries.fold (init := (none : Option (α × Nat))) fun acc ek (et, _) =>
      match acc with
      | none => some (ek, et)
      | some (_, bestT) => if et < bestT then some (ek, et) else acc
    let entries' := match victim? with
      | some (vk, _) => c.entries.erase vk
      | none => c.entries
    { c with tick := t, entries := entries'.insert k (t, v) }

private def LruCache.evictOldestHalf {α β : Type} [BEq α] [Hashable α]
    (c : LruCache α β) : LruCache α β :=
  if c.entries.size <= 2 then
    { c with entries := {} }
  else
    let pairs := c.entries.fold (init := (#[] : Array (Nat × α × β))) fun acc k (t, v) =>
      acc.push (t, k, v)
    let sorted := pairs.qsort fun a b => a.1 > b.1
    let keepN := sorted.size / 2
    let kept := (sorted.extract 0 keepN).foldl (init := ({} : Std.HashMap α (Nat × β))) fun m (t, k, v) =>
      m.insert k (t, v)
    { c with entries := kept }

private structure CompiledModEntry where
  md      : ModuleData
  objPath : System.FilePath
  optTag  : String

private structure Resident where
  lib              : System.FilePath
  imports          : ImportState
  base             : Environment
  extCount         : Nat × Nat := (0, 0)
  cacheCap         : Nat := 128
  worldRunnerReady : Bool := false
  ambientEnvs      : LruCache (Array Name) Environment := {}
  modules          : LruCache ModuleKey Snapshot := {}
  parents          : LruCache (Array Name × Array String) Environment := {}
  compiledMods     : LruCache String CompiledModEntry := {}
  irMods           : LruCache String ModuleData := {}
  preludeAudit     : PreludeAudit := default

private initialize session : IO.Ref (Option Resident) ← IO.mkRef none
private initialize driverLock : Std.Mutex Unit ← Std.Mutex.new ()
private initialize nextSnapshotId : IO.Ref Nat ← IO.mkRef 1

private def isAmbientName (n : Name) : Bool :=
  LojitaCtx.Ambient.isContextRoot n.getRoot.toString

private def readCacheCap : IO Nat := do
  match ← IO.getEnv "LOJITA_CACHE_CAP" with
  | some s => return max 1 (s.trimAscii.toString.toNat?.getD 128)
  | none   => return 128

private def preloadMathlibEnabled : IO Bool := do
  match ← IO.getEnv "LOJITA_PRELOAD_MATHLIB" with
  | some s => return s.trimAscii.toString == "1"
  | none   => return false

private def slimBaseImports : Array Import :=
  LojitaCtx.Ambient.preloadModules.toArray.map fun m => { module := m.toName }

private def bootPreloadImportsIO : IO (Array Import) := do
  if ← preloadMathlibEnabled then
    return slimBaseImports.push { module := `Mathlib }
  else
    return slimBaseImports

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
  initKernelLimits 64 8192
  let cap ← readCacheCap
  let bootImps ← bootPreloadImportsIO
  let lib ← IO.FS.realPath lib
  let pkgPaths ← packageSearchPaths lib
  let (state, base) ← withImportLock <| withImporting do
    searchPathRef.set (lib :: pkgPaths ++ (← getBuiltinSearchPath toolchainRoot))
    unsafe enableInitializersExecution
    -- Preload & finalize full Mathlib (if enabled) ONCE into `state` so all `.olean`s are mmap'd
    -- and all global `EnvExtension`s are registered upfront; then slice `state` down to ONLY
    -- `slimBaseImports` when building `base` so `finalizeImport` never drags unused Mathlib modules!
    let (_, state) ← (importModulesCore bootImps).run
    if bootImps.size > slimBaseImports.size then
      let _ ← finalizeImport state bootImps safeElabOptions (trustLevel := 0)
        (leakEnv := false) (loadExts := true)
    let slimState := sliceImportState state slimBaseImports
    let env ← finalizeImport slimState slimBaseImports safeElabOptions (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
    return (state, env)
  let extCount ← getEnvExtensionCount
  let r : Resident := {
    lib, imports := state, base, extCount, cacheCap := cap
    ambientEnvs  := LruCache.empty (min 32 cap)
    modules      := LruCache.empty cap
    parents      := LruCache.empty (min 128 cap)
    compiledMods := LruCache.empty (cap * 2)
    irMods       := LruCache.empty (cap * 2)
  }
  session.set (some r)
  return r

/-- RSS-driven cache eviction: if resident RSS exceeds `LOJITA_CACHE_HIGH_WATER_MB`,
    evict the coldest half of all LRU caches so byte footprint stays bounded regardless of entry size. -/
private def evictCacheIfOverWater : IO Unit := do
  let highWaterKB := (← readCacheHighWaterMB 4096) * 1024
  let rssKB ← readProcessRssKB
  if rssKB > highWaterKB then
    if let some r ← session.get then
      session.set (some {
        r with
        ambientEnvs  := r.ambientEnvs.evictOldestHalf
        modules      := r.modules.evictOldestHalf
        parents      := r.parents.evictOldestHalf
        compiledMods := r.compiledMods.evictOldestHalf
        irMods       := r.irMods.evictOldestHalf
      })

private def resident : IO Resident := do
  if let some r ← session.get then return r
  start ".lake/build/lib/lean"

private def ioChecked {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a    => pure a
  | .error e => throw (IO.userError e)

private def coreCtx (env : Environment) (opts : Options := safeElabOptions) : Core.Context := {
  fileName      := env.mainModule.toString
  fileMap       := default
  options       := opts
  maxHeartbeats := Core.getMaxHeartbeats opts
  maxRecDepth   := 2048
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
  let newBase ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let slimState := sliceImportState r.imports slimBaseImports
    finalizeImport slimState slimBaseImports safeElabOptions (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
  let cur2 ← getEnvExtensionCount
  let r' : Resident := {
    r with
    base         := newBase
    extCount     := cur2
    ambientEnvs  := LruCache.empty (min 32 r.cacheCap)
    parents      := LruCache.empty (min 128 r.cacheCap)
    modules      := LruCache.empty r.cacheCap
    compiledMods := LruCache.empty (r.cacheCap * 2)
    irMods       := LruCache.empty (r.cacheCap * 2)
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
  let (hit?, amb') := r.ambientEnvs.get? extraAmbient
  if let some env := hit? then
    session.set (some { r with ambientEnvs := amb' })
    return env
  let r ← ensureAmbientLoaded extraAmbient
  let imports := slimBaseImports ++ extraAmbient.map ({ module := · })
  let env ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let sliced := sliceImportState r.imports imports
    finalizeImport sliced imports safeElabOptions (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
  let rSynced ← syncResidentExtensions
  session.set <| some { rSynced with ambientEnvs := rSynced.ambientEnvs.insert extraAmbient env }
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
    initKernelLimits 64 8192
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
  let (hit?, parents') := r.parents.get? key
  if let some env := hit? then
    session.set (some { r with parents := parents' })
    return env
  let r ← ensureAmbientLoaded extraAmbient
  let baseRoots := slimBaseImports ++ extraAmbient.map ({ module := · })
  let imports := baseRoots ++ deps.map (fun d => { module := d.mod.modName.toLeanName })
  let env ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    let sliced := sliceImportState r.imports baseRoots
    importResidentImages sliced (importedImages deps) imports safeElabOptions
  session.set <| some { r with parents := r.parents.insert key env }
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

private def elaborate (m : LeanMod) (deps : Array Snapshot) : IO Snapshot := do
  let r ← syncResidentExtensions
  let depHashes := deps.map (·.contentHash)
  let key : ModuleKey := { mod := m, dependencies := depHashes }
  let (hit?, mods') := r.modules.get? key
  if let some snap := hit? then
    session.set (some { r with modules := mods' })
    return snap
  let extraAmbient := extraAmbientOf r.base m.imports deps
  let ambBase ← ambientBaseEnv extraAmbient
  let src := renderLeanMod m
  let (parsed, cmds) ← ioChecked ((readEnvelopeWithEnv ambBase src).mapError toString)
  unless parsed.modName == m.modName && parsed.imports.map (·.imod) == m.imports.map (·.imod) do
    throw (IO.userError "namespaceEnvelope: inconsistent module metadata")
  let ctxMods ← ioChecked (contextClosure ambBase parsed.imports deps)
  let base ← parentEnv extraAmbient deps
  let explicit := explicitAxioms parsed cmds
  let staged := deps.any (fun d => d.axioms.any (!trustedBaseAxioms.contains ·)) || !explicit.isEmpty
  let elabRes ← elabCommandsGuarded (base.setMainModule parsed.modName.toLeanName) src cmds staged
  let env := elabRes.env
  let constants := env.checked.get.constants.foldStage2 (fun a n _ => a.push n) #[]
  let r ← resident
  let (axs, preludeAudit) ← ioChecked (auditRoots env constants (some ambBase) r.preludeAudit)
  if staged then
    for n in constants do
      if isNoncomputable env n && (env.find? n).any (· matches .defnInfo _) then
        let (footprint, _) ← ioChecked (auditRoots env #[n] none preludeAudit)
        let pending ← (do
          for ax in footprint do
            unless trustedBaseAxioms.contains ax || (← Meta.isProp (← getConstInfo ax).type) do
              return true
          return false : MetaM Bool).run' |>.toIO' (coreCtx env) { env }
        unless pending do
          throw (IO.userError s!"NONCOMPUTABLE_VIOLATION: {n}")
  let declared := constants.foldl (init := ({} : NameSet)) fun acc n =>
    if explicit.contains (privateToUserName n) && (env.find? n).any (· matches .axiomInfo _)
      then acc.insert n else acc
  ioChecked (verifyContextImports env base constants ctxMods)
  let r ← resident
  let images := (importedImages deps).push (env.mainModule, ← mkModuleData env)
  let id ← nextSnapshotId.modifyGet fun i => (i, i + 1)
  let depHashStr := String.intercalate "," depHashes.toList
  let contentHash := sha256HexStr s!"LOJITA_MOD_V2|{toolchainRoot}|{src}|{depHashStr}"
  let snap : Snapshot := {
    id, contentHash, mod := parsed, env, axioms := axs, declaredAxioms := declared
    constants, contextModules := ctxMods, extraAmbient, images, largeFuelDefs := elabRes.largeFuelDefs
  }
  session.set (some { r with preludeAudit, modules := r.modules.insert key snap })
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
    ioChecked (auditAxioms s.axioms allowed)
  return (snaps, topo)

private def checkBundle (mods : List LeanMod) (staged : List QName) : IO Bundle :=
  Prod.fst <$> checkBundleOrdered mods staged

private def checked (deps children : List LeanMod) (m : LeanMod) (spec : Bool) : IO Snapshot := do
  let mods := deps ++ children ++ [m]
  let snaps ← checkBundle mods ((if spec then mods else children).map (·.modName))
  unless spec do
    for d in deps do
      if let some snap := snaps.find? d.modName.toLeanName then
        ioChecked (auditAxioms snap.axioms {})
  let some s := snaps.find? m.modName.toLeanName
    | throw (IO.userError "missing main module")
  return s

def checkClosedModule (deps : List LeanMod) (main : LeanMod) : IO Snapshot :=
  driverLock.atomically do
    evictCacheIfOverWater
    let snap ← checked deps [] main false
    evictCacheIfOverWater
    return snap

abbrev checkModule := checkClosedModule

/-- Materialize a complete IR-compiled `Environment` for `main` and all its transitive user
    dependencies (`topoSnaps`), caching compiled `ModuleData` in `r.irMods` so repeated evaluations
    are fast and upstream user functions always have valid IR (zero LCNF missing-IR panics). -/
private def materializeIrEnvForEval (topoSnaps : Array Snapshot) (mainName : Name) :
    IO Environment := do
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
    let (irHit?, ir') := rCur.irMods.get? snap.contentHash
    rCur := { rCur with irMods := ir' }
    let (cmHit?, cm') := rCur.compiledMods.get? snap.contentHash
    rCur := { rCur with compiledMods := cm' }
    let cachedMd? : Option ModuleData := irHit? <|> cmHit?.map (·.md)
    if !isMain then
      match cachedMd? with
      | some md =>
        let allImgs := dedupImages (upImgs.push (modName, md))
        irImages := irImages.insert modName allImgs
      | none =>
        let envForIr ← if userDeps.isEmpty then
            materializeIrOnly snap.env
          else do
            let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
            let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
            let base ← withImportLock <| withImporting do
              unsafe enableInitializersExecution
              let sliced := sliceImportState rCur.imports baseRoots
              importResidentImages sliced upImgs imports codeGenOptions
            let src := renderLeanMod snap.mod
            let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
            let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false codeGenOptions
            pure elabRes.env
        let md ← mkModuleData envForIr
        rCur := { rCur with irMods := rCur.irMods.insert snap.contentHash md }
        let allImgs := dedupImages (upImgs.push (modName, md))
        irImages := irImages.insert modName allImgs
    else
      let envForIr ← if userDeps.isEmpty then
          materializeIrOnly snap.env
        else do
          let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
          let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
          let base ← withImportLock <| withImporting do
            unsafe enableInitializersExecution
            let sliced := sliceImportState rCur.imports baseRoots
            importResidentImages sliced upImgs imports codeGenOptions
          let src := renderLeanMod snap.mod
          let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
          let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false codeGenOptions
          pure elabRes.env
      let md ← mkModuleData envForIr
      rCur := { rCur with irMods := rCur.irMods.insert snap.contentHash md }
      mainCompiledEnv? := some envForIr
  session.set (some rCur)
  let some compiledEnv := mainCompiledEnv?
    | throw (IO.userError s!"EVAL_FAST_INTERNAL: missing compiled environment for {mainName}")
  return compiledEnv

def evalFastDecl (deps : List LeanMod) (main : LeanMod) (decl : QName) :
    IO (String × String) := driverLock.atomically do
  evictCacheIfOverWater
  let mods := deps ++ [main]
  let (snaps, topoSnaps) ← checkBundleOrdered mods []
  for d in deps do
    if let some snap := snaps.find? d.modName.toLeanName then
      ioChecked (auditAxioms snap.axioms {})
  let some snap := snaps.find? main.modName.toLeanName
    | throw (IO.userError "missing main module")
  let n := decl.toLeanName
  let some info := snap.env.checked.get.find? n
    | throw (IO.userError s!"EVAL_FAST_DECL_MISSING: {decl}")
  unless info.levelParams.isEmpty do
    throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} must be universe-monomorphic")
  let some val := info.value?
    | throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} has no defining body")
  -- Channel A1: Zero-compile pure heap ground evaluator (< 1 ms)
  if let some g := evalGround? snap.env val then
    return ("ground", g.prettyShort)
  -- Channel A2: Full-type bounded IR bytecode evaluator (Nat, Bool, String, Int, Char, UInt*, Repr/ToString)
  let compiledEnv ← materializeIrEnvForEval topoSnaps main.modName.toLeanName
  let res ← evalClosedExprBounded compiledEnv n
  evictCacheIfOverWater
  match res with
  | .ok v    => return ("bytecode", v)
  | .error e => throw (IO.userError (toString e))

private def entryOwner (bundle : Bundle) (entry : QName) : IO Snapshot := do
  let n := entry.toLeanName
  let some (_, owner) := bundle.toList.find? (fun (_, s) => s.constants.contains n)
    | throw (IO.userError s!"ENTRY_MISSING: {entry}")
  (checkEntryType owner n).run' |>.toIO' (coreCtx owner.env) { env := owner.env }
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
    (outBin : System.FilePath) (ccTimeoutSec : Nat := 30) :
    IO (Array (Name × String)) := do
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
          finalizeImport sliced wrRoots safeElabOptions (trustLevel := 0) (leakEnv := false) (loadExts := true)
        let rSynced ← syncResidentExtensions
        session.set (some { rSynced with worldRunnerReady := true })
      let (bundle, topoSnaps) ← checkBundleOrdered deps []
      let owner ← entryOwner bundle entry
      let r ← resident
      let lib := r.lib / ".."
      let objCacheDir := r.lib / ".." / ".." / "obj-cache"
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
        let (hitEntry?, cm') := rCur.compiledMods.get? snap.contentHash
        rCur := { rCur with compiledMods := cm' }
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
            let envForC ← if userDeps.isEmpty then do
                materializeIrOnly snap.env
              else do
                let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
                let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
                let base ← withImportLock <| withImporting do
                  unsafe enableInitializersExecution
                  let sliced := sliceImportState rCur.imports baseRoots
                  importResidentImages sliced upImgs imports codeGenOptions
                let src := renderLeanMod snap.mod
                let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
                let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false codeGenOptions
                pure elabRes.env
            let md ← mkModuleData envForC
            let allImgs := dedupImages (upImgs.push (modName, md))
            compiledImages := compiledImages.insert modName allImgs
            rCur := { rCur with compiledMods := rCur.compiledMods.insert snap.contentHash {
              md, objPath := persistObj, optTag := "cached"
            } }
            cachedObjs := cachedObjs.push (some (persistObj.toString, "cached"))
          else
            let cPath := dir / s!"module-{idx}.c"
            let envForC ← if userDeps.isEmpty then do
                let (compiledEnv, _, _) ← materializeAndEmitC snap.env cPath
                pure compiledEnv
              else do
                let baseRoots := slimBaseImports ++ snap.extraAmbient.map ({ module := · })
                let imports := baseRoots ++ userDeps.toArray.map ({ module := · })
                let base ← withImportLock <| withImporting do
                  unsafe enableInitializersExecution
                  let sliced := sliceImportState rCur.imports baseRoots
                  importResidentImages sliced upImgs imports codeGenOptions
                let src := renderLeanMod snap.mod
                let (_, cmds) ← ioChecked ((readEnvelopeWithEnv base src).mapError toString)
                let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false codeGenOptions
                let cSrc ← (Compiler.LCNF.emitC modName).toIO' (coreCtx elabRes.env codeGenOptions) { env := elabRes.env }
                IO.FS.writeFile cPath cSrc
                pure elabRes.env
            let md ← mkModuleData envForC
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
        importResidentImages sliced ownerImgs wrapperImports codeGenOptions
      let wrapper := s!"def main (args : List String) : IO UInt32 := Lojita.Runtime.WorldRunner.processMain {entry} args"
      let cmd ← ioChecked (Parser.runParserCategory mainBase `command wrapper)
      let mainRes ← elabCommandsGuarded (mainBase.setMainModule `Main) wrapper #[cmd] false codeGenOptions
      let mainC := dir / "main.c"
      let mainCSrc ← (Compiler.LCNF.emitC `Main).toIO' (coreCtx mainRes.env codeGenOptions) { env := mainRes.env }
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

def compileVerifiedExe (deps : List LeanMod) (entry : QName)
    (outBin : System.FilePath) : IO Unit :=
  discard <| compileVerifiedExeWithReport deps entry outBin

end LojitaDaemonNext.DriverNext
