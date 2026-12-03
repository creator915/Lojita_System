import Lojita.Kernel.ResidentImport
import Lojita.Kernel.KernelLimits
import Lojita.Kernel.KernelGuard
import Lojita.Kernel.AxiomGuard
import Lojita.Kernel.SyntaxTriage
import Lojita.Kernel.ElabGuard
import Lojita.Kernel.GroundEval
import Lojita.Kernel.CompileGuard

namespace Lojita.Kernel
open Lean Elab

private structure ModuleKey where
  mod          : LeanMod
  dependencies : Array Nat
  deriving BEq, Hashable

private structure Resident where
  lib          : System.FilePath
  imports      : ImportState
  base         : Environment
  modules      : Std.HashMap ModuleKey Snapshot := {}
  parents      : Std.HashMap (Array Nat) Environment := {}
  preludeAudit : PreludeAudit := default

private initialize session : IO.Ref (Option Resident) ← IO.mkRef none
private initialize driverLock : Std.Mutex Unit ← Std.Mutex.new ()
private initialize nextSnapshotId : IO.Ref Nat ← IO.mkRef 1

private def contextImports : Array Import := #[{ module := `LojitaCtx }]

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

private def buildPkgDepsArchive (lib : System.FilePath) (outArchive : System.FilePath) : IO (Option String) := do
  let pkgsDir := lib / ".." / ".." / ".." / "packages"
  if !(← pkgsDir.pathExists) then return none
  let mut acc : Array String := #[]
  for entry in ← pkgsDir.readDir do
    let irDir := entry.path / ".lake" / "build" / "ir"
    acc ← collectExportObjs irDir acc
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
  initKernelLimits
  let lib ← IO.FS.realPath lib
  let pkgPaths ← packageSearchPaths lib
  let (state, base) ← withImportLock <| withImporting do
    searchPathRef.set (lib :: pkgPaths ++ (← getBuiltinSearchPath toolchainRoot))
    unsafe enableInitializersExecution
    let (_, state) ← (importModulesCore contextImports).run
    let env ← finalizeImport state contextImports safeElabOptions (trustLevel := 0)
      (leakEnv := false) (loadExts := true)
    return (state, env)
  let r : Resident := { lib, imports := state, base }
  session.set (some r)
  return r

private def resident : IO Resident := do
  if let some r ← session.get then return r
  start ".lake/build/lib/lean"

def preload (lib : System.FilePath := ".lake/build/lib/lean") : IO Unit :=
  driverLock.atomically do
    initKernelLimits
    if let some r ← session.get then
      unless (← IO.FS.realPath lib) == r.lib do
        throw (IO.userError "resident library path changed")
    else
      discard <| start lib

def close : IO Unit := driverLock.atomically do
  session.set none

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

private def parentEnv (deps : Array Snapshot) : IO Environment := do
  let r ← resident
  if deps.isEmpty then return r.base
  let ids := deps.map (·.id)
  if let some env := r.parents[ids]? then return env
  let imports := contextImports ++ deps.map (fun d => { module := d.mod.modName.toLeanName })
  let env ← withImportLock <| withImporting do
    unsafe enableInitializersExecution
    importResidentImages r.imports (importedImages deps) imports safeElabOptions
  session.set <| some { r with parents := r.parents.insert ids env }
  return env

private def contextClosure (base : Environment) (imports : List ImportSpec)
    (deps : Array Snapshot) : Except String NameSet := do
  let mut names := deps.foldl (fun acc d => acc ++ d.contextModules) ({} : NameSet)
  let mut todo := imports.map (·.imod.toLeanName)
  repeat
    let n :: rest := todo | break
    todo := rest
    if n.getRoot != `LojitaCtx || names.contains n then continue
    let some idx := base.getModuleIdx? n | throw s!"UNKNOWN_IMPORT: {n}"
    names := names.insert n
    todo := (base.header.moduleData[idx.toNat]!.imports.map (·.module)).toList ++ todo
  return names

/-- Verify that every `LojitaCtx.*` constant referenced by declarations newly elaborated in `m`
    comes from a module in `m`'s declared `import` closure (`contextModules`), preventing silent
    leakage through the preloaded resident `r.base` environment. -/
private def verifyContextImports (env : Environment) (baseEnv : Environment)
    (constants : Array Name) (contextModules : NameSet) : Except String Unit := do
  let inherited := baseEnv.checked.get.constants
  for n in constants do
    if inherited.contains n then continue
    let some info := env.find? n | continue
    for used in info.getUsedConstantsAsSet do
      if let some origin := moduleOf? env used then
        if origin.getRoot == `LojitaCtx && !contextModules.contains origin then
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
  let r ← resident
  let key : ModuleKey := { mod := m, dependencies := deps.map (·.id) }
  if let some snap := r.modules[key]? then return snap
  let src := renderLeanMod m
  let (parsed, cmds) ← ioChecked ((readEnvelope src).mapError toString)
  unless parsed.modName == m.modName && parsed.imports.map (·.imod) == m.imports.map (·.imod) do
    throw (IO.userError "namespaceEnvelope: inconsistent module metadata")
  let ctxMods ← ioChecked (contextClosure r.base parsed.imports deps)
  let base ← parentEnv deps
  let explicit := explicitAxioms parsed cmds
  let staged := deps.any (fun d => d.axioms.any (!trustedBaseAxioms.contains ·)) || !explicit.isEmpty
  let elabRes ← elabCommandsGuarded (base.setMainModule parsed.modName.toLeanName) src cmds staged
  let env := elabRes.env
  let constants := env.checked.get.constants.foldStage2 (fun a n _ => a.push n) #[]
  let (axs, preludeAudit) ← ioChecked (auditRoots env constants (some r.base) r.preludeAudit)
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
  let snap : Snapshot := {
    id, mod := parsed, env, axioms := axs, declaredAxioms := declared
    constants, contextModules := ctxMods, images, largeFuelDefs := elabRes.largeFuelDefs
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
    unless i.imod.toLeanName.getRoot == `LojitaCtx do
      deps := deps.push (← visit mods (path.insert n) i.imod.toLeanName)
  let snap ← elaborate m deps
  modify fun (b, topo) => (b.insert n snap, topo.push snap)
  return snap

private def checkBundleOrdered (mods : List LeanMod) (staged : List QName) :
    IO (Bundle × Array Snapshot) := do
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
  driverLock.atomically do checked deps [] main false

/-- Canonical alias for the minimal resident compiler module-verification entry point. -/
abbrev checkModule := checkClosedModule

/-- Explicit fast closed-term evaluation channel (outside the logical kernel TCB):
    1. First attempts pure heap-only `GroundEval.evalGround?` (zero kernel WHNF);
    2. Falls back to bounded worker-thread bytecode evaluation (`evalPureNatConstBounded`)
       for closed `Nat` constants. -/
def evalFastDecl (deps : List LeanMod) (main : LeanMod) (decl : QName) :
    IO (String × String) := driverLock.atomically do
  let snap ← checked deps [] main false
  let n := decl.toLeanName
  let some info := snap.env.checked.get.find? n
    | throw (IO.userError s!"EVAL_FAST_DECL_MISSING: {decl}")
  unless info.levelParams.isEmpty do
    throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} must be universe-monomorphic")
  let some val := info.value?
    | throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} has no defining body")
  if let some g := evalGround? snap.env val then
    return ("ground", g.prettyShort)
  if info.type.isConstOf ``Nat then
    match ← evalPureNatConstBounded snap.env n with
    | .ok v    => return ("bytecode", toString v)
    | .error e => throw (IO.userError (toString e))
  throw (IO.userError s!"EVAL_FAST_UNSUPPORTED: {decl} did not reduce to a supported ground value")

private def entryOwner (bundle : Bundle) (entry : QName) : IO Snapshot := do
  let n := entry.toLeanName
  let some (_, owner) := bundle.toList.find? (fun (_, s) => s.constants.contains n)
    | throw (IO.userError s!"ENTRY_MISSING: {entry}")
  (checkEntryType owner n).run' |>.toIO' (coreCtx owner.env) { env := owner.env }
  return owner

def checkVerifiedEntry (deps : List LeanMod) (entry : QName) : IO Unit :=
  driverLock.atomically do
    discard <| entryOwner (← checkBundle deps []) entry

/-- Stage 4: On-demand topological LCNF + IR compilation and adaptive `-O2`/`-O1` native linking.
    Daily `checkClosedModule`/`satisfies` never runs LCNF passes; codegen runs exclusively here! -/
def compileVerifiedExeWithReport (deps : List LeanMod) (entry : QName)
    (outBin : System.FilePath) (ccTimeoutSec : Nat := 30) :
    IO (Array (Name × String)) := driverLock.atomically do
  let (bundle, topoSnaps) ← checkBundleOrdered deps []
  let owner ← entryOwner bundle entry
  let r ← resident
  let lib := r.lib / ".."
  IO.FS.withTempDir fun dir => do
    let mut sources : Array System.FilePath := #[]
    let mut compiledImages : NameMap (Array (Name × ModuleData)) := {}
    for snap in topoSnaps do
      let modName := snap.env.mainModule
      let userDeps := snap.mod.imports.filterMap fun imp =>
        if imp.imod.toLeanName.getRoot == `LojitaCtx then none
        else some imp.imod.toLeanName
      let cPath := dir / s!"module-{snap.id}.c"
      let envForC ← if userDeps.isEmpty then do
          -- Fast path: zero re-elaboration needed; materialize deferred LCNF + IR directly on `snap.env`!
          let (compiledEnv, _, _) ← materializeAndEmitC snap.env cPath
          pure compiledEnv
        else do
          -- Upstream user modules exist: import their compiled `ModuleData` (with `.impure` IR)
          let upImgs := dedupImages (userDeps.toArray.flatMap fun dn => (compiledImages.find? dn).getD #[])
          let imports := contextImports ++ userDeps.toArray.map ({ module := · })
          let base ← withImportLock <| withImporting do
            unsafe enableInitializersExecution
            importResidentImages r.imports upImgs imports codeGenOptions
          let src := renderLeanMod snap.mod
          let (_, cmds) ← ioChecked ((readEnvelope src).mapError toString)
          let elabRes ← elabCommandsGuarded (base.setMainModule modName) src cmds false codeGenOptions
          let cSrc ← (Compiler.LCNF.emitC modName).toIO' (coreCtx elabRes.env codeGenOptions) { env := elabRes.env }
          IO.FS.writeFile cPath cSrc
          pure elabRes.env
      let md ← mkModuleData envForC
      let allImgs := dedupImages ((userDeps.toArray.flatMap fun dn => (compiledImages.find? dn).getD #[]).push (modName, md))
      compiledImages := compiledImages.insert modName allImgs
      sources := sources.push cPath

    -- Only the trusted wrapper imports the Linux interpreter.
    let ownerName := owner.env.mainModule
    let ownerImgs := (compiledImages.find? ownerName).getD owner.images
    let wrapperImports := contextImports ++ #[{ module := ownerName }, { module := `Lojita.Runtime.WorldRunner }]
    let mainBase ← withImportLock <| withImporting do
      unsafe enableInitializersExecution
      let state ← Prod.snd <$> (importModulesCore #[{ module := `Lojita.Runtime.WorldRunner }]).run r.imports
      importResidentImages state ownerImgs wrapperImports codeGenOptions
    let wrapper := s!"def main (args : List String) : IO UInt32 := Lojita.Runtime.WorldRunner.processMain {entry} args"
    let cmd ← ioChecked (Parser.runParserCategory mainBase `command wrapper)
    let mainRes ← elabCommandsGuarded (mainBase.setMainModule `Main) wrapper #[cmd] false codeGenOptions
    let mainC := dir / "main.c"
    let mainCSrc ← (Compiler.LCNF.emitC `Main).toIO' (coreCtx mainRes.env codeGenOptions) { env := mainRes.env }
    IO.FS.writeFile mainC mainCSrc

    let allSources := sources.push mainC
    let built ← buildObjectsAdaptive allSources ccTimeoutSec
    let objPaths := built.map Prod.fst
    let report := topoSnaps.zipIdx.map fun (s, idx) =>
      (s.env.mainModule, (built[idx]?.map Prod.snd).getD "-O2")

    let pkgLibArgs ← match ← buildPkgDepsArchive r.lib (dir / "libpkgdeps.a") with
      | some a => pure #[a]
      | none   => pure #[]
    let stage := outBin.addExtension s!"{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
    try
      runCcBounded (#["-O2", "-static", "-Wl,--wrap=main"] ++ objPaths ++ #[
        "-L", lib.toString,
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
    return report

def compileVerifiedExe (deps : List LeanMod) (entry : QName)
    (outBin : System.FilePath) : IO Unit :=
  discard <| compileVerifiedExeWithReport deps entry outBin

end Lojita.Kernel
