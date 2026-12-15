import Lean
import Lojita.Kernel.KernelLimits
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaSys.Component.RecipeSpec

namespace LojitaAssembler.EnvLoader
open Lean Meta System
open LojitaSys.Component.Spec LojitaSys.Component.Profile
open LojitaSys.Component.PkgSpec LojitaSys.Component.RecipeSpec

/-- Result of loading a `CertifiedSystemRecipe` / `AssembledSystem` (or legacy `SystemProfile`)
    and importing all referenced `DeclRef` and `VerifiedExampleRef` modules into a `Lean.Environment`. -/
structure LoadedProfileEnv where
  workspace      : FilePath
  toolchainRoot  : FilePath
  searchPaths    : List FilePath
  profileFile    : FilePath
  profileModName : Name
  profileDecl    : Name
  profile        : SystemProfile
  assembledSys?  : Option AssembledSystem := none
  env            : Environment
  dynFileMap     : Std.HashMap Name FilePath
  dynWorkDir?    : Option FilePath

/-- Parse a dot-separated Lean constant or module name (e.g. `"LojitaSys.Component.Profile"`). -/
def parseDotName (s : String) : Name :=
  (s.trimAscii.toString.splitOn ".").foldl
    (fun acc seg => if seg.isEmpty then acc else Name.str acc seg)
    .anonymous

/-- Convert a Lean module `Name` to a relative path with extension (e.g. `Foo/Bar.olean`). -/
def modNameToRelPath (n : Name) (ext : String) : FilePath :=
  let comps := n.components.map fun
    | .str _ s => s
    | .num _ i => toString i
    | .anonymous => ""
  match comps with
  | [] => FilePath.mk ("." ++ ext)
  | h :: t =>
    let base := t.foldl (fun p s => p / s) (FilePath.mk h)
    base.addExtension ext

/-- Sanitize a `lean-toolchain` string (`leanprover/lean4:v4.36.0` → `leanprover--lean4---v4.36.0`). -/
def sanitizeToolchainName (raw : String) : String :=
  raw.trimAscii.toString.replace "/" "--" |>.replace ":" "---"

/-- Resolve workspace root (`explicit?`, `LOJITA_WORKSPACE`, `cwd`, or `cwd/lojita-slim-exp`). -/
def discoverWorkspace (explicit? : Option FilePath := none) : IO FilePath := do
  if let some w := explicit? then
    return ← IO.FS.realPath w
  if let some envWs ← IO.getEnv "LOJITA_WORKSPACE" then
    let t := envWs.trimAscii.toString
    if !t.isEmpty then
      return ← IO.FS.realPath t
  let cwd ← IO.currentDir
  if ← (cwd / "lean-toolchain").pathExists then
    return ← IO.FS.realPath cwd
  if ← (cwd / "lojita-slim-exp" / "lean-toolchain").pathExists then
    return ← IO.FS.realPath (cwd / "lojita-slim-exp")
  return ← IO.FS.realPath cwd

/-- Discover the Lean 4 toolchain directory containing `bin/lean` and `lib/lean`. -/
def discoverToolchainRoot (ws : FilePath) : IO FilePath := do
  let mut cands : List FilePath := []
  if let some envTc ← IO.getEnv "LEAN_TOOLCHAIN_ROOT" then
    let t := envTc.trimAscii.toString
    if !t.isEmpty then cands := cands ++ [FilePath.mk t]
  let tcSan ← do
    let tcFile := ws / "lean-toolchain"
    if ← tcFile.pathExists then
      pure (sanitizeToolchainName (← IO.FS.readFile tcFile))
    else
      pure "leanprover--lean4---v4.36.0"
  if let some home ← IO.getEnv "HOME" then
    cands := cands ++ [FilePath.mk home / ".elan" / "toolchains" / tcSan]
  cands := cands ++ [FilePath.mk "/root/.elan/toolchains" / tcSan]
  for c in cands do
    if ← (c / "bin" / "lean").pathExists then
      return c
  throw (IO.userError s!"TOOLCHAIN_NOT_FOUND: could not locate bin/lean for {tcSan}")

/-- Discover `.lake/packages/*/.lake/build/lib/lean` search paths. -/
def discoverPackagePaths (ws : FilePath) : IO (List FilePath) := do
  let pkgsDir := ws / ".lake" / "packages"
  if !(← pkgsDir.pathExists) then return []
  let mut out : List FilePath := []
  for entry in ← pkgsDir.readDir do
    let p := entry.path / ".lake" / "build" / "lib" / "lean"
    if ← p.pathExists then
      out := p :: out
  return out

/-- Compute complete `Lean.SearchPath` (dynamic build dir, `.lake/build/lojitasys`, `.lake/build/lib/lean`, packages, builtin). -/
def computeSearchPaths (ws tcRoot : FilePath) (extraDirs : List FilePath := []) : IO (List FilePath) := do
  let sysBuild := ws / ".lake" / "build" / "lojitasys"
  let lakeLib := ws / ".lake" / "build" / "lib" / "lean"
  let pkgs ← discoverPackagePaths ws
  let builtin ← Lean.getBuiltinSearchPath tcRoot
  return extraDirs ++ [sysBuild, lakeLib] ++ pkgs ++ builtin

private def stripBlockCommentLine (depth : Nat) (s : String) : Nat × String := Id.run do
  let cs := s.toList
  let rec go (d : Nat) : List Char → Nat × List Char
    | [] => (d, [])
    | '/' :: '-' :: rest => go (d + 1) rest
    | '-' :: '/' :: rest =>
      if d > 0 then go (d - 1) rest else (0, '-' :: '/' :: rest)
    | c :: rest =>
      if d > 0 then go d rest else (0, c :: rest)
  let (d', rem) := go depth cs
  return (d', String.ofList rem)

private def parseImportFromLine (line : String) : Option Name :=
  let t0 := line.trimAscii.toString
  let t1 :=
    if t0.startsWith "public " then (t0.drop 7).trimAscii.toString
    else if t0.startsWith "private " then (t0.drop 8).trimAscii.toString
    else t0
  let t2 := if t1.startsWith "meta " then (t1.drop 5).trimAscii.toString else t1
  if t2.startsWith "import " then
    let r0 := (t2.drop 7).trimAscii.toString
    let r1 := if r0.startsWith "all " then (r0.drop 4).trimAscii.toString else r0
    let tok := String.ofList (r1.toList.takeWhile fun c =>
      c.isAlphanum || c == '_' || c == '.' || c == '\'')
    if tok.isEmpty then none else some (parseDotName tok)
  else none

/-- Parse the leading `import ...` module names of a Lean 4 source file. -/
def parseLeanImportsFromSource (src : String) : List Name := Id.run do
  let mut depth : Nat := 0
  let mut out : List Name := []
  for rawLine in src.splitOn "\n" do
    let (d', rem) := stripBlockCommentLine depth rawLine
    depth := d'
    if depth > 0 then continue
    let t := rem.trimAscii.toString
    if t.isEmpty || t.startsWith "--" || t == "module" || t == "prelude" then
      continue
    match parseImportFromLine t with
    | some m =>
      if !out.contains m then out := out ++ [m]
    | none => break
  return out

/-- Extract the top-level declared `namespace <ModName>` from a Lean 4 file (falling back to stem). -/
def extractDeclaredModName (file : FilePath) (src : String) : Name := Id.run do
  let mut depth : Nat := 0
  for rawLine in src.splitOn "\n" do
    let (d', rem) := stripBlockCommentLine depth rawLine
    depth := d'
    if depth > 0 then continue
    let t := rem.trimAscii.toString
    if t.startsWith "namespace " then
      let rest := (t.drop 10).trimAscii.toString
      let tok := String.ofList (rest.toList.takeWhile fun c =>
        c.isAlphanum || c == '_' || c == '.' || c == '\'')
      if !tok.isEmpty then
        return parseDotName tok
  let stem := file.fileStem.getD "DynMod"
  return parseDotName stem

/-- Check whether `modName` is a prebuilt ambient module (under `.lake/build/lib/lean` or packages/builtin). -/
def isPrebuiltModule (ws : FilePath) (modName : Name) : IO Bool := do
  let root := modName.getRoot.toString
  if ["Init", "Std", "Lean", "Lake", "Batteries", "Mathlib", "Aesop", "Qq",
      "Plausible", "ProofWidgets", "ImportGraph", "Cli"].contains root then
    return true
  let pre := ws / ".lake" / "build" / "lib" / "lean" / modNameToRelPath modName "olean"
  pre.pathExists

/-- Locate the `.lean` source file for a non-prebuilt local or dynamic module. -/
def resolveLocalSource? (ws : FilePath) (dynFileMap : Std.HashMap Name FilePath)
    (modName : Name) : IO (Option (FilePath × Bool)) := do
  if ← isPrebuiltModule ws modName then
    return none
  if let some dynPath := dynFileMap[modName]? then
    if ← dynPath.pathExists then
      return some (dynPath, true)
  let wsPath := ws / modNameToRelPath modName "lean"
  if ← wsPath.pathExists then
    return some (wsPath, false)
  return none

/-- Collect all transitive local/dynamic `(modName, leanFilePath, isDynamic)` dependencies in topological order. -/
partial def collectLocalDepsTopo (ws : FilePath) (dynFileMap : Std.HashMap Name FilePath)
    (roots : List Name) : IO (List (Name × FilePath × Bool)) := do
  let visitedRef ← IO.mkRef ({} : NameSet)
  let inProgRef ← IO.mkRef ({} : NameSet)
  let accRef ← IO.mkRef (#[] : Array (Name × FilePath × Bool))
  let rec visit (m : Name) : IO Unit := do
    if (← visitedRef.get).contains m then return
    if (← inProgRef.get).contains m then
      throw (IO.userError s!"IMPORT_CYCLE: {m}")
    let some (srcPath, isDyn) ← resolveLocalSource? ws dynFileMap m | return
    inProgRef.modify (·.insert m)
    let src ← IO.FS.readFile srcPath
    let imps := parseLeanImportsFromSource src
    for imp in imps do
      visit imp
    inProgRef.modify (·.erase m)
    visitedRef.modify (·.insert m)
    accRef.modify (·.push (m, srcPath, isDyn))
  for r in roots do
    visit r
  return (← accRef.get).toList

private def getMtimeNano? (p : FilePath) : IO (Option Int) := do
  try
    let md ← p.metadata
    let t := md.modified
    return some (t.sec * 1000000000 + Int.ofNat t.nsec.toNat)
  catch _ =>
    return none

/-- Compile any missing or stale `.olean`s in topological order for `roots`. -/
def ensureOleansForRoots (ws tcRoot dynBuildDir dynStageDir : FilePath)
    (dynFileMap : Std.HashMap Name FilePath) (roots : List Name) : IO Unit := do
  let topo ← collectLocalDepsTopo ws dynFileMap roots
  let sysBuild := ws / ".lake" / "build" / "lojitasys"
  IO.FS.createDirAll sysBuild
  IO.FS.createDirAll dynBuildDir
  IO.FS.createDirAll dynStageDir
  let sp ← computeSearchPaths ws tcRoot [dynBuildDir]
  let leanPathStr := String.intercalate ":" (sp.map FilePath.toString)
  let leanBin := (tcRoot / "bin" / "lean").toString
  let mut rebuiltSet : NameSet := {}
  let mut oleanMtimes : Std.HashMap Name Int := {}
  for (modName, srcPath, isDyn) in topo do
    let src ← IO.FS.readFile srcPath
    let imps := parseLeanImportsFromSource src
    let anyDepRebuilt := imps.any rebuiltSet.contains
    let mut maxDepMtime : Int := 0
    for imp in imps do
      if let some mt := oleanMtimes[imp]? then
        if mt > maxDepMtime then maxDepMtime := mt
    let targetDir := if isDyn then dynBuildDir else sysBuild
    let oleanPath := targetDir / modNameToRelPath modName "olean"
    let srcMtime := (← getMtimeNano? srcPath).getD 0
    let olMtime? ← getMtimeNano? oleanPath
    let upToDate :=
      !isDyn && !anyDepRebuilt &&
      match olMtime? with
      | some olM => olM >= srcMtime && olM >= maxDepMtime
      | none => false
    if upToDate then
      oleanMtimes := oleanMtimes.insert modName (olMtime?.getD 0)
    else
      if let some par := oleanPath.parent then
        IO.FS.createDirAll par
      let (rootArg, compileSrc) ←
        if isDyn then do
          let staged := dynStageDir / modNameToRelPath modName "lean"
          if let some par := staged.parent then
            IO.FS.createDirAll par
          IO.FS.writeFile staged src
          pure (dynStageDir.toString, staged.toString)
        else
          pure (ws.toString, srcPath.toString)
      let res ← IO.Process.output {
        cmd := leanBin
        args := #["-R", rootArg, "-o", oleanPath.toString, compileSrc]
        cwd := some ws
        env := #[("LEAN_PATH", some leanPathStr)]
      }
      unless res.exitCode == 0 do
        throw (IO.userError s!"OLEAN_COMPILE_FAILED ({modName} from {srcPath}):\n{res.stderr}{res.stdout}")
      rebuiltSet := rebuiltSet.insert modName
      let newM := (← getMtimeNano? oleanPath).getD srcMtime
      oleanMtimes := oleanMtimes.insert modName newM

/-- Scan a directory recursively for `.lean` files and register their declared namespaces in `dynFileMap`. -/
partial def registerDirLeanFiles (dir : FilePath)
    (acc : Std.HashMap Name FilePath) : IO (Std.HashMap Name FilePath) := do
  if !(← dir.pathExists) then return acc
  let mut m := acc
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then
      let nm := entry.fileName
      if nm != ".lake" && nm != ".git" && nm != ".lojita" then
        m ← registerDirLeanFiles p m
    else if p.extension == some "lean" then
      try
        let src ← IO.FS.readFile p
        let modName := extractDeclaredModName p src
        if !m.contains modName then
          m := m.insert modName (← IO.FS.realPath p)
      catch _ => pure ()
  return m

/-- Resolve a path referenced in `worldPreludeFiles` / `objServiceSpecs` / `verifiedExamples` relative to workspace or profile/node dirs. -/
def resolveProfileRefPath? (ws profileFile : FilePath) (rawPath : String) : IO (Option FilePath) := do
  let fp := FilePath.mk rawPath
  if fp.isAbsolute then
    if ← fp.pathExists then return some (← IO.FS.realPath fp) else return none
  let mut bases : List FilePath := [ws]
  if let some nodeEnv ← IO.getEnv "LOJITA_NODE_DIR" then
    let t := nodeEnv.trimAscii.toString
    if !t.isEmpty then
      bases := bases ++ [FilePath.mk t]
  if let some pDir := profileFile.parent then
    bases := bases ++ [pDir]
    if let some pPar := pDir.parent then
      bases := bases ++ [pPar]
      if let some pGrand := pPar.parent then
        bases := bases ++ [pGrand]
  for b in bases do
    let cand := b / fp
    if ← cand.pathExists then
      return some (← IO.FS.realPath cand)
  return none

private def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if x.isEmpty || acc.contains x then acc else acc ++ [x]) []

private def dedupDeclRefs (xs : List DeclRef) : List DeclRef :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Lower an `AssembledSystem` (derived from a `CertifiedSystemRecipe`) into its concrete
    `SystemProfile` manifest image (zero `customGlobalPrompt`). -/
def lowerAssembledSystemToProfile (sys : AssembledSystem) : Except String SystemProfile := do
  let mut roleSpecs : List RoleSpec := []
  let mut activations : List ServiceActivationEntry := []
  for ar in sys.roles do
    let some ms0 := firstMathSys? ar.mountedPkgs
      | throw s!"ROLE_MISSING_MATHSYS: role `{ar.roleId}` in `{sys.systemName}` mounts no package declaring a `MathSysPkg`"
    let mut objImps := ms0.allowedObjImports
    let mut preludes := ms0.worldPreludeFiles
    let mut hasMain := false
    for pkg in ar.mountedPkgs do
      match pkg with
      | .pure p =>
        objImps := dedupStrings (objImps ++ p.allowedObjImports)
        preludes := dedupStrings (preludes ++ p.worldPreludeFiles)
        hasMain := hasMain || p.deliverableHasMain
        for act in p.serviceActivations do
          if !activations.any (fun e => e.serviceId == act.serviceId) then
            activations := activations ++ [act]
      | .ext _ => pure ()
    let mergedMs : MathSysPkg := {
      ms0 with
      allowedObjImports := objImps
      worldPreludeFiles := preludes
    }
    let toolRefs := dedupDeclRefs (ar.mountedPkgs.foldl (fun acc pkg =>
      acc ++ pkg.toolBindings.map (·.decl)) [])
    roleSpecs := roleSpecs ++ [{
      roleId            := ar.roleId
      allowedScopeKinds := ar.ceilingScopes
      metaTools         := toolRefs
      objectEnv         := { mathSys := mergedMs, deliverableHasMain := hasMain }
      allowedChildRoles := ar.allowedChildRoles
      defaultBackend    := ar.defaultBackend
      defaultTimeoutMs  := ar.defaultTimeoutMs
    }]
  return {
    profileName                := sys.systemName
    roles                      := roleSpecs
    rootRole                   := sys.rootRole
    defaultLeafRole            := sys.defaultLeafRole
    serviceActivations         := activations
    maxConcurrency             := sys.maxConcurrency
    enableEmpiricalObservation := true
    customGlobalPrompt         := ""
  }

/-- Collect all `DeclRef.moduleName`s referenced across all roles in a `SystemProfile`. -/
def collectProfileDeclRefModules (prof : SystemProfile) : List Name := Id.run do
  let mut out : List Name := []
  let addMod (s : String) (xs : List Name) : List Name :=
    let n := parseDotName s
    if n.isAnonymous || xs.contains n then xs else xs ++ [n]
  for r in prof.roles do
    for t in r.metaTools do
      out := addMod t.moduleName out
    out := addMod r.objectEnv.mathSys.mathSystemDecl.moduleName out
    for hl in r.objectEnv.mathSys.highlightedDecls do
      out := addMod hl.moduleName out
  return out

/-- Collect all `DeclRef` and `VerifiedExampleRef` module names referenced across an `AssembledSystem`. -/
def collectAssembledExtraModules (ws profileFile : FilePath) (sys : AssembledSystem) :
    IO (List Name × List (Name × FilePath)) := do
  let mut mods : List Name := []
  let mut dynPairs : List (Name × FilePath) := []
  let addMod (s : String) (xs : List Name) : List Name :=
    let n := parseDotName s
    if n.isAnonymous || xs.contains n then xs else xs ++ [n]
  let mut examplePaths : List String := []
  let collectSlot (sl : PromptSlot) (mAcc : List Name) (eAcc : List String) : List Name × List String :=
    let m1 := sl.exportedDecls.foldl (fun a d => addMod d.moduleName a) mAcc
    let e1 := sl.verifiedExamples.foldl (fun a ex =>
      if ex.leanFile.isEmpty || a.contains ex.leanFile then a else a ++ [ex.leanFile]) eAcc
    (m1, e1)
  for ar in sys.roles do
    let (m0, e0) := collectSlot ar.commonSystemPrompt mods examplePaths
    mods := m0
    examplePaths := e0
    for pkg in ar.mountedPkgs do
      let (m1, e1) := collectSlot pkg.prompt mods examplePaths
      mods := m1
      examplePaths := e1
      for tb in pkg.toolBindings do
        mods := addMod tb.decl.moduleName mods
      for md in pkg.modelDecls do
        mods := addMod md.moduleName mods
      for gt in pkg.compileTimeGates do
        mods := addMod gt.moduleName mods
      if let some ms := pkg.mathSys? then
        mods := addMod ms.mathSystemDecl.moduleName mods
        for hl in ms.highlightedDecls do
          mods := addMod hl.moduleName mods
  for exRel in examplePaths do
    if let some resolved ← resolveProfileRefPath? ws profileFile exRel then
      let exSrc ← IO.FS.readFile resolved
      let exMod := extractDeclaredModName resolved exSrc
      mods := if mods.contains exMod then mods else mods ++ [exMod]
      let canonPath := ws / modNameToRelPath exMod "lean"
      let sameAsCanon ←
        if ← canonPath.pathExists then
          pure ((← IO.FS.realPath canonPath) == resolved)
        else pure false
      if !sameAsCanon then
        dynPairs := dynPairs ++ [(exMod, resolved)]
    else
      throw (IO.userError s!"MISSING_VERIFIED_EXAMPLE_FILE: `{exRel}` not found")
  return (mods, dynPairs)

/-- Clean up any temporary dynamic `.olean` build directory created during `loadProfileAndEnv`. -/
def cleanupLoadedEnv (loaded : LoadedProfileEnv) : IO Unit := do
  if let some d := loaded.dynWorkDir? then
    try
      if ← d.pathExists then
        IO.FS.removeDirAll d
    catch _ => pure ()

private def evalCertifiedRecipeSystem (env : Environment) (fileName : String) (decl : Name) :
    IO AssembledSystem := do
  let opts : Options := ({} : Options).set `maxHeartbeats (400000 : Nat)
  let ctx : Core.Context := {
    fileName      := fileName
    fileMap       := default
    options       := opts
    maxHeartbeats := Core.getMaxHeartbeats opts
    maxRecDepth   := 4096
  }
  let act : MetaM AssembledSystem := do
    let projExpr ← Meta.mkAppM ``CertifiedSystemRecipe.extractSystem #[mkConst decl]
    unsafe Meta.evalExpr AssembledSystem (mkConst ``AssembledSystem) projExpr
  let (sys, _) ← (act.run' {} {}).toIO ctx { env := env }
  return sys

/-- Load `profileFile`, evaluate `CertifiedSystemRecipe` / `AssembledSystem` (or legacy `SystemProfile`),
    dynamically compile/import all referenced `DeclRef`, `VerifiedExampleRef`, and `worldPreludeFiles`
    modules, and return a ready `LoadedProfileEnv`. -/
def loadProfileAndEnv (ws : FilePath) (profileFileArg : FilePath) (profileDeclStr : String)
    (extraSrcDirs : List FilePath := []) (extraLeanFiles : List FilePath := []) :
    IO LoadedProfileEnv := do
  Lojita.Kernel.initKernelLimits 64 16384
  let task ← IO.asTask (prio := .dedicated) do
    let tcRoot ← discoverToolchainRoot ws
    let profileFile ←
      if profileFileArg.isAbsolute then IO.FS.realPath profileFileArg
      else if ← profileFileArg.pathExists then IO.FS.realPath profileFileArg
      else IO.FS.realPath (ws / profileFileArg)
    unless ← profileFile.pathExists do
      throw (IO.userError s!"PROFILE_FILE_NOT_FOUND: {profileFile}")
    let profSrc ← IO.FS.readFile profileFile
    let profileModName := extractDeclaredModName profileFile profSrc
    let profileDecl := parseDotName profileDeclStr

    let pid ← IO.Process.getPID
    let ts ← IO.monoNanosNow
    let dynWorkDir := ws / ".lake" / "build" / "lojitasys-dyn" / s!"asm-{pid}-{ts}"
    let dynBuildDir := dynWorkDir / "olean"
    let dynStageDir := dynWorkDir / "src"

    let mut dynMap : Std.HashMap Name FilePath := {}
    let canonicalWsPath := ws / modNameToRelPath profileModName "lean"
    let isCanonicalWs ←
      if ← canonicalWsPath.pathExists then
        pure ((← IO.FS.realPath canonicalWsPath) == profileFile)
      else pure false
    if !isCanonicalWs then
      dynMap := dynMap.insert profileModName profileFile
      if let some pDir := profileFile.parent then
        dynMap ← registerDirLeanFiles pDir dynMap
    for d in extraSrcDirs do
      let dAbs := if d.isAbsolute then d else ws / d
      dynMap ← registerDirLeanFiles dAbs dynMap
    for f in extraLeanFiles do
      let fAbs ← if f.isAbsolute then IO.FS.realPath f else IO.FS.realPath (ws / f)
      if ← fAbs.pathExists then
        let fSrc ← IO.FS.readFile fAbs
        dynMap := dynMap.insert (extractDeclaredModName fAbs fSrc) fAbs

    -- Pass 1: Compile and import the recipe/profile module itself
    ensureOleansForRoots ws tcRoot dynBuildDir dynStageDir dynMap [profileModName]
    let sp ← computeSearchPaths ws tcRoot [dynBuildDir]
    Lean.searchPathRef.set sp
    unsafe Lean.enableInitializersExecution
    let env1 ← Lean.importModules #[{ module := profileModName }] {} (trustLevel := 0) (loadExts := true)
    let some declInfo := env1.find? profileDecl
      | throw (IO.userError s!"UNKNOWN_PROFILE_DECL: `{profileDeclStr}` not found in `{profileModName}`")

    let (prof, assembledSys?) ←
      if declInfo.type.isConstOf ``CertifiedSystemRecipe then do
        let sys ← evalCertifiedRecipeSystem env1 profileFile.toString profileDecl
        let p ← IO.ofExcept (lowerAssembledSystemToProfile sys |>.mapError IO.userError)
        pure (p, some sys)
      else if declInfo.type.isConstOf ``AssembledSystem then do
        let sys ← IO.ofExcept <|
          unsafe env1.evalConstCheck AssembledSystem Options.empty ``AssembledSystem profileDecl
        let p ← IO.ofExcept (lowerAssembledSystemToProfile sys |>.mapError IO.userError)
        pure (p, some sys)
      else do
        let p ← IO.ofExcept <|
          unsafe env1.evalConstCheck SystemProfile Options.empty
            ``LojitaSys.Component.Profile.SystemProfile profileDecl
        pure (p, none)

    -- Register any dynamic worldPreludeFiles / objServiceSpecs referenced by the evaluated profile
    for r in prof.roles do
      for wp in r.objectEnv.mathSys.worldPreludeFiles ++ r.objectEnv.objServiceSpecs do
        if wp.endsWith ".lean" then
          if let some resolved ← resolveProfileRefPath? ws profileFile wp then
            let wSrc ← IO.FS.readFile resolved
            let wMod := extractDeclaredModName resolved wSrc
            let canonPath := ws / modNameToRelPath wMod "lean"
            let sameAsCanon ←
              if ← canonPath.pathExists then
                pure ((← IO.FS.realPath canonPath) == resolved)
              else pure false
            if !sameAsCanon then
              dynMap := dynMap.insert wMod resolved
              if let some wDir := resolved.parent then
                dynMap ← registerDirLeanFiles wDir dynMap

    let mut extraSysMods : List Name := []
    if let some sys := assembledSys? then
      let (eMods, eDyn) ← collectAssembledExtraModules ws profileFile sys
      extraSysMods := eMods
      for (mName, mPath) in eDyn do
        dynMap := dynMap.insert mName mPath

    -- Pass 2: Compile any missing/stale `.olean`s for ALL referenced modules
    let baseMods := collectProfileDeclRefModules prof
    let mergedMods := extraSysMods.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) baseMods
    let allRoots :=
      if mergedMods.contains profileModName then mergedMods else profileModName :: mergedMods
    ensureOleansForRoots ws tcRoot dynBuildDir dynStageDir dynMap allRoots

    let sp2 ← computeSearchPaths ws tcRoot [dynBuildDir]
    Lean.searchPathRef.set sp2
    let alreadyLoaded := allRoots.all fun m => (env1.getModuleIdx? m).isSome
    let env2 ←
      if alreadyLoaded then
        pure env1
      else do
        unsafe Lean.enableInitializersExecution
        let importArr : Array Import := allRoots.toArray.map fun m => { module := m }
        Lean.importModules importArr {} (trustLevel := 0) (loadExts := true)
    return {
      workspace      := ws
      toolchainRoot  := tcRoot
      searchPaths    := sp2
      profileFile    := profileFile
      profileModName := profileModName
      profileDecl    := profileDecl
      profile        := prof
      assembledSys?  := assembledSys?
      env            := env2
      dynFileMap     := dynMap
      dynWorkDir?    := some dynWorkDir
    }
  IO.ofExcept (← IO.wait task)

end LojitaAssembler.EnvLoader
