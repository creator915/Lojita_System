import Lean
import Lojita.Kernel.KernelLimits
import LojitaSys.Component.Profile

namespace LojitaAssembler.EnvLoader
open Lean System LojitaSys.Component.Profile

/-- Result of loading a `SystemProfile` and importing all referenced `DeclRef` modules into a `Lean.Environment`. -/
structure LoadedProfileEnv where
  workspace      : FilePath
  toolchainRoot  : FilePath
  searchPaths    : List FilePath
  profileFile    : FilePath
  profileModName : Name
  profileDecl    : Name
  profile        : SystemProfile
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

/-- Compile any missing or stale `.olean`s in topological order for `roots`
    (static workspace modules go to `.lake/build/lojitasys/`, dynamic files go to `dynBuildDir`). -/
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

/-- Resolve a path referenced in `worldPreludeFiles` / `objServiceSpecs` relative to workspace or profile/node dirs. -/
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

/-- Clean up any temporary dynamic `.olean` build directory created during `loadProfileAndEnv`. -/
def cleanupLoadedEnv (loaded : LoadedProfileEnv) : IO Unit := do
  if let some d := loaded.dynWorkDir? then
    try
      if ← d.pathExists then
        IO.FS.removeDirAll d
    catch _ => pure ()

/-- Load `profileFile`, evaluate `profileDeclName : SystemProfile`, dynamically compile/import all
    referenced `DeclRef` and `worldPreludeFiles` modules, and return a ready `LoadedProfileEnv`. -/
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

    -- Index any extra source dirs / extra lean files and dynamic profile file (if not at canonical ws path)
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

    -- Pass 1: Compile and import the profile module itself so we can evaluate `SystemProfile`
    ensureOleansForRoots ws tcRoot dynBuildDir dynStageDir dynMap [profileModName]
    let sp ← computeSearchPaths ws tcRoot [dynBuildDir]
    Lean.searchPathRef.set sp
    unsafe Lean.enableInitializersExecution
    let env1 ← Lean.importModules #[{ module := profileModName }] {} (trustLevel := 0) (loadExts := true)
    let prof : SystemProfile ← IO.ofExcept <|
      unsafe env1.evalConstCheck SystemProfile Options.empty
        ``LojitaSys.Component.Profile.SystemProfile profileDecl

    -- Register any dynamic worldPreludeFiles / objServiceSpecs referenced by the evaluated profile!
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

    -- Pass 2: Compile any missing/stale `.olean`s for ALL `DeclRef.moduleName`s in the profile
    let declMods := collectProfileDeclRefModules prof
    let allRoots :=
      if declMods.contains profileModName then declMods else profileModName :: declMods
    ensureOleansForRoots ws tcRoot dynBuildDir dynStageDir dynMap allRoots

    -- Import the unified reflection Environment covering profile + all referenced DeclRef modules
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
      env            := env2
      dynFileMap     := dynMap
      dynWorkDir?    := some dynWorkDir
    }
  IO.ofExcept (← IO.wait task)

end LojitaAssembler.EnvLoader
