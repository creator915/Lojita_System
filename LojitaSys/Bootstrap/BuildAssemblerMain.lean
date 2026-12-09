import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor

namespace LojitaSys.Bootstrap.BuildAssemblerMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

/-
  Verified Ownership / Frozen-IO Bootstrap Builder (`LojitaSys.Bootstrap.BuildAssemblerMain`)
  100% pure closed-world Lean 4 (`0 import Lean`, `0 import Mathlib`, `0 IO.*`, `0 partial`, `0 sorry`).
  Compiles local `Ownership`/`LojitaKernel`/`LojitaSys`/`LojitaAssembler` modules in topological DAG order
  via `PolyOp.acquire (.spawnChild ...)` + `childReap` (incremental `stat` mtime caching) and atomically
  links `.lojita/lojita-assembler` using `<toolchain>/bin/leanc` + `PolyOp.mutate (.graph (.rename ...))`.
-/

private def hIo    : .fdIoCap   ∈ CoreCaps := .head _
private def hFs    : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hNet   : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
private def hClock : .clockCap  ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def hEnv   : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hProc  : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def eitherMachine {Δ : List Cap} {S₁ S₂ A : Type} :
    PosixMachine Δ S₁ A ⊕ PosixMachine Δ S₂ A → PosixMachine Δ (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inl s'))
          | .inr a  => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun
          | .inl s' => .pure (.inl (.inr s'))
          | .inr a  => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def loopMachine {Δ : List Cap} {S A B : Type}
    (init : A) (body : A → PosixMachine Δ S (A ⊕ B)) :
    PosixMachine Δ (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

/- ## 1. Pure Byte, Path, Env, and Lean Import-Header Utilities -/

private def ascii (s : String) : Bytes := s.toUTF8.data.toList

private def natBytes (n : Nat) : Bytes := ascii (toString n)

private def isWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

private def trimL : Bytes → Bytes
  | [] => []
  | b :: bs => if isWs b then trimL bs else b :: bs

private def trim (bs : Bytes) : Bytes :=
  (trimL (trimL bs).reverse).reverse

private def hasPrefix (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

private def endsWith (suf xs : Bytes) : Bool :=
  hasPrefix suf.reverse xs.reverse

private def splitByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    let rest := splitByte sep bs
    if b == sep then [] :: rest
    else match rest with
      | [] => [[b]]
      | r :: rs => (b :: r) :: rs

private def joinSep (sep : UInt8) (xs : List Bytes) : Bytes :=
  xs.foldl (fun acc x =>
    if x.isEmpty then acc
    else if acc.isEmpty then x
    else acc ++ [sep] ++ x) []

private def joinPath (dir name : Bytes) : Bytes :=
  if dir.isEmpty then name
  else if name.head? == some 47 then name
  else if dir.getLast? == some 47 then dir ++ name
  else dir ++ [47] ++ name

private def resolveAbs (base p : Bytes) : Bytes :=
  if p.isEmpty then base
  else if p.head? == some 47 then p
  else joinPath base p

private def parentDir (p : Bytes) : Bytes :=
  let rev := p.reverse
  let dropped := rev.dropWhile (fun b => b != 47)
  match dropped with
  | [] => [46]
  | [_] => [47]
  | _ :: rest => rest.reverse

private def dropLeanExt (p : Bytes) : Bytes :=
  if endsWith (ascii ".lean") p then
    (p.reverse.drop 5).reverse
  else p

private def modToRelNoExt (modName : Bytes) : Bytes :=
  modName.map (fun b => if b == 46 then 47 else b)

private def relLeanToModName (relPath : Bytes) : Bytes :=
  (dropLeanExt relPath).map (fun b => if b == 47 then 46 else b)

private def stripPrefixSlash (root full : Bytes) : Bytes :=
  let pre := if root.getLast? == some 47 then root else root ++ [47]
  if hasPrefix pre full then full.drop pre.length else full

private def lookupEnv (env : List (Bytes × Bytes)) (k : String) : Bytes :=
  let kb := ascii k
  match env.find? (fun p => p.1 == kb) with
  | some (_, v) => v
  | none => []

private def upsertEnv (env : List (Bytes × Bytes)) (k v : Bytes) : List (Bytes × Bytes) :=
  (k, v) :: env.filter (fun p => p.1 != k)

private def sanitizeToolchain (raw : Bytes) : Bytes :=
  let t := trim raw
  let rec go : Bytes → Bytes → Bytes
    | [], acc => acc.reverse
    | 47 :: rest, acc => go rest (45 :: 45 :: acc)       -- '/' -> "--"
    | 58 :: rest, acc => go rest (45 :: 45 :: 45 :: acc) -- ':' -> "---"
    | b :: rest, acc => go rest (b :: acc)
  go t []

private def isIdentByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  b == 95 || b == 46 || b == 39

private def stripLeadingCommentState (depth : Nat) : Bytes → Nat × Bytes
  | [] => (depth, [])
  | 47 :: 45 :: rest => stripLeadingCommentState (depth + 1) rest
  | 45 :: 47 :: rest =>
    if depth > 0 then stripLeadingCommentState (depth - 1) rest
    else (0, 45 :: 47 :: rest)
  | b :: rest =>
    if depth > 0 then stripLeadingCommentState depth rest
    else (0, b :: rest)

private def parseImportToken (line : Bytes) : Option Bytes :=
  let t0 := trim line
  let t1 := if hasPrefix (ascii "public ") t0 then trim (t0.drop 7)
            else if hasPrefix (ascii "private ") t0 then trim (t0.drop 8)
            else t0
  let t2 := if hasPrefix (ascii "meta ") t1 then trim (t1.drop 5) else t1
  if hasPrefix (ascii "import ") t2 then
    let r0 := trim (t2.drop 7)
    let r1 := if hasPrefix (ascii "all ") r0 then trim (r0.drop 4) else r0
    let tok := r1.takeWhile isIdentByte
    if tok.isEmpty then none else some tok
  else none

private def dedupBytes (xs : List Bytes) : List Bytes :=
  let rec go : List Bytes → List Bytes → List Bytes
    | [], acc => acc.reverse
    | x :: rest, acc =>
      if acc.contains x then go rest acc else go rest (x :: acc)
  go xs []

/-- Parse the leading `import ...` header of a Lean 4 source file. -/
private def parseLeanImports (raw : Bytes) : List Bytes :=
  let lines := splitByte 10 raw
  let rec go (depth : Nat) : List Bytes → List Bytes → List Bytes
    | [], acc => dedupBytes acc.reverse
    | line :: rest, acc =>
      let (d', rem) := stripLeadingCommentState depth line
      let t := trim rem
      if d' > 0 then
        go d' rest acc
      else if t.isEmpty || hasPrefix (ascii "--") t then
        go 0 rest acc
      else if t == ascii "module" || t == ascii "prelude" then
        go 0 rest acc
      else
        match parseImportToken t with
        | some modName => go 0 rest (modName :: acc)
        | none => dedupBytes acc.reverse
  go 0 lines []

/- ## 2. CLI Options & Data Structures -/

private structure BuildCfg where
  workspace   : Bytes := []
  rootDir     : Bytes := []
  buildDir    : Bytes := []
  outBin      : Bytes := []
  mainRel     : Bytes := ascii "LojitaAssembler/Main.lean"
  toolchain   : Bytes := []
  targets     : List Bytes := []
  oleanOnly   : Bool := false
  noScanSys   : Bool := false
  force       : Bool := false
  showHelp    : Bool := false
  deriving Repr, DecidableEq, Inhabited

private def parseCliArgsAux (cfg : BuildCfg) : List Bytes → Except Bytes BuildCfg
  | [] => .ok { cfg with targets := cfg.targets.reverse }
  | flag :: rest =>
    if flag == ascii "--help" || flag == ascii "-h" then
      .ok { cfg with showHelp := true }
    else if flag == ascii "--olean-only" then
      parseCliArgsAux { cfg with oleanOnly := true } rest
    else if flag == ascii "--no-scan-sys" then
      parseCliArgsAux { cfg with noScanSys := true } rest
    else if flag == ascii "--force" then
      parseCliArgsAux { cfg with force := true } rest
    else if flag == ascii "--workspace" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with workspace := v } tl
      | [] => .error (ascii "MISSING_VALUE: --workspace")
    else if flag == ascii "--root" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with rootDir := v } tl
      | [] => .error (ascii "MISSING_VALUE: --root")
    else if flag == ascii "--build-dir" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with buildDir := v } tl
      | [] => .error (ascii "MISSING_VALUE: --build-dir")
    else if flag == ascii "--out" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with outBin := v } tl
      | [] => .error (ascii "MISSING_VALUE: --out")
    else if flag == ascii "--main" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with mainRel := v } tl
      | [] => .error (ascii "MISSING_VALUE: --main")
    else if flag == ascii "--toolchain" then
      match rest with
      | v :: tl => parseCliArgsAux { cfg with toolchain := v } tl
      | [] => .error (ascii "MISSING_VALUE: --toolchain")
    else if hasPrefix (ascii "--") flag then
      .error (ascii "UNKNOWN_FLAG: " ++ flag)
    else
      parseCliArgsAux { cfg with targets := flag :: cfg.targets } rest

private structure ResolvedEnv where
  workspace   : Bytes
  rootDir     : Bytes
  buildDir    : Bytes
  outBin      : Bytes
  mainRel     : Bytes
  toolchain   : Bytes
  leanBin     : Bytes
  leancBin    : Bytes
  ccBin       : Bytes
  tcInclude   : Bytes
  tcLibLean   : Bytes
  childEnv    : List (Bytes × Bytes)
  targets     : List Bytes
  oleanOnly   : Bool
  noScanSys   : Bool
  force       : Bool
  deriving Repr, DecidableEq, Inhabited

private structure ModNode where
  modName   : Bytes
  relPath   : Bytes
  localDeps : List Bytes
  needsObj  : Bool
  deriving Repr, DecidableEq, Inhabited

private structure BuiltInfo where
  modName     : Bytes
  oleanMtime  : Nat
  objMtime    : Nat
  rebuilt     : Bool
  deriving Repr, DecidableEq, Inhabited

private inductive DfsFrame where
  | enter  (modName relPath : Bytes)
  | finish (modName relPath : Bytes) (localDeps : List Bytes)
  deriving Repr, DecidableEq, Inhabited

/- ## 3. Frozen-IO Primitives (`stat`, `spawnChild`, `childReap`, `readDir`) -/

private def writeFdMachine (fd : Fd) (bs : Bytes) :=
  (writeAll hIo { fd := fd, remaining := bs }).map fun _ => ()

private def writeStdout (bs : Bytes) := writeFdMachine 1 bs
private def writeStderr (bs : Bytes) := writeFdMachine 2 bs

private def statPathFree (p : Bytes) : FreeSys CoreCaps (Option StatObs) := do
  let r : Ret StatObs ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
  match r with
  | .ok st => return some st
  | _ => return none

private def existsPathFree (p : Bytes) : FreeSys CoreCaps Bool := do
  let st? ← statPathFree p
  return st?.isSome

private def getMtimeFree (p : Bytes) : FreeSys CoreCaps (Option Nat) := do
  let st? ← statPathFree p
  return st?.map (·.mtimeNs)

private def clockStampFree : FreeSys CoreCaps Bytes := do
  let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  match r with
  | .ok n => return natBytes n
  | _ => return ascii "0"

private def runChildCaptureMachine (program : Bytes) (argv : List Bytes)
    (workDir : Bytes) (envOverride? : Option (List (Bytes × Bytes))) :=
  let spawnAct : FreeSys CoreCaps (Except Bytes (Fd × Fd)) := do
    let spRes ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    match spRes with
    | .err _ | .wouldBlock _ => return .error (ascii "SOCKETPAIR_FAILED")
    | .ok (parentFd, childOutFd) =>
      let nullFlags : OpenFlags := { access := .readOnly, cloexec := true }
      let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (ascii "/dev/null") nullFlags 0)).toSys hFs
      match nullRes with
      | .ok nullFd =>
        let spec : SpawnSpec := {
          program         := program
          argv            := program :: argv
          envOverride     := envOverride?
          cwd             := some workDir
          fdMap           := [(nullFd, 0), (childOutFd, 1), (childOutFd, 2)]
          newProcessGroup := true
        }
        let chRes ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← FreeSys.call (PolyOp.release (.fd nullFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIo
        match chRes with
        | .ok cfd => return .ok (cfd, parentFd)
        | _ =>
          let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
          return .error (ascii "SPAWN_FAILED: " ++ program)
      | _ =>
        let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
        let _ ← FreeSys.call (PolyOp.release (.fd childOutFd)).toSys hIo
        return .error (ascii "OPEN_DEVNULL_FAILED")
  (PosixMachine.ofFree spawnAct).bind fun sRes =>
    PosixMachine.doneOr (A := Except Bytes (Nat × Bytes)) <|
      match sRes with
      | .error e => .inl (.error e)
      | .ok (cfd, parentFd) =>
        .inr <|
          (readAll hIo { fd := parentFd }).bind fun (rRes, _) =>
            PosixMachine.ofFree (A := Except Bytes (Nat × Bytes)) do
              let reapRes : Ret (Option ChildReap) ←
                FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
              let _ ← FreeSys.call (PolyOp.release (.fd cfd)).toSys hIo
              let _ ← FreeSys.call (PolyOp.release (.fd parentFd)).toSys hIo
              let rc : Nat :=
                match reapRes with
                | .ok (some cr) =>
                  match cr.status with
                  | .exited c => c
                  | .signaled s => 128 + s
                | _ => 1
              let out := match rRes with | .ok bs => bs | _ => []
              return .ok (rc, out)

/- ## 4. Dynamic Workspace, Toolchain, and `.lake/packages` Discovery -/

private def resolveWorkspaceFree (cwd : Bytes) (env : List (Bytes × Bytes)) (cfgWs : Bytes) :
    FreeSys CoreCaps Bytes := do
  if !cfgWs.isEmpty then
    return resolveAbs cwd cfgWs
  else
    let envWs := lookupEnv env "LOJITA_WORKSPACE"
    if !envWs.isEmpty then
      return resolveAbs cwd envWs
    else
      if ← existsPathFree (joinPath cwd (ascii "lean-toolchain")) then
        return cwd
      else
        let sub := joinPath cwd (ascii "lojita-slim-exp")
        if ← existsPathFree (joinPath sub (ascii "lean-toolchain")) then
          return sub
        else
          return cwd

private def findExistingToolchainFree : List Bytes → FreeSys CoreCaps (Option Bytes)
  | [] => return none
  | cand :: rest => do
    if cand.isEmpty then
      findExistingToolchainFree rest
    else
      if ← existsPathFree (joinPath cand (ascii "bin/lean")) then
        return some cand
      else
        findExistingToolchainFree rest

private def discoverToolchainMachine (ws : Bytes) (env : List (Bytes × Bytes)) (override : Bytes) :=
  (FsLib.readFileAll hIo hFs (joinPath ws (ascii "lean-toolchain"))).bind fun tcRes =>
    PosixMachine.ofFree (A := Except Bytes Bytes) do
      let tcSan :=
        match tcRes with
        | .ok bs => sanitizeToolchain bs
        | _ => ascii "leanprover--lean4---v4.36.0"
      let envTc := lookupEnv env "LEAN_TOOLCHAIN_ROOT"
      let home := lookupEnv env "HOME"
      let homeCand := if home.isEmpty then [] else joinPath home (ascii ".elan/toolchains/" ++ tcSan)
      let rootCand := joinPath (ascii "/root/.elan/toolchains") tcSan
      let cands := [override, envTc, homeCand, rootCand]
      match ← findExistingToolchainFree cands with
      | some tc => return .ok tc
      | none => return .error (ascii "TOOLCHAIN_NOT_FOUND (checked LEAN_TOOLCHAIN_ROOT and .elan/toolchains/" ++ tcSan ++ ascii ")")

private def collectPkgLeanDirsFree (pkgsDir : Bytes) : List DirEntry → FreeSys CoreCaps (List Bytes)
  | [] => return []
  | e :: rest => do
    let tl ← collectPkgLeanDirsFree pkgsDir rest
    if e.kind == .directory then
      let leanLib := joinPath (joinPath pkgsDir e.name) (ascii ".lake/build/lib/lean")
      if ← existsPathFree leanLib then return leanLib :: tl else return tl
    else
      return tl

private def discoverPkgPathsMachine (ws : Bytes) :=
  let pkgsDir := joinPath ws (ascii ".lake/packages")
  (FsLib.readDir hIo hFs pkgsDir).bind fun dRes =>
    PosixMachine.ofFree (A := List Bytes) do
      match dRes with
      | .ok entries => collectPkgLeanDirsFree pkgsDir entries
      | _ => return []

private def resolveEnvMachine (cfg : BuildCfg) :=
  let initFree : FreeSys CoreCaps (Bytes × List (Bytes × Bytes)) := do
    let cwdRes : Ret Bytes ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match cwdRes with | .ok p => p | _ => ascii "."
    let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let env := match envRes with | .ok xs => xs | _ => []
    return (cwd, env)
  (PosixMachine.ofFree initFree).bind fun (cwd, env) =>
    (PosixMachine.ofFree (resolveWorkspaceFree cwd env cfg.workspace)).bind fun ws =>
      (discoverToolchainMachine ws env cfg.toolchain).bind fun tcRes =>
        PosixMachine.doneOr (A := Except Bytes ResolvedEnv) <|
          match tcRes with
          | .error e => .inl (.error e)
          | .ok tc =>
            .inr <|
              (discoverPkgPathsMachine ws).map fun pkgPaths =>
                let rootDir := if cfg.rootDir.isEmpty then ws else resolveAbs ws cfg.rootDir
                let buildDir := if cfg.buildDir.isEmpty then joinPath ws (ascii ".lake/build/lojitasys") else resolveAbs ws cfg.buildDir
                let outBin := if cfg.outBin.isEmpty then joinPath ws (ascii ".lojita/lojita-assembler") else resolveAbs ws cfg.outBin
                let tcBin := joinPath tc (ascii "bin")
                let tcLibLean := joinPath tc (ascii "lib/lean")
                let tcInc := joinPath tc (ascii "include")
                let leanPaths :=
                  [buildDir, joinPath ws (ascii ".lake/build/lib/lean")] ++ pkgPaths ++ [tcLibLean]
                let oldPath := lookupEnv env "PATH"
                let newPath := joinSep 58 [tcBin, ascii "/usr/bin", ascii "/bin", oldPath]
                let env1 := upsertEnv env (ascii "LEAN_PATH") (joinSep 58 leanPaths)
                let env2 := upsertEnv env1 (ascii "PATH") newPath
                let env3 := upsertEnv env2 (ascii "LOJITA_WORKSPACE") ws
                .ok {
                  workspace := ws
                  rootDir   := rootDir
                  buildDir  := buildDir
                  outBin    := outBin
                  mainRel   := cfg.mainRel
                  toolchain := tc
                  leanBin   := joinPath tcBin (ascii "lean")
                  leancBin  := joinPath tcBin (ascii "leanc")
                  ccBin     := ascii "/usr/bin/cc"
                  tcInclude := tcInc
                  tcLibLean := tcLibLean
                  childEnv  := env3
                  targets   := cfg.targets
                  oleanOnly := cfg.oleanOnly
                  noScanSys := cfg.noScanSys
                  force     := cfg.force
                }

/- ## 5. Recursive `.lean` Scanner & Dynamic Topological Import-DAG Discovery -/

private def scanLeanDirMachine (rootDir startSubDir : Bytes) :=
  let startAbs := joinPath rootDir startSubDir
  let StepOut := (List Bytes × List Bytes) ⊕ List Bytes
  loopMachine ([startAbs], ([] : List Bytes)) fun (stack, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match stack with
      | [] => .inl (.inr acc.reverse)
      | dir :: rest =>
        .inr <|
          (FsLib.readDir hIo hFs dir).map fun dRes =>
            match dRes with
            | .ok entries =>
              let subDirs := entries.filterMap fun e =>
                if e.kind == .directory then some (joinPath dir e.name) else none
              let files := entries.filterMap fun e =>
                if e.kind == .regular && endsWith (ascii ".lean") e.name then
                  some (stripPrefixSlash rootDir (joinPath dir e.name))
                else none
              Sum.inl (subDirs ++ rest, files.reverse ++ acc)
            | _ => Sum.inl (rest, acc)

private def isLocalModFree (ws rootDir modName : Bytes) : FreeSys CoreCaps (Option Bytes) := do
  let relNoExt := modToRelNoExt modName
  let prebuilt := joinPath (joinPath ws (ascii ".lake/build/lib/lean")) (relNoExt ++ ascii ".olean")
  if ← existsPathFree prebuilt then
    return none
  else
    let relLean := relNoExt ++ ascii ".lean"
    if ← existsPathFree (joinPath rootDir relLean) then
      return some relLean
    else
      return none

private def resolveLocalImportsFree (ws rootDir : Bytes) :
    List Bytes → FreeSys CoreCaps (List (Bytes × Bytes))
  | [] => return []
  | imp :: rest => do
    let tl ← resolveLocalImportsFree ws rootDir rest
    match ← isLocalModFree ws rootDir imp with
    | some relPath => return (imp, relPath) :: tl
    | none => return tl

private def discoverDagMachine (ws rootDir : Bytes) (seedRelPaths : List Bytes)
    (initVisited : List Bytes) (markNeedsObj : Bool) :=
  let initStack : List DfsFrame := seedRelPaths.map fun rp =>
    DfsFrame.enter (relLeanToModName rp) rp
  let State := List DfsFrame × List Bytes × List Bytes × List ModNode
  let StepOut := State ⊕ Except Bytes (List ModNode)
  loopMachine (initStack, initVisited, ([] : List Bytes), ([] : List ModNode)) fun (stack, visited, inProg, acc) =>
    PosixMachine.doneOr (A := StepOut) <|
      match stack with
      | [] => .inl (.inr (.ok acc.reverse))
      | (.finish modName relPath localDeps) :: rest =>
        let inProg' := inProg.filter (fun m => m != modName)
        if visited.contains modName then
          .inl (.inl (rest, visited, inProg', acc))
        else
          let node : ModNode := { modName, relPath, localDeps, needsObj := markNeedsObj }
          .inl (.inl (rest, modName :: visited, inProg', node :: acc))
      | (.enter modName relPath) :: rest =>
        if visited.contains modName then
          .inl (.inl (rest, visited, inProg, acc))
        else if inProg.contains modName then
          .inl (.inr (.error (ascii "IMPORT_CYCLE: " ++ modName)))
        else
          let fullPath := joinPath rootDir relPath
          .inr <|
            (FsLib.readFileAll hIo hFs fullPath).bind fun rRes =>
              PosixMachine.doneOr (A := StepOut) <|
                match rRes with
                | .ok raw =>
                  let imps := parseLeanImports raw
                  .inr <|
                    PosixMachine.ofFree (A := StepOut) do
                      let localPairs ← resolveLocalImportsFree ws rootDir imps
                      let localNames := localPairs.map Prod.fst
                      let childFrames := localPairs.map fun (m, rp) => DfsFrame.enter m rp
                      let nextStack := childFrames ++ (DfsFrame.finish modName relPath localNames :: rest)
                      return .inl (nextStack, visited, modName :: inProg, acc)
                | _ => .inl (.inr (.error (ascii "READ_SOURCE_FAILED: " ++ fullPath)))

/- ## 6. Incremental `.olean` / `.c` / `.o` Compiler & Atomic `leanc` Linker -/

private def lookupBuilt (tbl : List BuiltInfo) (modName : Bytes) : Option BuiltInfo :=
  tbl.find? (fun b => b.modName == modName)

private def depsSummary (tbl : List BuiltInfo) (deps : List Bytes) : Nat × Bool :=
  deps.foldl (fun (maxM, anyReb) d =>
    match lookupBuilt tbl d with
    | some b => (max maxM b.oleanMtime, anyReb || b.rebuilt)
    | none => (maxM, anyReb)) (0, false)

private def compileOneModuleMachine (renv : ResolvedEnv) (node : ModNode) (tbl : List BuiltInfo) :=
  let srcPath := joinPath renv.rootDir node.relPath
  let relNoExt := dropLeanExt node.relPath
  let oleanPath := joinPath renv.buildDir (relNoExt ++ ascii ".olean")
  let cPath := joinPath renv.buildDir (relNoExt ++ ascii ".c")
  let objPath := joinPath renv.buildDir (relNoExt ++ ascii ".o")
  let (maxDepMtime, anyDepReb) := depsSummary tbl node.localDeps
  let checkStat : FreeSys CoreCaps (Except Bytes (Option BuiltInfo)) := do
    match ← getMtimeFree srcPath with
    | none => return .error (ascii "MISSING_SOURCE: " ++ srcPath)
    | some srcM =>
      if renv.force || anyDepReb then
        return .ok none
      else
        match ← getMtimeFree oleanPath with
        | none => return .ok none
        | some olM =>
          if olM < srcM || olM < maxDepMtime then
            return .ok none
          else if !node.needsObj then
            return .ok (some { modName := node.modName, oleanMtime := olM, objMtime := 0, rebuilt := false })
          else
            match ← getMtimeFree objPath with
            | none => return .ok none
            | some obM =>
              if obM < olM || obM < srcM then return .ok none
              else return .ok (some { modName := node.modName, oleanMtime := olM, objMtime := obM, rebuilt := false })
  (PosixMachine.ofFree checkStat).bind fun stRes =>
    PosixMachine.doneOr (A := Except Bytes BuiltInfo) <|
      match stRes with
      | .error e => .inl (.error e)
      | .ok (some cached) =>
        .inr <|
          eitherMachine <| .inl <|
            (writeStdout (ascii "[SKIP] " ++ node.modName ++ [10])).map fun () => .ok cached
      | .ok none =>
        .inr <|
          eitherMachine <| .inr <|
            (FsLib.mkdirP hFs (parentDir oleanPath) 0o755).bind fun _ =>
              let leanArgs :=
                if node.needsObj then
                  [ascii "-R", renv.rootDir, ascii "-o", oleanPath, ascii "-c", cPath, srcPath]
                else
                  [ascii "-R", renv.rootDir, ascii "-o", oleanPath, srcPath]
              (runChildCaptureMachine renv.leanBin leanArgs renv.workspace (some renv.childEnv)).bind fun lRes =>
                PosixMachine.doneOr (A := Except Bytes BuiltInfo) <|
                  match lRes with
                  | .error e => .inl (.error (ascii "LEAN_SPAWN_ERR (" ++ node.modName ++ ascii "): " ++ e))
                  | .ok (rc, out) =>
                    if rc != 0 then
                      .inl (.error (ascii "LEAN_COMPILE_FAILED (" ++ node.modName ++ ascii ", rc=" ++ natBytes rc ++ ascii "):\n" ++ out))
                    else if !node.needsObj then
                      .inr <|
                        eitherMachine <| .inl <|
                          (writeStdout (ascii "[OLEAN] " ++ node.modName ++ [10])).bind fun () =>
                            PosixMachine.ofFree (A := Except Bytes BuiltInfo) do
                              let olM := (← getMtimeFree oleanPath).getD 0
                              return .ok { modName := node.modName, oleanMtime := olM, objMtime := 0, rebuilt := true }
                    else
                      let ccArgs := [
                        ascii "-O2",
                        ascii "-I", renv.tcInclude,
                        ascii "-DLEAN_EXPORTING",
                        ascii "-ffp-contract=off",
                        ascii "-fPIC",
                        ascii "-c", cPath,
                        ascii "-o", objPath
                      ]
                      .inr <|
                        eitherMachine <| .inr <|
                          (runChildCaptureMachine renv.ccBin ccArgs renv.workspace (some renv.childEnv)).bind fun cRes =>
                            PosixMachine.doneOr (A := Except Bytes BuiltInfo) <|
                              match cRes with
                              | .error e => .inl (.error (ascii "CC_SPAWN_ERR (" ++ node.modName ++ ascii "): " ++ e))
                              | .ok (crc, cout) =>
                                if crc != 0 then
                                  .inl (.error (ascii "CC_COMPILE_FAILED (" ++ node.modName ++ ascii ", rc=" ++ natBytes crc ++ ascii "):\n" ++ cout))
                                else
                                  .inr <|
                                    (writeStdout (ascii "[BUILT] " ++ node.modName ++ [10])).bind fun () =>
                                      PosixMachine.ofFree (A := Except Bytes BuiltInfo) do
                                        let olM := (← getMtimeFree oleanPath).getD 0
                                        let obM := (← getMtimeFree objPath).getD 0
                                        return .ok { modName := node.modName, oleanMtime := olM, objMtime := obM, rebuilt := true }

private def buildModulesMachine (renv : ResolvedEnv) (nodes : List ModNode) (initTbl : List BuiltInfo) :=
  let State := List ModNode × List BuiltInfo
  let StepOut := State ⊕ Except Bytes (List BuiltInfo)
  loopMachine (nodes, initTbl) fun (rem, tbl) =>
    PosixMachine.doneOr (A := StepOut) <|
      match rem with
      | [] => .inl (.inr (.ok tbl))
      | n :: rest =>
        .inr <|
          (compileOneModuleMachine renv n tbl).map fun r =>
            match r with
            | .ok bi => Sum.inl (rest, bi :: tbl)
            | .error e => Sum.inr (.error e)

private def linkExecutableMachine (renv : ResolvedEnv) (linkNodes : List ModNode) (tbl : List BuiltInfo) :=
  let objPaths := linkNodes.map fun n => joinPath renv.buildDir (dropLeanExt n.relPath ++ ascii ".o")
  let maxObjM := tbl.foldl (fun m b => max m b.objMtime) 0
  let anyReb := linkNodes.any fun n =>
    match lookupBuilt tbl n.modName with
    | some b => b.rebuilt
    | none => true
  let checkNeedLink : FreeSys CoreCaps Bool := do
    if renv.force || anyReb then return true
    else
      match ← getMtimeFree renv.outBin with
      | none => return true
      | some binM => return binM < maxObjM
  (PosixMachine.ofFree checkNeedLink).bind fun needLink =>
    eitherMachine <|
      if !needLink then
        .inl <| (writeStdout (ascii "[SKIP-LINK] " ++ renv.outBin ++ [10])).map fun () => Except.ok ()
      else
        .inr <|
          (FsLib.mkdirP hFs (parentDir renv.outBin) 0o755).bind fun _ =>
            (PosixMachine.ofFree clockStampFree).bind fun stamp =>
              let tmpOut := renv.outBin ++ ascii ".tmp." ++ stamp
              let wsLib := joinPath renv.workspace (ascii ".lake/build/lib")
              let wsLibLean := joinPath renv.workspace (ascii ".lake/build/lib/lean")
              let linkArgs : List Bytes :=
                [ascii "-o", tmpOut] ++ objPaths ++ [
                  ascii "-L", wsLib,
                  ascii "-L", wsLibLean,
                  ascii "-Wl,-rpath," ++ renv.tcLibLean,
                  ascii "-Wl,--start-group",
                  ascii "-llojita_Lojita",
                  ascii "-llojita_LojitaCtx",
                  ascii "-lposix_host",
                  ascii "-leval_guard",
                  ascii "-ltree_cas",
                  ascii "-Wl,--end-group",
                  ascii "-lcrypto",
                  ascii "-rdynamic"
                ]
              (runChildCaptureMachine renv.leancBin linkArgs renv.workspace (some renv.childEnv)).bind fun lRes =>
                PosixMachine.doneOr (A := Except Bytes Unit) <|
                  match lRes with
                  | .error e => .inl (.error (ascii "LEANC_SPAWN_ERR: " ++ e))
                  | .ok (rc, out) =>
                    if rc != 0 then
                      .inr <|
                        eitherMachine <| .inl <|
                          PosixMachine.ofFree (A := Except Bytes Unit) do
                            let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpOut false))).toSys hFs
                            return .error (ascii "LEANC_LINK_FAILED (rc=" ++ natBytes rc ++ ascii "):\n" ++ out)
                    else
                      .inr <|
                        eitherMachine <| .inr <|
                          (PosixMachine.ofFree (A := Except Bytes Unit) do
                            let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none tmpOut) 0o755)).toSys hFs
                            let rn ← FreeSys.call (PolyOp.mutate (.graph (.rename none tmpOut none renv.outBin false false))).toSys hFs
                            match rn with
                            | .ok () => return .ok ()
                            | _ =>
                              let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none tmpOut false))).toSys hFs
                              return .error (ascii "ATOMIC_RENAME_FAILED: " ++ renv.outBin)
                          ).bind fun rRes =>
                            PosixMachine.doneOr (A := Except Bytes Unit) <|
                              match rRes with
                              | .error e => .inl (.error e)
                              | .ok () =>
                                .inr <| (writeStdout (ascii "[LINKED] " ++ renv.outBin ++ [10])).map fun () => .ok ()

/- ## 7. Main Orchestration Machine (`app`) -/

private def usageBytes : Bytes := ascii <|
  "Usage: build-assembler [options] [target1.lean ...]\n" ++
  "  --workspace <dir>  Workspace root (default: LOJITA_WORKSPACE or cwd)\n" ++
  "  --root <dir>       Source root for -R flag (default: workspace)\n" ++
  "  --build-dir <dir>  Output .olean/.c/.o dir (default: <ws>/.lake/build/lojitasys)\n" ++
  "  --out <bin>        Output executable path (default: <ws>/.lojita/lojita-assembler)\n" ++
  "  --main <Mod.lean>  Main Lean file to link (default: LojitaAssembler/Main.lean)\n" ++
  "  --olean-only       Compile .olean files only (no C/link step)\n" ++
  "  --no-scan-sys      Skip auto-scanning LojitaSys/ for extra .olean targets\n" ++
  "  --force            Ignore stat mtime cache and rebuild all modules\n" ++
  "  --toolchain <dir>  Override Lean toolchain directory\n"

private def normalizeTargetRel (rootDir t : Bytes) : Bytes :=
  if t.head? == some 47 then stripPrefixSlash rootDir t else t

private def runBuildPipelineMachine (renv : ResolvedEnv) :=
  eitherMachine <|
    if renv.oleanOnly then
      .inl <|
        let explicitSeeds := renv.targets.map (normalizeTargetRel renv.rootDir)
        (PosixMachine.doneOr (A := List Bytes) <|
          if !explicitSeeds.isEmpty then .inl explicitSeeds
          else .inr (scanLeanDirMachine renv.rootDir (ascii "LojitaSys"))
        ).bind fun seeds =>
          (discoverDagMachine renv.workspace renv.rootDir seeds [] false).bind fun dagRes =>
            PosixMachine.doneOr (A := Except Bytes Unit) <|
              match dagRes with
              | .error e => .inl (.error e)
              | .ok nodes =>
                .inr <|
                  (buildModulesMachine renv nodes []).map fun bRes =>
                    bRes.map fun _ => ()
    else
      .inr <|
        let mainSeed := normalizeTargetRel renv.rootDir renv.mainRel
        (discoverDagMachine renv.workspace renv.rootDir [mainSeed] [] true).bind fun linkDagRes =>
          PosixMachine.doneOr (A := Except Bytes Unit) <|
            match linkDagRes with
            | .error e => .inl (.error e)
            | .ok linkNodes =>
              .inr <|
                (buildModulesMachine renv linkNodes []).bind fun bLinkRes =>
                  PosixMachine.doneOr (A := Except Bytes Unit) <|
                    match bLinkRes with
                    | .error e => .inl (.error e)
                    | .ok tbl1 =>
                      .inr <|
                        (linkExecutableMachine renv linkNodes tbl1).bind fun lRes =>
                          PosixMachine.doneOr (A := Except Bytes Unit) <|
                            match lRes with
                            | .error e => .inl (.error e)
                            | .ok () =>
                              if renv.noScanSys && renv.targets.isEmpty then
                                .inl (.ok ())
                              else
                                let visited1 := linkNodes.map (·.modName)
                                let explicitSeeds := renv.targets.map (normalizeTargetRel renv.rootDir)
                                .inr <|
                                  (PosixMachine.doneOr (A := List Bytes) <|
                                    if renv.noScanSys then .inl explicitSeeds
                                    else
                                      .inr <|
                                        (scanLeanDirMachine renv.rootDir (ascii "LojitaSys")).map fun scanned =>
                                          dedupBytes (explicitSeeds ++ scanned)
                                  ).bind fun extraSeeds =>
                                    (discoverDagMachine renv.workspace renv.rootDir extraSeeds visited1 false).bind fun exDagRes =>
                                      PosixMachine.doneOr (A := Except Bytes Unit) <|
                                        match exDagRes with
                                        | .error e => .inl (.error e)
                                        | .ok extraNodes =>
                                          .inr <|
                                            (buildModulesMachine renv extraNodes tbl1).map fun bExRes =>
                                              bExRes.map fun _ => ()

def app :=
  (PosixMachine.ofFree (A := List Bytes) do
    let r : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    match r with | .ok xs => return xs | _ => return []
  ).bind fun args =>
    eitherMachine <|
      match parseCliArgsAux {} args with
      | .error e =>
        .inl <| (writeStderr (ascii "ARG_ERR: " ++ e ++ [10] ++ usageBytes)).map fun () => (2 : UInt32)
      | .ok cfg =>
        if cfg.showHelp then
          .inl <| (writeStdout usageBytes).map fun () => (0 : UInt32)
        else
          .inr <|
            (resolveEnvMachine cfg).bind fun envRes =>
              eitherMachine <|
                match envRes with
                | .error e =>
                  .inl <| (writeStderr (ascii "ENV_ERR: " ++ e ++ [10])).map fun () => (1 : UInt32)
                | .ok renv =>
                  .inr <|
                    (runBuildPipelineMachine renv).bind fun res =>
                      eitherMachine <|
                        match res with
                        | .ok () =>
                          .inl <| (writeStdout (ascii "OK build-assembler completed\n")).map fun () => (0 : UInt32)
                        | .error e =>
                          .inr <| (writeStderr (ascii "BUILD_ERR: " ++ e ++ [10])).map fun () => (1 : UInt32)

end LojitaSys.Bootstrap.BuildAssemblerMain
