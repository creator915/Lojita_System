import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Scope.ScopedPath
import LojitaSys.Scope.ScopedFs

namespace LojitaSys.Scope.HostWrapper
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle LojitaSys.Scope.ScopedPath LojitaSys.Scope.ScopedFs

/- ## 1. Pure Total `WorkbenchTriage` Import-Header & Token Scanner -/

private def hIo  : .fdIoCap   ∈ CoreCaps := .head _
private def hFs  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hEnv : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def ascii (s : String) : Bytes :=
  s.toUTF8.data.toList

private def hasPrefixBytes (pre xs : Bytes) : Bool :=
  xs.take pre.length == pre

private def joinOsPath (dir sub : Bytes) : Bytes :=
  if dir.isEmpty then sub
  else if sub.isEmpty then dir
  else if dir.getLast? == some slashByte then dir ++ sub
  else dir ++ [slashByte] ++ sub

private def isWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13 || b == 10

private def isIdentByte (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) ||
  (b >= 48 && b <= 57) || b == 95 || b == 46 || b == 39

private def isModOrDotPrefix (pre modName : Bytes) : Bool :=
  modName == pre || hasPrefixBytes (pre ++ [46]) modName

/-- Structured result returned by `WorkbenchTriage` upon accepting a workbench script. -/
structure TriageReport where
  modName : Bytes
  imports : List Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Segment-level strict allow/deny policy for workbench script `import` paths.
    Explicitly rejects:
    - `LojitaCtx.Posix.*` (except pure data modules `LojitaCtx.Posix.Types` and `LojitaCtx.Posix.Errno`);
    - `LojitaCtx.Io.*`;
    - `LojitaCtx.Oracle.PosixFunctor` (and `WireFunctor` / bare `LojitaCtx.Oracle`);
    - `Ownership.PosixFunctor` (and `PosixLaws` / bare `Ownership`);
    - `LojitaSys.Scope.HostWrapper`;
    - `LojitaSys.Chassis.*`, `LojitaSys.Catalog.*`, `LojitaSys.Bootstrap.*`;
    - `LojitaOrch.*`, `LojitaAssembler.*`, `Lean.*`, `Lojita.*`, `LojitaDaemonNext.*`, `IO.*`, `System.*`, `Lake.*`. -/
def isAllowedWorkbenchImportSegs : List String → Bool
  | [] => false
  | "Lean" :: _ => false
  | "Lake" :: _ => false
  | "IO" :: _ => false
  | "System" :: _ => false
  | "Lojita" :: _ => false
  | "LojitaDaemonNext" :: _ => false
  | "LojitaOrch" :: _ => false
  | "LojitaAssembler" :: _ => false
  | ["Mathlib"] => false
  | "Mathlib" :: _ :: _ => true
  | "LojitaCtx" :: rest =>
    match rest with
    | ["Posix", "Types"] => true
    | ["Posix", "Errno"] => true
    | "ColoredPolycategory" :: _ => true
    | ["Oracle", "Base"] => true
    | ["Oracle", "Coalg"] => true
    | ["Oracle", "Spec"] => true
    | _ => false
  | "Ownership" :: rest =>
    match rest with
    | ["Base"] => true
    | ["Spec"] => true
    | ["Prog"] => true
    | _ => false
  | "LojitaSys" :: rest =>
    match rest with
    | ["Scope", "Base"] => true
    | ["Scope", "Proofs"] => true
    | ["Scope", "ScopedPath"] => true
    | ["Scope", "ScopedFs"] => true
    | "MathSystem" :: _ => true
    | "Component" :: _ => true
    | "Closure" :: _ => true
    | _ => false
  | "Init" :: _ => true
  | "Std" :: _ => true
  | "Batteries" :: _ => true
  | "LojitaKernel" :: _ => true
  | seg :: _ => !seg.isEmpty

private def splitDotBytes : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    if b == 46 then
      [] :: splitDotBytes bs
    else
      match splitDotBytes bs with
      | []      => [[b]]
      | r :: rs => (b :: r) :: rs

private def bytesSegsToStrings : List Bytes → Option (List String)
  | [] => some []
  | seg :: rest =>
    if seg.isEmpty then none
    else
      match String.fromUTF8? seg.toByteArray, bytesSegsToStrings rest with
      | some s, some ss => some (s :: ss)
      | _, _            => none

/-- Strict byte-level allow/deny predicate for workbench script `import` targets. -/
def isAllowedWorkbenchImport (modName : Bytes) : Bool :=
  if modName.isEmpty then false
  else
    match bytesSegsToStrings (splitDotBytes modName) with
    | some segs => isAllowedWorkbenchImportSegs segs
    | none      => false

/-- Defense-in-depth forbidden code tokens (checked outside comments & string literals)
    so raw POSIX constructors or host-gated capability minting cannot be smuggled even via transitive deps. -/
private def forbiddenCodeTokens : List Bytes :=
  [ ascii "FreeSys",
    ascii "SysOp",
    ascii "PolyOp",
    ascii "PosixMachine",
    ascii "HostWrapper",
    ascii "ScopedHostEnv",
    ascii "mintTrusted",
    ascii "fdTrusted",
    ascii "toPosixMachine",
    ascii "withScopedWorkspace",
    ascii "runScopedWorkbench",
    ascii "openat",
    ascii "mkdirat",
    ascii "unlinkat",
    ascii "renameat",
    ascii "renameat2",
    ascii "symlinkat",
    ascii "fstatat",
    ascii "spawnChild",
    ascii "openFile",
    ascii "socketEx",
    ascii "socketProto",
    ascii "connectSock",
    ascii "killChild",
    ascii "readFileAll",
    ascii "writeFileAtomic",
    ascii "writeFileTrunc",
    ascii "FsLib",
    ascii "BufReader",
    ascii "BufWriter",
    ascii "unsafe",
    ascii "partial",
    ascii "extern",
    ascii "implemented_by",
    ascii "csimp" ]

private def isForbiddenCodeToken (tok : Bytes) : Bool :=
  if isModOrDotPrefix (ascii "LojitaCtx.Posix.PolyOp") tok then true
  else if isModOrDotPrefix (ascii "LojitaCtx.Posix.Syscall") tok then true
  else if isModOrDotPrefix (ascii "LojitaCtx.Posix.Program") tok then true
  else if isModOrDotPrefix (ascii "LojitaCtx.Posix.Kernel") tok then true
  else if isModOrDotPrefix (ascii "LojitaCtx.Io") tok then true
  else if isModOrDotPrefix (ascii "LojitaCtx.Oracle.PosixFunctor") tok then true
  else if isModOrDotPrefix (ascii "Ownership.PosixFunctor") tok then true
  else if isModOrDotPrefix (ascii "LojitaSys.Scope.HostWrapper") tok then true
  else if isModOrDotPrefix (ascii "LojitaSys.Chassis") tok then true
  else if isModOrDotPrefix (ascii "LojitaSys.Catalog") tok then true
  else
    let parts := splitDotBytes tok
    parts.any (fun seg => forbiddenCodeTokens.contains seg)

private inductive StripMode where
  | code
  | codeDash
  | codeSlash
  | lineCmt
  | block (depth : Nat)
  | blockSlash (depth : Nat)
  | blockDash (depth : Nat)
  | str
  | strEsc

private def stripStep (st : StripMode × Bytes) (b : UInt8) : StripMode × Bytes :=
  let (mode, acc) := st
  match mode with
  | .code =>
    if b == 45 then (.codeDash, acc)
    else if b == 47 then (.codeSlash, acc)
    else if b == 34 then (.str, 32 :: acc)
    else (.code, b :: acc)
  | .codeDash =>
    if b == 45 then (.lineCmt, 32 :: acc)
    else if b == 47 then (.codeSlash, 45 :: acc)
    else if b == 34 then (.str, 32 :: 45 :: acc)
    else (.code, b :: 45 :: acc)
  | .codeSlash =>
    if b == 45 then (.block 1, 32 :: acc)
    else if b == 47 then (.codeSlash, 47 :: acc)
    else if b == 34 then (.str, 32 :: 47 :: acc)
    else (.code, b :: 47 :: acc)
  | .lineCmt =>
    if b == 10 then (.code, 10 :: acc)
    else (.lineCmt, acc)
  | .block d =>
    if b == 47 then (.blockSlash d, acc)
    else if b == 45 then (.blockDash d, acc)
    else if b == 10 then (.block d, 10 :: acc)
    else (.block d, acc)
  | .blockSlash d =>
    if b == 45 then (.block (d + 1), acc)
    else if b == 47 then (.blockSlash d, acc)
    else if b == 10 then (.block d, 10 :: acc)
    else (.block d, acc)
  | .blockDash d =>
    if b == 47 then
      if d <= 1 then (.code, 32 :: acc)
      else (.block (d - 1), acc)
    else if b == 45 then (.blockDash d, acc)
    else if b == 10 then (.block d, 10 :: acc)
    else (.block d, acc)
  | .str =>
    if b == 92 then (.strEsc, acc)
    else if b == 34 then (.code, 32 :: acc)
    else if b == 10 then (.str, 10 :: acc)
    else (.str, acc)
  | .strEsc =>
    if b == 10 then (.str, 10 :: acc)
    else (.str, acc)

/-- Strip Lean `--` line comments, nested `/- ... -/` block comments, and `"..."` string literals
    while preserving newlines, producing clean code tokens for total triage scanning. -/
private def stripCommentsAndStrings (bs : Bytes) : Bytes :=
  let (finalMode, acc) := bs.foldl stripStep (.code, [])
  let flushed :=
    match finalMode with
    | .codeDash  => 45 :: acc
    | .codeSlash => 47 :: acc
    | _          => acc
  flushed.reverse

private def splitLinesRaw : Bytes → List Bytes
  | [] => [[]]
  | b :: rest =>
    if b == 10 then [] :: splitLinesRaw rest
    else
      match splitLinesRaw rest with
      | []      => [[b]]
      | r :: rs => (b :: r) :: rs

private def tokenizeIdentLine (line : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
    | b :: rest =>
      if isIdentByte b then
        go rest (b :: cur) acc
      else if cur.isEmpty then
        go rest [] acc
      else
        go rest [] (cur.reverse :: acc)
  go line [] []

private def extractImportsFromLine (toks : List Bytes) : Option (List Bytes) :=
  match toks with
  | kw :: rest =>
    if kw == ascii "import" then
      some rest
    else if (kw == ascii "public" || kw == ascii "private" || kw == ascii "meta") then
      match rest with
      | kw2 :: rest2 => if kw2 == ascii "import" then some rest2 else none
      | []           => none
    else
      none
  | [] => none

private def isReservedNamespaceRoot (modName : Bytes) : Bool :=
  match splitDotBytes modName with
  | root :: _ =>
    root == ascii "Lojita" || root == ascii "Lean" || root == ascii "Lake" ||
    root == ascii "System" || root == ascii "Std" || root == ascii "IO" ||
    root == ascii "Test" || root == ascii "Main" || root == ascii "LojitaCtx" ||
    root == ascii "LojitaSys" || root == ascii "Ownership"
  | [] => true

/-- Pure total `WorkbenchTriage` verifier over raw `.lean` script bytes.
    1. Strips comments and string literals;
    2. Scans ALL `import` lines and rejects any module failing `isAllowedWorkbenchImport`;
    3. Rejects forbidden raw-syscall / capability-minting code tokens outside strings/comments;
    4. Extracts and validates the `namespace <ModName>` declaration. -/
def triageWorkbenchBytes (src : Bytes) : Except Bytes TriageReport :=
  let cleaned := stripCommentsAndStrings src
  let lines := splitLinesRaw cleaned
  let rec scan (rem : List Bytes) (importsAcc : List Bytes) (modName? : Option Bytes) (seenBody : Bool) :
      Except Bytes TriageReport :=
    match rem with
    | [] =>
      match modName? with
      | none => .error (ascii "WORKBENCH_TRIAGE_MISSING_NAMESPACE: workbench script must declare `namespace <ModName>`")
      | some m =>
        if isReservedNamespaceRoot m then
          .error (ascii "WORKBENCH_TRIAGE_RESERVED_NAMESPACE: " ++ m)
        else
          .ok { modName := m, imports := importsAcc.reverse }
    | line :: rest =>
      let toks := tokenizeIdentLine line
      match toks with
      | [] => scan rest importsAcc modName? seenBody
      | _ =>
        match extractImportsFromLine toks with
        | some mods =>
          if seenBody then
            .error (ascii "WORKBENCH_TRIAGE_LATE_IMPORT: import statements must precede namespace header")
          else if mods.isEmpty then
            .error (ascii "WORKBENCH_TRIAGE_EMPTY_IMPORT")
          else
            match mods.find? (fun m => !isAllowedWorkbenchImport m) with
            | some bad =>
              .error (ascii "WORKBENCH_TRIAGE_FORBIDDEN_IMPORT: " ++ bad)
            | none =>
              scan rest (mods.reverse ++ importsAcc) modName? false
        | none =>
          match toks.find? isForbiddenCodeToken with
          | some badTok =>
            .error (ascii "WORKBENCH_TRIAGE_FORBIDDEN_TOKEN: " ++ badTok)
          | none =>
            match toks, modName? with
            | kw :: m :: _, none =>
              if kw == ascii "namespace" then
                scan rest importsAcc (some m) true
              else
                scan rest importsAcc none true
            | _, _ =>
              scan rest importsAcc modName? true
  scan lines [] none false

/-- String convenience wrapper for `triageWorkbenchBytes`. -/
def triageWorkbenchString (src : String) : Except String TriageReport :=
  match triageWorkbenchBytes (ascii src) with
  | .ok rep  => .ok rep
  | .error e => .error ((String.fromUTF8? e.toByteArray).getD "WORKBENCH_TRIAGE_ERROR")

/- ## 2. Formally Verified `WorkbenchTriage` Policy Soundness Laws -/

theorem triage_forbids_posix_sub (sub : String) (rest : List String)
    (h1 : sub ≠ "Types") (h2 : sub ≠ "Errno") :
    isAllowedWorkbenchImportSegs ("LojitaCtx" :: "Posix" :: sub :: rest) = false := by
  unfold isAllowedWorkbenchImportSegs
  cases rest <;> simp [h1, h2]

theorem triage_forbids_io (rest : List String) :
    isAllowedWorkbenchImportSegs ("LojitaCtx" :: "Io" :: rest) = false := rfl

theorem triage_forbids_oracle_posix :
    isAllowedWorkbenchImportSegs ["LojitaCtx", "Oracle", "PosixFunctor"] = false := rfl

theorem triage_forbids_ownership_posix :
    isAllowedWorkbenchImportSegs ["Ownership", "PosixFunctor"] = false := rfl

theorem triage_forbids_host_wrapper :
    isAllowedWorkbenchImportSegs ["LojitaSys", "Scope", "HostWrapper"] = false := rfl

theorem triage_forbids_chassis (rest : List String) :
    isAllowedWorkbenchImportSegs ("LojitaSys" :: "Chassis" :: rest) = false := rfl

theorem triage_forbids_catalog (rest : List String) :
    isAllowedWorkbenchImportSegs ("LojitaSys" :: "Catalog" :: rest) = false := rfl

theorem triage_allows_scoped_fs :
    isAllowedWorkbenchImportSegs ["LojitaSys", "Scope", "ScopedFs"] = true := rfl

theorem triage_allows_scoped_path :
    isAllowedWorkbenchImportSegs ["LojitaSys", "Scope", "ScopedPath"] = true := rfl

theorem triage_allows_posix_types :
    isAllowedWorkbenchImportSegs ["LojitaCtx", "Posix", "Types"] = true := rfl

/- ## 3. Trusted Host `DirFd` Envelope (`withScopedWorkspace` / `runScopedWorkbench`) -/

private def hostAcquireGate : PolyOp .acquire :=
  PolyOp.acquire (.pipe false true)

private def hostReleaseGate : PolyOp .release :=
  PolyOp.release (.fd 0)

private def mkdirIfMissingFree (path : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none path 0o755))).toSys hFs with
  | .ok ()        => return .ok ()
  | .err .EEXIST  => return .ok ()
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def openDirFdFree (path : Bytes) : FreeSys CoreCaps (Except Errno Fd) := do
  let flags : OpenFlags := {
    access    := .readOnly
    directory := true
    cloexec   := true
  }
  match ← FreeSys.call (PolyOp.acquire (.openFile none path flags 0)).toSys hFs with
  | .ok fd        => return .ok fd
  | .err e        => return .error e
  | .wouldBlock _ => return .error .EAGAIN

private def closeFdFree (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def trimWsBytes (bs : Bytes) : Bytes :=
  let d1 := bs.dropWhile isWsByte
  (d1.reverse.dropWhile isWsByte).reverse

private def splitByDelims (isDelim : UInt8 → Bool) (bs : Bytes) : List Bytes :=
  let rec go (rem cur : Bytes) (acc : List Bytes) : List Bytes :=
    match rem with
    | [] => (cur.reverse :: acc).reverse
    | b :: rest =>
      if isDelim b then go rest [] (cur.reverse :: acc)
      else go rest (b :: cur) acc
  (go bs [] []).map trimWsBytes |>.filter (fun s => !s.isEmpty)

private def parseKvEntries (bs : Bytes) : List (Bytes × Bytes) :=
  let items := splitByDelims (fun b => b == 10 || b == 44) bs
  items.filterMap fun item =>
    let k := trimWsBytes (item.takeWhile (fun b => b != 61))
    let rest := item.dropWhile (fun b => b != 61)
    match rest with
    | 61 :: vRaw =>
      let v := trimWsBytes vRaw
      if k.isEmpty || v.isEmpty then none else some (k, v)
    | _ => none

private def readScopedHostEnvFree (nodeDir : Bytes) : FreeSys CoreCaps ScopedHostEnv := do
  let envRes : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let pairs : List (Bytes × Bytes) := match envRes with | .ok xs => xs | _ => []
  let get (k : String) : Bytes :=
    match pairs.find? (fun p => p.1 == ascii k) with
    | some (_, v) => trimWsBytes v
    | none        => []
  return {
    nodeDir         := nodeDir
    workspaceDir    := get "LOJITA_WORKSPACE"
    kernelSock      := get "LOJITA_KERNEL_SOCK"
    casDir          := get "LOJITA_CAS_DIR"
    roleId          := get "LOJITA_ROLE"
    taskKey         := get "LOJITA_TASK_KEY"
    worldPreludes   := splitByDelims (fun b => b == 44) (get "LOJITA_WORLD_PRELUDES")
    checkpointSock  := get "LOJITA_CHECKPOINT_SOCK"
    checkpointKey   := get "LOJITA_CHECKPOINT_REPORT_KEY"
    sharedEndpoints := parseKvEntries (get "LOJITA_SHARED_ENDPOINTS")
    mountedTools    := parseKvEntries (get "LOJITA_MOUNTED_TOOLS")
  }

/-- Open `$LOJITA_NODE_DIR/spec`, `$LOJITA_NODE_DIR/src`, and `$LOJITA_NODE_DIR/.node/scratch`
    with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`, closing any already-opened descriptors on failure. -/
def openScopedWorkspaceFree (nodeDir : Bytes) : FreeSys CoreCaps (Except Bytes ScopedWorkspace) := do
  let specDir    := joinOsPath nodeDir (ascii "spec")
  let srcDir     := joinOsPath nodeDir (ascii "src")
  let dotNodeDir := joinOsPath nodeDir (ascii ".node")
  let scratchDir := joinOsPath dotNodeDir (ascii "scratch")
  let _ ← mkdirIfMissingFree dotNodeDir
  let _ ← mkdirIfMissingFree scratchDir
  let hostEnv ← readScopedHostEnvFree nodeDir
  match ← openDirFdFree specDir with
  | .error _ => return .error (ascii "OPEN_SPEC_DIR_FAILED: " ++ specDir)
  | .ok specFd =>
    match ← openDirFdFree srcDir with
    | .error _ =>
      closeFdFree specFd
      return .error (ascii "OPEN_SRC_DIR_FAILED: " ++ srcDir)
    | .ok srcFd =>
      match ← openDirFdFree scratchDir with
      | .error _ =>
        closeFdFree srcFd
        closeFdFree specFd
        return .error (ascii "OPEN_SCRATCH_DIR_FAILED: " ++ scratchDir)
      | .ok scratchFd =>
        let specCap    := ReadOnlyDirCap.mintTrusted hostAcquireGate specFd
        let srcCap     := ReadWriteDirCap.mintTrusted hostAcquireGate srcFd
        let scratchCap := ReadWriteDirCap.mintTrusted hostAcquireGate scratchFd
        return .ok (ScopedWorkspace.mintTrusted hostAcquireGate specCap srcCap scratchCap hostEnv)

/-- Unconditionally close all three pinned directory descriptors of a `ScopedWorkspace`. -/
def closeScopedWorkspaceFree (ws : ScopedWorkspace) : FreeSys CoreCaps Unit := do
  closeFdFree (ReadOnlyDirCap.fdTrusted hostReleaseGate ws.specCap)
  closeFdFree (ReadWriteDirCap.fdTrusted hostReleaseGate ws.srcCap)
  closeFdFree (ReadWriteDirCap.fdTrusted hostReleaseGate ws.scratchCap)

/-- Trusted host bracket: pins `$LOJITA_NODE_DIR/{spec,src,.node/scratch}` with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`,
    runs the scoped `WorkbenchM S UInt32` body, and closes all `DirFd`s on exit. -/
def withScopedWorkspace {S : Type} (nodeDir : Bytes)
    (body : ScopedWorkspace → WorkbenchM S UInt32) :=
  (PosixMachine.ofFree (openScopedWorkspaceFree nodeDir)).bind fun wRes =>
    PosixMachine.doneOr (A := UInt32) <|
      match wRes with
      | .error msg =>
        .inr <|
          eitherMach <| .inl <|
            (writeAll hIo { fd := 2, remaining := msg ++ [10] }).map fun _ => (2 : UInt32)
      | .ok ws =>
        .inr <|
          eitherMach <| .inr <|
            ((body ws).toPosixMachine hostAcquireGate).bind fun rc =>
              PosixMachine.ofFree (A := UInt32) do
                closeScopedWorkspaceFree ws
                return rc
where
  eitherMach {Δ : List Cap} {S₁ S₂ A : Type} :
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

private def lookupEnvFree (key : Bytes) : FreeSys CoreCaps (Option Bytes) := do
  match ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv with
  | .ok pairs => return (pairs.find? (fun p => p.1 == key)).map Prod.snd
  | _         => return none

/-- Trusted top-level entry invoked by the 6-line generated workbench `Main` wrapper:
    reads `LOJITA_NODE_DIR` from the process environment and executes `tool` inside `withScopedWorkspace`. -/
def runScopedWorkbench {S : Type} (tool : ScopedWorkspace → WorkbenchM S UInt32) :=
  (PosixMachine.ofFree (lookupEnvFree (ascii "LOJITA_NODE_DIR"))).bind fun dirOpt =>
    PosixMachine.doneOr (A := UInt32) <|
      match dirOpt with
      | none =>
        .inr <|
          eitherMach <| .inl <|
            (writeAll hIo { fd := 2, remaining := ascii "LOJITA_NODE_DIR_UNSET\n" }).map fun _ => (2 : UInt32)
      | some nodeDir =>
        if nodeDir.isEmpty then
          .inr <|
            eitherMach <| .inl <|
              (writeAll hIo { fd := 2, remaining := ascii "LOJITA_NODE_DIR_EMPTY\n" }).map fun _ => (2 : UInt32)
        else
          .inr <|
            eitherMach <| .inr <|
              withScopedWorkspace nodeDir tool
where
  eitherMach {Δ : List Cap} {S₁ S₂ A : Type} :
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

/- ## 4. Trusted 6-Line `Main` Wrapper Source Generator -/

/-- Generate the canonical 6-line closed-world `Main` wrapper module invoking
    `<userModName>.<entryFn> (ws : ScopedWorkspace) : WorkbenchM S UInt32`. -/
def mkWorkbenchMainSrc (userModName : Bytes)
    (entryFn : Bytes := ascii "tool")
    (wrapperModName : Bytes := ascii "Assembled.WorkbenchMain") : Bytes :=
  ascii "import LojitaSys.Scope.ScopedFs\n" ++
  ascii "import LojitaSys.Scope.HostWrapper\n" ++
  ascii "import " ++ userModName ++ [10] ++
  ascii "namespace " ++ wrapperModName ++ [10] ++
  ascii "def app := LojitaSys.Scope.HostWrapper.runScopedWorkbench " ++ userModName ++ [46] ++ entryFn ++ [10] ++
  ascii "end " ++ wrapperModName ++ [10]

/-- String convenience wrapper for `mkWorkbenchMainSrc`. -/
def mkWorkbenchMainSrcString (userModName : String)
    (entryFn : String := "tool")
    (wrapperModName : String := "Assembled.WorkbenchMain") : String :=
  "import LojitaSys.Scope.ScopedFs\n" ++
  "import LojitaSys.Scope.HostWrapper\n" ++
  "import " ++ userModName ++ "\n" ++
  "namespace " ++ wrapperModName ++ "\n" ++
  "def app := LojitaSys.Scope.HostWrapper.runScopedWorkbench " ++ userModName ++ "." ++ entryFn ++ "\n" ++
  "end " ++ wrapperModName ++ "\n"

/-- Single atomic host gate combining `WorkbenchTriage` + 6-line `Main` wrapper synthesis. -/
def prepareWorkbenchRun (userSrc : Bytes)
    (entryFn : Bytes := ascii "tool")
    (wrapperModName : Bytes := ascii "Assembled.WorkbenchMain") :
    Except Bytes (TriageReport × Bytes) :=
  match triageWorkbenchBytes userSrc with
  | .error err => .error err
  | .ok rep    => .ok (rep, mkWorkbenchMainSrc rep.modName entryFn wrapperModName)

end LojitaSys.Scope.HostWrapper
