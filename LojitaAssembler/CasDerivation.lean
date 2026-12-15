import Lean
import Lojita.Store.TreeCAS
import Lojita.Runtime.WorldRunner
import LojitaCtx.Oracle.Spec
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Closure.Sha256
import LojitaSys.Closure.Spec
import LojitaSys.Closure.CodecImpl
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec
import LojitaAssembler.EnvLoader
import LojitaAssembler.ReflectMeta
import LojitaAssembler.CodeSynth

namespace LojitaAssembler.CasDerivation
open System Lean LojitaCtx.Posix LojitaCtx.Oracle Lojita.Store
open Lojita.Store.TreeCAS (TreeHash)
open LojitaSys.Closure.Sha256 LojitaSys.Closure.Spec LojitaSys.Closure.CodecImpl
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec
open LojitaAssembler.EnvLoader LojitaAssembler.ReflectMeta LojitaAssembler.CodeSynth

private theorem hIoCore : .fdIoCap ∈ CoreCaps := List.Mem.head _
private theorem hNetCore : .netCap ∈ CoreCaps :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

private def toBytes (s : String) : Bytes := s.toUTF8.data.toList
private def fromBytes (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

/-- Set POSIX file mode in-process via `WorldRunner.perform` (`fchmodat`, zero subprocesses). -/
def chmodFile (p : FilePath) (mode : Nat) : IO Unit := do
  match ← Lojita.Runtime.WorldRunner.perform [] (.fchmodat none (toBytes p.toString) mode) with
  | .ok () => pure ()
  | .err e => throw (IO.userError s!"CHMOD_FAILED ({p}, {mode}): {repr e}")
  | .wouldBlock _ => throw (IO.userError s!"CHMOD_WOULDBLOCK ({p})")

/-- Copy a file preserving exact bytes as a standalone regular file (`st_nlink = 1`, `TreeCAS`-safe) with explicit mode. -/
def copyFileWithMode (src dst : FilePath) (mode : Nat) : IO Unit := do
  if let some par := dst.parent then
    IO.FS.createDirAll par
  let data ← IO.FS.readBinFile src
  IO.FS.writeBinFile dst data
  chmodFile dst mode

/-- Atomically write a UTF-8 text file via temp sibling + `IO.FS.rename`. -/
def writeTextAtomic (path : FilePath) (content : String) : IO Unit := do
  if let some par := path.parent then
    IO.FS.createDirAll par
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let tmp := FilePath.mk s!"{path}.tmp.{pid}.{ts}"
  IO.FS.writeFile tmp content
  try
    IO.FS.rename tmp path
  catch e =>
    if ← tmp.pathExists then try IO.FS.removeFile tmp catch _ => pure ()
    throw e

/- ## 1. Fast `ByteArray` FIPS 180-4 SHA-256 (Zero `List UInt8` Allocation for Files/ELFs) -/

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256ByteArray (data : ByteArray) : String := Id.run do
  let ks := LojitaSys.Closure.Sha256.kConstants
  let len := data.size
  let bitLen : UInt64 := len.toUInt64 * 8
  let rem := (len + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  let totalLen := len + 1 + zeroCount + 8
  let mut padded := ByteArray.emptyWithCapacity totalLen
  padded := padded ++ data
  padded := padded.push 0x80
  for _ in [:zeroCount] do
    padded := padded.push 0
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push ((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let mut w : Array UInt32 := Array.replicate 64 (0 : UInt32)

  let numBlocks := totalLen / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    for i in [:16] do
      let off := base + i * 4
      let b0 := padded[off]!.toUInt32
      let b1 := padded[off + 1]!.toUInt32
      let b2 := padded[off + 2]!.toUInt32
      let b3 := padded[off + 3]!.toUInt32
      w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for t in [16:64] do
      let w2 := w[t - 2]!
      let w7 := w[t - 7]!
      let w15 := w[t - 15]!
      let w16 := w[t - 16]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! t (s1 + w7 + s0 + w16)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + ks[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  let hexChars := "0123456789abcdef".toUTF8
  let mut out := ByteArray.emptyWithCapacity 64
  for word in [h0, h1, h2, h3, h4, h5, h6, h7] do
    for shift in [24, 16, 8, 0] do
      let byte := ((word >>> shift.toUInt32) &&& 0xff).toNat
      out := out.push hexChars[byte / 16]!
      out := out.push hexChars[byte % 16]!
  return String.fromUTF8! out

/-- Cached SHA-256 of the running `lojita-assembler` binary (keyed by `size:mtimeSec:mtimeNsec` for 0.05ms lookup). -/
def getSelfAssemblerSha256 (casDir : FilePath) : IO String := do
  let selfPath : FilePath := "/proc/self/exe"
  let stampPath := casDir / "drv-fast" / "assembler.stamp"
  let md ← selfPath.metadata
  let sig := s!"{md.byteSize}:{md.modified.sec}:{md.modified.nsec}"
  if ← stampPath.pathExists then
    try
      let txt := (← IO.FS.readFile stampPath).trimAscii.toString
      match txt.splitOn "\t" with
      | [s, h] =>
        if s == sig && h.length == 64 then
          return h
      | _ => pure ()
    catch _ => pure ()
  let bin ← IO.FS.readBinFile selfPath
  let h := sha256ByteArray bin
  writeTextAtomic stampPath s!"{sig}\t{h}\n"
  return h

/-- Compute SHA-256 of a pinned external binary (or extract digest directly from `cas:<64-hex>`). -/
def hashPinnedBinary (casDir : FilePath) (pinnedBin : String) : IO String := do
  if pinnedBin.startsWith "cas:" then
    return (pinnedBin.drop 4).toString
  let p := FilePath.mk pinnedBin
  let md ← p.metadata
  let sig := s!"{pinnedBin}|{md.byteSize}|{md.modified.sec}|{md.modified.nsec}"
  let stampKey := LojitaSys.Closure.Sha256.sha256Str sig
  let stampPath := casDir / "drv-fast" / s!"ext-{stampKey}.stamp"
  if ← stampPath.pathExists then
    let cached := (← IO.FS.readFile stampPath).trimAscii.toString
    if cached.length == 64 then return cached
  let bytes ← IO.FS.readBinFile p
  let h := sha256ByteArray bytes
  writeTextAtomic stampPath (h ++ "\n")
  return h

/- ## 2. Resident `lojita-kerneld` `AF_UNIX` Client -/

private def evalFreeSysIO {A : Type} : FreeSys CoreCaps A → IO A
  | .pure v => return v
  | .step op _ next => do evalFreeSysIO (next (← Lojita.Runtime.WorldRunner.perform [] op))

/-- Execute a single 4-op RPC against `.lojita/kerneld.sock` via `runOverUnixOracle`. -/
def runKernelOp (sockPath : FilePath) (op : KernelOp) :
    IO (Except String (KernelReply op.retKind)) := do
  let m := runOverUnixOracle hIoCore hNetCore (toBytes sockPath.toString) op
  let mut st := m.init
  let mut finalRes : Option (Except Bytes (KernelReply op.retKind)) := none
  while finalRes.isNone do
    match ← evalFreeSysIO (m.step st) with
    | .inl nextSt => st := nextSt
    | .inr res    => finalRes := some res
  match finalRes with
  | some (.ok v)    => return .ok v
  | some (.error e) => return .error (fromBytes e)
  | none            => return .error "KERNELD_NO_RESULT"

def kernelCheckModule (sockPath : FilePath) (deps : List ModRef) (mod : ModRef) : IO ModSeal := do
  match ← runKernelOp sockPath (.checkModule deps mod) with
  | .ok (.ok mSeal) => return mSeal
  | .ok (.error e)  => throw (IO.userError s!"KERNELD_CHECK_REJECTED: {fromBytes e}")
  | .error e        => throw (IO.userError s!"KERNELD_TRANSPORT_ERR: {e}")

def kernelBuildExe (sockPath : FilePath) (mods : List ModRef) (entry : String) : IO ExeSeal := do
  match ← runKernelOp sockPath (.buildExe mods (toBytes entry)) with
  | .ok (.ok eSeal) => return eSeal
  | .ok (.error e)  => throw (IO.userError s!"KERNELD_BUILD_EXE_REJECTED ({entry}): {fromBytes e}")
  | .error e        => throw (IO.userError s!"KERNELD_TRANSPORT_ERR ({entry}): {e}")

def kernelVerifyExeSeal (sockPath : FilePath) (eSeal : ExeSeal) : IO Bool := do
  match ← runKernelOp sockPath (.verifyExeSeal eSeal) with
  | .ok (.ok valid) => return valid
  | .ok (.error e)  => throw (IO.userError s!"KERNELD_VERIFY_SEAL_ERR: {fromBytes e}")
  | .error e        => throw (IO.userError s!"KERNELD_TRANSPORT_ERR: {e}")

def kernelEvalFast (sockPath : FilePath) (deps : List ModRef) (mod : ModRef) (declName : String) :
    IO FastEvalResult := do
  match ← runKernelOp sockPath (.evalFast deps mod (toBytes declName)) with
  | .ok (.ok res)  => return res
  | .ok (.error e) => throw (IO.userError s!"KERNELD_EVAL_FAST_REJECTED ({declName}): {fromBytes e}")
  | .error e       => throw (IO.userError s!"KERNELD_TRANSPORT_ERR: {e}")

/- ## 3. Active Closure Materialization & Inspection -/

def activeClosurePath (ws : FilePath) (treeHash : TreeHash) : FilePath :=
  ws / ".lojita" / "active-closures" / treeHash

/-- Materialize an immutable `LJT1` `SystemClosure` into `dest` (`READY` marker skips repeat work in ~0.1ms). -/
def materializeClosure (casDir : FilePath) (treeHash : TreeHash) (dest : FilePath) : IO Unit := do
  let readyPath := dest / "READY"
  if ← readyPath.pathExists then
    return
  TreeCAS.verifyTree casDir treeHash
  if let some par := dest.parent then
    IO.FS.createDirAll par
  if ← dest.pathExists then
    TreeCAS.removeStage dest
  TreeCAS.materialize casDir treeHash dest
  writeTextAtomic readyPath (treeHash ++ "\n")

/-- Inspect a `SystemClosure` by `TreeHash` (verifying Merkle integrity and decoding manifests). -/
def inspectClosure (ws casDir : FilePath) (treeHash : TreeHash) : IO String := do
  TreeCAS.verifyTree casDir treeHash
  let activeDir := activeClosurePath ws treeHash
  let (inspectRoot, cleanupTemp) ←
    if ← (activeDir / "READY").pathExists then
      pure (activeDir, false)
    else do
      let pid ← IO.Process.getPID
      let ts ← IO.monoNanosNow
      let tmp := ws / ".lojita" / s!".tmp_inspect_{pid}_{ts}"
      if let some par := tmp.parent then IO.FS.createDirAll par
      TreeCAS.materialize casDir treeHash tmp
      pure (tmp, true)
  try
    let cmRaw ← IO.FS.readBinFile (inspectRoot / "closure.manifest")
    let some cm := decodeClosureManifest cmRaw.data.toList
      | throw (IO.userError "INVALID_CLOSURE_MANIFEST")
    let mut out := s!"TREE_HASH={treeHash}\n"
    out := out ++ "=== closure.manifest ===\n"
    out := out ++ fromBytes (formatClosureManifestKv cm)
    let actRaw ← IO.FS.readFile (inspectRoot / "activation.conf")
    out := out ++ "=== activation.conf ===\n" ++ actRaw
    out := out ++ "=== bin/ ===\n"
    for binName in ["lojita-sys-orch", "adapter-codex", "adapter-agy", "lojita-agy-node-hook", "adapter-mock", "lojita-probe-init"] do
      let bp := inspectRoot / "bin" / binName
      if ← bp.pathExists then
        let sz := (← bp.metadata).byteSize
        out := out ++ s!"  {binName}: {sz} bytes\n"
    out := out ++ "=== roles/ ===\n"
    for rBytes in cm.roleIds do
      let rId := fromBytes rBytes
      let rDir := inspectRoot / "roles" / rId
      let rmRaw ← IO.FS.readBinFile (rDir / "role.manifest")
      let some rm := decodeRoleManifest rmRaw.data.toList
        | throw (IO.userError s!"INVALID_ROLE_MANIFEST: {rId}")
      let mcpSz := (← (rDir / "mcp-server").metadata).byteSize
      out := out ++ s!"--- role: {rId} (mcp-server={mcpSz} bytes) ---\n"
      out := out ++ fromBytes (formatRoleManifestKv rm)
    return out
  finally
    if cleanupTemp then
      try TreeCAS.removeStage inspectRoot catch _ => pure ()

/- ## 4. Fast Pre-Elab Input-Addressed Witness Cache (`< 50 ms`, `0` `Lean.*` RAM) -/

structure AssemblyResult where
  drvKey        : String
  treeHash      : TreeHash
  cacheHit      : Bool
  buildExeCalls : Nat
  elapsedMs     : Nat
  activeDir?    : Option FilePath
  deriving Repr, Inhabited

private def ceilingScopesCanonicalStr (ceiling? : Option (List ToolScopeKind)) : String :=
  match ceiling? with
  | none => "*"
  | some xs =>
    let tags := (xs.map ToolScopeKind.toTag).toArray.qsort (· < ·) |>.toList
    String.intercalate "," tags

private def computeFastWitnessKey (asmSha : String) (profileFile : FilePath)
    (profileDecl : String) (ceiling? : Option (List ToolScopeKind)) : String :=
  LojitaSys.Closure.Sha256.sha256Str
    s!"LOJITA_FAST_V1|{asmSha}|{profileFile}|{profileDecl}|{ceilingScopesCanonicalStr ceiling?}"

private structure FastWitnessEntry where
  kind  : String  -- "SRC" (full byte sha256) | "BIN" (size:sec:nsec:sha256)
  hash  : String
  path  : String

private def writeFastWitness (casDir : FilePath) (fastKey drvKey treeHash : String)
    (srcFiles : List (FilePath × String)) (binFiles : List (String × String)) : IO Unit := do
  let mut lines : Array String := #[
    s!"DRV_KEY\t{drvKey}",
    s!"TREE_HASH\t{treeHash}"
  ]
  for (fp, h) in srcFiles do
    let md ← fp.metadata
    let sig := s!"{md.byteSize}:{md.modified.sec}:{md.modified.nsec}:{h}"
    lines := lines.push s!"SRC\t{sig}\t{fp}"
  for (bp, h) in binFiles do
    if bp.startsWith "cas:" then
      lines := lines.push s!"CAS\t{h}\t{bp}"
    else
      let md ← (FilePath.mk bp).metadata
      let sig := s!"{md.byteSize}:{md.modified.sec}:{md.modified.nsec}:{h}"
      lines := lines.push s!"BIN\t{sig}\t{bp}"
  writeTextAtomic (casDir / "drv-fast" / fastKey) (String.intercalate "\n" lines.toList ++ "\n")

private def verifyStatOrSha (p : FilePath) (sig : String) : IO Bool := do
  if !(← p.pathExists) then return false
  let md ← p.metadata
  let curPrefix := s!"{md.byteSize}:{md.modified.sec}:{md.modified.nsec}:"
  if sig.startsWith curPrefix then
    return true
  match sig.splitOn ":" with
  | [_, _, _, expectedSha] =>
    if expectedSha.length != 64 then return false
    let curSha := sha256ByteArray (← IO.FS.readBinFile p)
    return curSha == expectedSha
  | [expectedSha] =>
    if expectedSha.length != 64 then return false
    let curSha := sha256ByteArray (← IO.FS.readBinFile p)
    return curSha == expectedSha
  | _ => return false

/-- Attempt a `< 50 ms` zero-`Lean.*` cache lookup via cryptographic file-hash witness + `drv-index` + `TreeCAS.verifyTree`. -/
def tryFastCacheHit (ws casDir profileFile : FilePath) (profileDecl : String)
    (ceiling? : Option (List ToolScopeKind)) (doMaterialize : Bool) (startNs : Nat) :
    IO (Option AssemblyResult) := do
  let asmSha ← getSelfAssemblerSha256 casDir
  let fastKey := computeFastWitnessKey asmSha profileFile profileDecl ceiling?
  let witnessPath := casDir / "drv-fast" / fastKey
  if !(← witnessPath.pathExists) then return none
  let raw ← IO.FS.readFile witnessPath
  let mut drvKey := ""
  let mut treeHash := ""
  let mut entries : Array FastWitnessEntry := #[]
  for line in raw.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn "\t" with
    | ["DRV_KEY", v] => drvKey := v
    | ["TREE_HASH", v] => treeHash := v
    | [k, h, p] => entries := entries.push { kind := k, hash := h, path := p }
    | _ => return none
  if drvKey.length != 64 || treeHash.length != 64 then return none

  -- Verify every source file and pinned binary (`stat` fast path + exact SHA-256 fallback)
  for ent in entries do
    if ent.kind == "SRC" || ent.kind == "BIN" then
      let ok ← verifyStatOrSha (FilePath.mk ent.path) ent.hash
      if !ok then return none
    else if ent.kind == "CAS" then
      let blob := casDir / "blob" / ent.hash
      if !(← blob.pathExists) then return none
    else
      return none

  -- Confirm `.lojita/cas/drv-index/<drvKey>` still points to `treeHash`
  let idxPath := casDir / "drv-index" / drvKey
  if !(← idxPath.pathExists) then return none
  let idxVal := (← IO.FS.readFile idxPath).trimAscii.toString
  if idxVal != treeHash then return none

  -- Cryptographically verify Merkle tree in `.lojita/cas`
  try
    TreeCAS.verifyTree casDir treeHash
  catch _ =>
    return none

  let activeDir? ←
    if doMaterialize then do
      let d := activeClosurePath ws treeHash
      materializeClosure casDir treeHash d
      pure (some d)
    else
      pure none

  let endNs ← IO.monoNanosNow
  let elapsedMs := (endNs - startNs) / 1000000
  return some {
    drvKey        := drvKey
    treeHash      := treeHash
    cacheHit      := true
    buildExeCalls := 0
    elapsedMs     := elapsedMs
    activeDir?    := activeDir?
  }

/- ## 5. Full Content-Addressed Derivation & `SystemClosure` Assembly -/

private def formatExeSealKv (es : ExeSeal) : String :=
  s!"binBlobHash={fromBytes es.binBlobHash}\nentry={fromBytes es.entry}\n"

private def parseExeSealKv? (raw : String) : Option ExeSeal := Id.run do
  let mut bh := ""
  let mut ent := ""
  for line in raw.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "binBlobHash=" then
      bh := (t.drop 12).toString
    else if t.startsWith "entry=" then
      ent := (t.drop 6).toString
  if bh.length == 64 && !ent.isEmpty then
    return some { binBlobHash := toBytes bh, entry := toBytes ent }
  else
    return none

private def getCachedOrBuildExe (casDir sockPath : FilePath) (cacheKey : String)
    (mods : List ModRef) (entry : String) : IO (ExeSeal × Bool) := do
  let cachePath := casDir / "exe-cache" / cacheKey
  if ← cachePath.pathExists then
    try
      if let some eSeal := parseExeSealKv? (← IO.FS.readFile cachePath) then
        let blobPath := casDir / "blob" / fromBytes eSeal.binBlobHash
        if ← blobPath.pathExists then
          if ← kernelVerifyExeSeal sockPath eSeal then
            return (eSeal, false)
    catch _ => pure ()
  let eSeal ← kernelBuildExe sockPath mods entry
  let verified ← kernelVerifyExeSeal sockPath eSeal
  unless verified do
    throw (IO.userError s!"EXE_SEAL_VERIFY_FAILED: {entry}")
  writeTextAtomic cachePath (formatExeSealKv eSeal)
  return (eSeal, true)

private def readModRefInline (p : FilePath) : IO ModRef := do
  let ba ← IO.FS.readBinFile p
  return .inline ba.data.toList

private def coreChassisRoots : List Name := [
  `LojitaSys.Chassis.ChassisRecipeSpec,
  `LojitaSys.Chassis.ChassisRecipeProofs,
  `LojitaSys.Chassis.ProtocolSpec,
  `LojitaSys.Chassis.ProtocolProofs,
  `LojitaSys.Chassis.ProtocolModelCheck,
  `LojitaSys.Chassis.BoundedIo,
  `LojitaSys.Chassis.McpLoop,
  `LojitaSys.Chassis.OrchMain,
  `LojitaSys.Chassis.CodexAppClient,
  `LojitaSys.Chassis.CodexAdapterMain,
  `LojitaSys.Chassis.AgyNodeHookMain,
  `LojitaSys.Chassis.AgyAdapterMain,
  `LojitaSys.Chassis.MockAdapterMain,
  `LojitaSys.Catalog.ProbeInitMain
]

private def stageAndCaptureClosure (ws sockPath casDir : FilePath)
    (loaded : LoadedProfileEnv) (reflected : ReflectedProfile)
    (modRefMap : Std.HashMap Name ModRef) (modSealMap : Std.HashMap Name ModSeal)
    (exampleSrcMap : Std.HashMap String String)
    (drvKey : String) (idxPath : FilePath) (fastKey : String)
    (srcHashPairs : List (FilePath × String)) (binWitnessPairs : List (String × String))
    (doMaterialize : Bool) (startNs : Nat) : IO AssemblyResult := do
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let stageDir := ws / ".lojita" / s!".tmp_closure_stage_{pid}_{ts}"
  IO.FS.createDirAll (stageDir / "bin")
  IO.FS.createDirAll (stageDir / "roles")

  let buildAndStageWorkspaceBin := fun (modName : Name) (entry : String) (relOut : FilePath) => do
    let depTopo ← collectLocalDepsTopo ws loaded.dynFileMap [modName]
    let modRefs ← depTopo.mapM fun (mn, fp, _) => do
      match modRefMap[mn]? with
      | some r => pure r
      | none   => readModRefInline fp
    let depSnaps := depTopo.map fun (mn, _, _) =>
      let sn := match modSealMap[mn]? with
        | some ms => fromBytes ms.snapHash
        | none    => ""
      s!"{mn}:{sn}"
    let depBundle := String.intercalate "|" depSnaps
    let cacheKey := LojitaSys.Closure.Sha256.sha256Str s!"CHASSIS_EXE_V2|{entry}|{depBundle}"
    let (eSeal, wasBuilt) ← getCachedOrBuildExe casDir sockPath cacheKey modRefs entry
    let blobPath := casDir / "blob" / fromBytes eSeal.binBlobHash
    copyFileWithMode blobPath (stageDir / relOut) 0o755
    let sealPath := stageDir / FilePath.mk (relOut.toString ++ ".seal")
    IO.FS.writeFile sealPath (formatExeSealKv eSeal)
    chmodFile sealPath 0o644
    return wasBuilt

  let runStage : IO AssemblyResult := do
    let mut buildExeCalls : Nat := 0
    let chassisBins : List (Name × String × FilePath) := [
      (`LojitaSys.Chassis.OrchMain,         "LojitaSys.Chassis.OrchMain.app",         FilePath.mk "bin/lojita-sys-orch"),
      (`LojitaSys.Chassis.CodexAdapterMain, "LojitaSys.Chassis.CodexAdapterMain.app", FilePath.mk "bin/adapter-codex"),
      (`LojitaSys.Chassis.AgyNodeHookMain,  "LojitaSys.Chassis.AgyNodeHookMain.app",  FilePath.mk "bin/lojita-agy-node-hook"),
      (`LojitaSys.Chassis.AgyAdapterMain,   "LojitaSys.Chassis.AgyAdapterMain.app",   FilePath.mk "bin/adapter-agy"),
      (`LojitaSys.Chassis.MockAdapterMain,  "LojitaSys.Chassis.MockAdapterMain.app",  FilePath.mk "bin/adapter-mock"),
      (`LojitaSys.Catalog.ProbeInitMain,    "LojitaSys.Catalog.ProbeInitMain.app",    FilePath.mk "bin/lojita-probe-init")
    ]
    let mut chassisTasks : Array (Task (Except IO.Error Bool)) := #[]
    for (modN, entryN, relOut) in chassisBins do
      if (← resolveLocalSource? ws loaded.dynFileMap modN).isSome then
        let t ← IO.asTask (prio := .dedicated) (buildAndStageWorkspaceBin modN entryN relOut)
        chassisTasks := chassisTasks.push t
    for t in chassisTasks do
      if ← IO.ofExcept (← IO.wait t) then
        buildExeCalls := buildExeCalls + 1

    -- Synthesize all roles first, deduplicate by content-addressed `mcpCacheKey`, and build in parallel!
    let mut rolePlans : Array (ReflectedRole × FilePath × String) := #[]
    let mut uniqueBuildTasks : Std.HashMap String (Task (Except IO.Error (ExeSeal × Bool))) := {}
    let mut uniqueKeysOrder : Array String := #[]
    for role in reflected.roles do
      let rId := role.spec.roleId
      let roleDir := stageDir / "roles" / rId
      IO.FS.createDirAll roleDir

      let (_, entryName, mcpSrc) := synthRoleMcpMain loaded.env reflected.profile.profileName role
      let mcpImps := parseLeanImportsFromSource mcpSrc
      let roleDepsTopo ← collectLocalDepsTopo ws loaded.dynFileMap mcpImps
      let roleDepRefs ← roleDepsTopo.mapM fun (mn, fp, _) => do
        match modRefMap[mn]? with
        | some r => pure r
        | none   => readModRefInline fp
      let depSnaps := String.intercalate "," (roleDepsTopo.map fun (mn, _, _) =>
        match modSealMap[mn]? with
        | some ms => fromBytes ms.snapHash
        | none    => mn.toString)
      let mcpSha := sha256ByteArray mcpSrc.toUTF8
      let mcpCacheKey := LojitaSys.Closure.Sha256.sha256Str s!"ROLE_MCP_V1|{entryName}|{mcpSha}|{depSnaps}"
      let mcpModRef : ModRef := .inline (toBytes mcpSrc)
      if !uniqueBuildTasks.contains mcpCacheKey then
        let task ← IO.asTask (prio := .dedicated) do
          getCachedOrBuildExe casDir sockPath mcpCacheKey (roleDepRefs ++ [mcpModRef]) entryName
        uniqueBuildTasks := uniqueBuildTasks.insert mcpCacheKey task
        uniqueKeysOrder := uniqueKeysOrder.push mcpCacheKey
      rolePlans := rolePlans.push (role, roleDir, mcpCacheKey)

    let mut builtSeals : Std.HashMap String ExeSeal := {}
    for k in uniqueKeysOrder do
      if let some task := uniqueBuildTasks[k]? then
        let (eSeal, wasBuilt) ← IO.ofExcept (← IO.wait task)
        if wasBuilt then
          buildExeCalls := buildExeCalls + 1
        builtSeals := builtSeals.insert k eSeal

    for (role, roleDir, mcpCacheKey) in rolePlans do
      let some eSeal := builtSeals[mcpCacheKey]?
        | throw (IO.userError s!"INTERNAL_MISSING_ROLE_SEAL: {role.spec.roleId}")
      let blobPath := casDir / "blob" / fromBytes eSeal.binBlobHash
      copyFileWithMode blobPath (roleDir / "mcp-server") 0o755
      IO.FS.writeFile (roleDir / "mcp-server.seal") (formatExeSealKv eSeal)
      chmodFile (roleDir / "mcp-server.seal") 0o644

      let (sysPromptMd, skillMd) := synthRolePrompts reflected role exampleSrcMap
      IO.FS.writeFile (roleDir / "SYSTEM_PROMPT.md") (sysPromptMd ++ "\n")
      chmodFile (roleDir / "SYSTEM_PROMPT.md") 0o644
      IO.FS.writeFile (roleDir / "SKILL.md") (skillMd ++ "\n")
      chmodFile (roleDir / "SKILL.md") 0o644

      let (_, rmBin, _) := synthRoleManifest role.spec
      IO.FS.writeBinFile (roleDir / "role.manifest") rmBin.toByteArray
      chmodFile (roleDir / "role.manifest") 0o644

      let extToolLines := String.intercalate "\n" (role.tools.filterMap fun t =>
        match t.kind with
        | .extCli _ pinnedBin _ => some s!"{t.toolName}={pinnedBin}"
        | .native .. => none)
      IO.FS.writeFile (roleDir / "mounted-tools.conf") (if extToolLines.isEmpty then "" else extToolLines ++ "\n")
      chmodFile (roleDir / "mounted-tools.conf") 0o644

    let (_, cmBin, _) := synthClosureManifest drvKey reflected.profile
    IO.FS.writeBinFile (stageDir / "closure.manifest") cmBin.toByteArray
    chmodFile (stageDir / "closure.manifest") 0o644

    let actBytes := synthActivationConf reflected.profile
    IO.FS.writeBinFile (stageDir / "activation.conf") actBytes.toByteArray
    chmodFile (stageDir / "activation.conf") 0o644

    let treeHash ← TreeCAS.captureDir casDir stageDir
    TreeCAS.verifyTree casDir treeHash

    writeTextAtomic idxPath (treeHash ++ "\n")
    writeFastWitness casDir fastKey drvKey treeHash srcHashPairs binWitnessPairs

    let activeDir? ←
      if doMaterialize then do
        let d := activeClosurePath ws treeHash
        materializeClosure casDir treeHash d
        pure (some d)
      else pure none

    let endNs ← IO.monoNanosNow
    return {
      drvKey        := drvKey
      treeHash      := treeHash
      cacheHit      := false
      buildExeCalls := buildExeCalls
      elapsedMs     := (endNs - startNs) / 1000000
      activeDir?    := activeDir?
    }

  try
    runStage
  finally
    if ← stageDir.pathExists then
      try TreeCAS.removeStage stageDir catch _ => pure ()

private def assembleLoaded (ws sockPath casDir profileFile : FilePath) (profileDeclStr : String)
    (loaded : LoadedProfileEnv) (ceiling? : Option (List ToolScopeKind))
    (doMaterialize checkCacheOnly : Bool) (startNs : Nat) : IO AssemblyResult := do
  let reflected ← reflectSystemProfile loaded ceiling?

  -- Enforce §8.4: verify any declared `ExternalCliToolDef.expectedSeal` via `lojita-kerneld`
  let mut extToolsUnique : List (String × String) := []
  for r in reflected.roles do
    for t in r.tools do
      match t.kind with
      | .extCli _ pinnedBin sealOpt =>
        if let some (bh, ent) := sealOpt then
          let ok ← kernelVerifyExeSeal sockPath { binBlobHash := toBytes bh, entry := toBytes ent }
          let okVerified ←
            if ok then pure true
            else do
              let blobFallback := casDir / "blob" / bh
              if ← blobFallback.pathExists then
                let raw ← IO.FS.readBinFile blobFallback
                pure (!bh.isEmpty && sha256ByteArray raw == bh)
              else pure false
          unless okVerified do
            throw (IO.userError s!"EXTERNAL_CLI_SEAL_UNVERIFIED: tool `{t.toolName}` seal `{bh}` / `{ent}` not minted by lojita-kerneld")
        if !extToolsUnique.any (fun p => p.1 == t.toolName) then
          extToolsUnique := extToolsUnique ++ [(t.toolName, pinnedBin)]
      | .native .. => pure ()

  -- Collect transitive local/dynamic `.lean` component sources (profile + DeclRefs + VerifiedExamples + Chassis)
  let baseDeclMods := collectProfileDeclRefModules reflected.profile
  let mut extraMods : List Name := []
  if let some sys := reflected.assembledSys? then
    let (eMods, _) ← collectAssembledExtraModules ws profileFile sys
    extraMods := eMods
  let declMods := extraMods.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) baseDeclMods
  let mut existingChassis : List Name := []
  for cm in coreChassisRoots do
    if (← resolveLocalSource? ws loaded.dynFileMap cm).isSome then
      existingChassis := existingChassis ++ [cm]
  let allRoots := [loaded.profileModName] ++ declMods ++ existingChassis
  let allTopo ← collectLocalDepsTopo ws loaded.dynFileMap allRoots

  -- Seal every local component & example module via resident `lojita-kerneld checkModule`
  let mut modRefMap : Std.HashMap Name ModRef := {}
  let mut modSealMap : Std.HashMap Name ModSeal := {}
  let mut srcHashPairs : List (FilePath × String) := []
  for (modName, filePath, _) in allTopo do
    let rawBa ← IO.FS.readBinFile filePath
    let rawSha := sha256ByteArray rawBa
    srcHashPairs := srcHashPairs ++ [(filePath, rawSha)]
    let mRef : ModRef := .inline rawBa.data.toList
    modRefMap := modRefMap.insert modName mRef
    let depTopo ← collectLocalDepsTopo ws loaded.dynFileMap [modName]
    let depRefs : List ModRef := depTopo.filterMap fun (dn, _, _) =>
      if dn == modName then none else modRefMap[dn]?
    let mSeal ← kernelCheckModule sockPath depRefs mRef
    modSealMap := modSealMap.insert modName mSeal
    -- Promote sealed module to compact `.casBlob` ref for all downstream RPCs
    modRefMap := modRefMap.insert modName (.casBlob mSeal.snapHash)

  -- Collect sealed VerifiedExampleRef sources and external PromptSource `.md` files
  let mut exampleSrcMap : Std.HashMap String String := {}
  let mut mdHashEntries : List ExtToolHashEntry := []
  let mut seenMdPaths : List FilePath := []
  let recordSlotAssets := fun (rSlot : ReflectedPromptSlot)
      (exAcc : Std.HashMap String String) (srcAcc : List (FilePath × String))
      (mdAcc : List ExtToolHashEntry) (seenAcc : List FilePath) => do
    let mut exM := exAcc
    let mut sA := srcAcc
    let mut mA := mdAcc
    let mut snA := seenAcc
    if let some mdPath := rSlot.mdFileDep? then
      if !snA.contains mdPath then
        snA := mdPath :: snA
        let mdBa ← IO.FS.readBinFile mdPath
        let mdSha := sha256ByteArray mdBa
        sA := sA ++ [(mdPath, mdSha)]
        mA := mA ++ [{ toolName := toBytes s!"prompt_md:{rSlot.slot.slotId}", binSha256 := toBytes mdSha }]
    for ex in rSlot.examples do
      if !exM.contains ex.leanFile then
        let some exAbs ← resolveProfileRefPath? ws profileFile ex.leanFile
          | throw (IO.userError s!"MISSING_VERIFIED_EXAMPLE_FILE: `{ex.leanFile}`")
        let exTxt ← IO.FS.readFile exAbs
        let exMod := extractDeclaredModName exAbs exTxt
        unless modSealMap.contains exMod do
          throw (IO.userError s!"UNSEALED_VERIFIED_EXAMPLE: `{ex.leanFile}` (`{exMod}`) was not sealed by lojita-kerneld")
        exM := exM.insert ex.leanFile exTxt
    return (exM, sA, mA, snA)

  for r in reflected.roles do
    if let some cs := r.commonPrompt? then
      let (e1, s1, m1, sn1) ← recordSlotAssets cs exampleSrcMap srcHashPairs mdHashEntries seenMdPaths
      exampleSrcMap := e1; srcHashPairs := s1; mdHashEntries := m1; seenMdPaths := sn1
    for rp in r.pkgs do
      let (e2, s2, m2, sn2) ← recordSlotAssets rp.prompt exampleSrcMap srcHashPairs mdHashEntries seenMdPaths
      exampleSrcMap := e2; srcHashPairs := s2; mdHashEntries := m2; seenMdPaths := sn2

  -- Enforce package-declared `compileTimeGates` (e.g. `OrchSafetyCert` finite-state model check!) via `evalFast`
  let mut checkedGates : List String := []
  for r in reflected.roles do
    for rp in r.pkgs do
      for g in rp.pkg.compileTimeGates do
        if !checkedGates.contains g.declName then
          checkedGates := g.declName :: checkedGates
          let gMod := parseDotName g.moduleName
          let some gRef := modRefMap[gMod]?
            | throw (IO.userError s!"MISSING_COMPILE_TIME_GATE_MOD: `{g.moduleName}` for `{g.declName}`")
          let gDepTopo ← collectLocalDepsTopo ws loaded.dynFileMap [gMod]
          let gDepRefs : List ModRef := gDepTopo.filterMap fun (dn, _, _) =>
            if dn == gMod then none else modRefMap[dn]?
          let gRes ← kernelEvalFast sockPath gDepRefs gRef g.declName
          if (fromBytes gRes.value).trimAscii.toString != "true" then
            throw (IO.userError s!"COMPILE_TIME_GATE_FAILED ({g.declName}): expected `true`, got `{fromBytes gRes.value}`")

  -- Enforce compile-time deadlock-freedom model check (`evalFast`) whenever chassis protocol gate is present
  let mcMod : Name := `LojitaSys.Chassis.ProtocolModelCheck
  if let some mcRef := modRefMap[mcMod]? then
    let mcDepTopo ← collectLocalDepsTopo ws loaded.dynFileMap [mcMod]
    let mcDepRefs : List ModRef := mcDepTopo.filterMap fun (dn, _, _) =>
      if dn == mcMod then none else modRefMap[dn]?
    let mcRes ← kernelEvalFast sockPath mcDepRefs mcRef
      "LojitaSys.Chassis.ProtocolModelCheck.allModelChecksPass"
    if (fromBytes mcRes.value).trimAscii.toString != "true" then
      throw (IO.userError s!"PROTOCOL_DEADLOCK_MODEL_CHECK_FAILED: got {fromBytes mcRes.value}")

  let some profSeal := modSealMap[loaded.profileModName]?
    | throw (IO.userError s!"MISSING_PROFILE_SEAL: {loaded.profileModName}")
  let asmSha ← getSelfAssemblerSha256 casDir
  let mut compEntries : List ModSealEntry := []
  for (modName, _, _) in allTopo do
    if modName != loaded.profileModName then
      if let some ms := modSealMap[modName]? then
        compEntries := compEntries ++ [{ modName := toBytes modName.toString, snapHash := ms.snapHash }]

  let mut extEntries : List ExtToolHashEntry := mdHashEntries
  let mut binWitnessPairs : List (String × String) := []
  for (tName, pinnedBin) in extToolsUnique do
    let bSha ← hashPinnedBinary casDir pinnedBin
    extEntries := extEntries ++ [{ toolName := toBytes tName, binSha256 := toBytes bSha }]
    binWitnessPairs := binWitnessPairs ++ [(pinnedBin, bSha)]

  let drvManifest : DrvInputManifest := {
    assemblerBinSha256 := toBytes asmSha
    profileDeclName    := toBytes profileDeclStr
    profileModSnapHash := profSeal.snapHash
    componentModSeals  := compEntries
    externalToolHashes := extEntries
  }
  let drvKey := computeDrvKey drvManifest
  let idxPath := casDir / "drv-index" / drvKey
  let fastKey := computeFastWitnessKey asmSha profileFile profileDeclStr ceiling?

  -- Secondary `drv-index/<drvKey>` cache hit (0 `buildExe`!)
  if ← idxPath.pathExists then
    let cachedHash := (← IO.FS.readFile idxPath).trimAscii.toString
    if cachedHash.length == 64 then
      let mut valid := true
      try TreeCAS.verifyTree casDir cachedHash catch _ => valid := false
      if valid then
        writeFastWitness casDir fastKey drvKey cachedHash srcHashPairs binWitnessPairs
        let activeDir? ←
          if doMaterialize then do
            let d := activeClosurePath ws cachedHash
            materializeClosure casDir cachedHash d
            pure (some d)
          else pure none
        let endNs ← IO.monoNanosNow
        return {
          drvKey        := drvKey
          treeHash      := cachedHash
          cacheHit      := true
          buildExeCalls := 0
          elapsedMs     := (endNs - startNs) / 1000000
          activeDir?    := activeDir?
        }

  if checkCacheOnly then
    let endNs ← IO.monoNanosNow
    return {
      drvKey        := drvKey
      treeHash      := ""
      cacheHit      := false
      buildExeCalls := 0
      elapsedMs     := (endNs - startNs) / 1000000
      activeDir?    := none
    }

  stageAndCaptureClosure ws sockPath casDir loaded reflected modRefMap modSealMap exampleSrcMap drvKey idxPath fastKey
    srcHashPairs binWitnessPairs doMaterialize startNs

/-- Compute canonical `LOJITA_DRV_V1` `drvKey` and assemble/cache an immutable `LJT1` `SystemClosure`. -/
def assembleClosure (ws sockPath casDir profileFileArg : FilePath) (profileDeclStr : String)
    (ceiling? : Option (List ToolScopeKind) := none) (doMaterialize : Bool := true)
    (checkCacheOnly : Bool := false)
    (extraSrcDirs : List FilePath := []) (extraLeanFiles : List FilePath := []) :
    IO AssemblyResult := do
  let startNs ← IO.monoNanosNow
  let profileFile ←
    if profileFileArg.isAbsolute then IO.FS.realPath profileFileArg
    else if ← profileFileArg.pathExists then IO.FS.realPath profileFileArg
    else IO.FS.realPath (ws / profileFileArg)

  -- Fast path: `< 50 ms`, `0` `Lean.*` RAM, `0` `buildExe`
  if let some hit ← tryFastCacheHit ws casDir profileFile profileDeclStr ceiling? doMaterialize startNs then
    return hit

  -- Slow path: Load Environment + MetaM Reflection + `lojita-kerneld` ModSeals + `drvKey`
  let loaded ← loadProfileAndEnv ws profileFile profileDeclStr extraSrcDirs extraLeanFiles
  try
    assembleLoaded ws sockPath casDir profileFile profileDeclStr loaded ceiling? doMaterialize checkCacheOnly startNs
  finally
    cleanupLoadedEnv loaded

end LojitaAssembler.CasDerivation
