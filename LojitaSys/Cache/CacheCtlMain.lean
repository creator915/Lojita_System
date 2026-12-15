import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import LojitaSys.Cache.Spec

namespace LojitaSys.Cache.CacheCtlMain
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Io.FsLib LojitaCtx.Oracle
open LojitaSys.Cache.Spec

private theorem hIo  : .fdIoCap ∈ CoreCaps := .head _
private theorem hFs  : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private theorem hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def b (s : String) : Bytes := s.toUTF8.data.toList
private def toStr (bs : Bytes) : String := String.fromUTF8Lossy bs.toByteArray

private def writeOut (s : String) :=
  (writeAll hIo { fd := 1, remaining := b s }).map fun _ => ()

private def writeErr (s : String) :=
  (writeAll hIo { fd := 2, remaining := b s }).map fun _ => ()

private def eitherMach {S₁ S₂ A : Type} :
    PosixMachine CoreCaps S₁ A ⊕ PosixMachine CoreCaps S₂ A →
    PosixMachine CoreCaps (S₁ ⊕ S₂) A
  | .inl m =>
    { init := .inl m.init
      step := fun
        | .inl s => (m.step s).bind fun | .inl s' => .pure (.inl (.inl s')) | .inr a => .pure (.inr a)
        | .inr _ => .pure (.inl (.inl m.init)) }
  | .inr m =>
    { init := .inr m.init
      step := fun
        | .inr s => (m.step s).bind fun | .inl s' => .pure (.inl (.inr s')) | .inr a => .pure (.inr a)
        | .inl _ => .pure (.inl (.inr m.init)) }

private def mkdirOneFree (p : String) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b p) 0o755))).toSys hFs
  pure ()

private def mkdirAllFree (path : String) : FreeSys CoreCaps Unit := do
  let isAbs := path.startsWith "/"
  let segs := (path.splitOn "/").filter fun s => !s.isEmpty
  let mut cur := if isAbs then "" else "."
  for seg in segs do
    cur := if cur == "." then seg else cur ++ "/" ++ seg
    mkdirOneFree cur

private def unlinkQuietFree (p : String) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b p) false))).toSys hFs
  pure ()

private def joinP (a c : String) : String :=
  if a.endsWith "/" then a ++ c else a ++ "/" ++ c

private def parseInitFlags (cfg : CacheConfig) : List String → CacheConfig
  | [] => cfg
  | k :: v :: rest =>
    let cfg' := match k with
      | "--max-entries"      => { cfg with maxEntries := max 1 (v.toNat?.getD cfg.maxEntries) }
      | "--high-water-mib"   => { cfg with highWaterMiB := max 256 (v.toNat?.getD cfg.highWaterMiB) }
      | "--evict-target-pct" => { cfg with evictTargetPct := min 95 (max 10 (v.toNat?.getD cfg.evictTargetPct)) }
      | "--max-dead-drafts"  => { cfg with maxDeadDraftsPerSlot := v.toNat?.getD cfg.maxDeadDraftsPerSlot }
      | "--disk-l2"          => { cfg with enableDiskL2 := v != "0" && v != "false" }
      | "--disk-max-entries" => { cfg with diskMaxEntries := max 16 (v.toNat?.getD cfg.diskMaxEntries) }
      | "--max-regions"      => { cfg with maxMappedRegions := max 16 (v.toNat?.getD cfg.maxMappedRegions) }
      | "--routing"          =>
        match RoutingMode.ofString? v with
        | some rm => { cfg with routingMode := rm }
        | none    => cfg
      | _ => cfg
    parseInitFlags cfg' rest
  | [_] => cfg

private def readDirNamesMach (dirPath : String) :=
  (readDir hIo hFs (b dirPath)).map fun
    | .ok es => es.map fun (e : DirEntry) => toStr e.name
    | _      => []

private def loopMach {S A B : Type} (init : A) (body : A → PosixMachine CoreCaps S (A ⊕ B)) :
    PosixMachine CoreCaps (A × S) B where
  init := (init, (body init).init)
  step := fun (a, s) => ((body a).step s).bind fun
    | .inl s'        => .pure (.inl (a, s'))
    | .inr (.inl a') => .pure (.inl (a', (body a').init))
    | .inr (.inr b)  => .pure (.inr b)

private def doneOr {S A : Type} : A ⊕ PosixMachine CoreCaps S A →
    PosixMachine CoreCaps (Option S) A
  | .inl a => ⟨none, fun _ => .pure (.inr a)⟩
  | .inr m => ⟨some m.init, fun
    | none   => .pure (.inl (some m.init))
    | some s => (m.step s).bind fun
      | .inl s' => .pure (.inl (some s'))
      | .inr a  => .pure (.inr a)⟩

private def readManyFilesMach (paths : List String) :=
  loopMach (paths, ([] : List (String × String))) fun (rem, acc) =>
    doneOr (A := (List String × List (String × String)) ⊕ List (String × String)) <|
      match rem with
      | [] => .inl (.inr acc.reverse)
      | p :: ps =>
        .inr <|
          (readFileAll hIo hFs (b p)).map fun
            | .ok bs => .inl (ps, (p, toStr bs) :: acc)
            | _      => .inl (ps, acc)

private def buildStoreFromDiskMetas (metas : List DiskMeta) (pinnedKeys : List ContentKey) :
    CaStore Unit :=
  -- Determine newest tsMs per slotName for liveHeads
  let heads : List (String × (Nat × ContentKey)) :=
    metas.foldl (init := []) fun acc m =>
      match acc.find? (fun p => p.1 == m.slotName) with
      | none => (m.slotName, (m.tsMs, m.key)) :: acc
      | some (_, (bestTs, _)) =>
        if m.tsMs >= bestTs then
          (m.slotName, (m.tsMs, m.key)) :: acc.filter (fun p => p.1 != m.slotName)
        else
          acc
  let liveHeads : List (String × ContentKey) := heads.map fun (s, (_, k)) => (s, k)
  let entries : List (ContentKey × CaEntry Unit) := metas.map fun m =>
    (m.key, {
      key := m.key
      slotName := m.slotName
      deps := m.deps
      sizeWeight := 1
      lastTouch := m.tsMs
      hits := 1
      pinned := pinnedKeys.contains m.key
      val := ()
    })
  let maxTick := metas.foldl (fun acc m => max acc m.tsMs) 0
  { tick := maxTick, entries, liveHeads }

private def cmdInitMach (storeDir configPath : String) (flags : List String) :=
  let baseCfg : CacheConfig := { diskStoreDir := storeDir }
  let cfg := parseInitFlags baseCfg flags
  let rendered := renderCacheConfig cfg
  (PosixMachine.ofFree (A := Unit) do
    mkdirAllFree storeDir
    mkdirAllFree (joinP storeDir "elab")
    mkdirAllFree (joinP storeDir "ir")
    mkdirAllFree (joinP storeDir "meta")
    mkdirAllFree (joinP storeDir "obj")
    mkdirAllFree (joinP storeDir "roots")
    match configPath.splitOn "/" with
    | [] | [_] => pure ()
    | segs =>
      let parent := String.intercalate "/" (segs.take (segs.length - 1))
      if !parent.isEmpty then mkdirAllFree parent
  ).bind fun () =>
  (writeFileTrunc hIo hFs (b configPath) (b rendered) 0o644).bind fun r =>
    match r with
    | .ok () =>
      (writeOut s!"OK_CACHE_INIT store={storeDir} conf={configPath} maxEntries={cfg.maxEntries} highWaterMiB={cfg.highWaterMiB} diskL2={cfg.enableDiskL2} routing={cfg.routingMode.toString}\n").map fun () => (0 : UInt32)
    | _ =>
      (writeErr s!"ERR_CACHE_INIT: failed writing {configPath}\n").map fun () => (1 : UInt32)

private def cmdShowConfigMach (configPath : String) :=
  (readFileAll hIo hFs (b configPath)).bind fun r =>
    match r with
    | .ok bs =>
      let cfg := parseCacheConfig (toStr bs)
      (writeOut (renderCacheConfig cfg)).map fun () => (0 : UInt32)
    | _ =>
      (writeErr s!"ERR_READ_CONFIG: {configPath}\n").map fun () => (1 : UInt32)

private def cmdStatusMach (storeDir : String) :=
  (readDirNamesMach (joinP storeDir "meta")).bind fun metas =>
  (readDirNamesMach (joinP storeDir "elab")).bind fun elabs =>
  (readDirNamesMach (joinP storeDir "ir")).bind fun irs =>
  (readDirNamesMach (joinP storeDir "obj")).bind fun objs =>
  (readDirNamesMach (joinP storeDir "roots")).bind fun roots =>
    let metaCount := (metas.filter (·.endsWith ".meta")).length
    let elabCount := (elabs.filter (·.endsWith ".olean")).length
    let irCount   := (irs.filter (·.endsWith ".olean")).length
    let objCount  := (objs.filter (·.endsWith ".o")).length
    (writeOut s!"CACHE_STATUS store={storeDir} meta={metaCount} elab={elabCount} ir={irCount} obj={objCount} roots={roots.length}\n").map fun () => (0 : UInt32)

private def cmdPinMach (storeDir rootName key : String) :=
  (PosixMachine.ofFree (A := Unit) do
    mkdirAllFree (joinP storeDir "roots")
  ).bind fun () =>
  (writeFileTrunc hIo hFs (b (joinP (joinP storeDir "roots") rootName)) (b (key ++ "\n")) 0o644).bind fun r =>
    match r with
    | .ok () => (writeOut s!"OK_CACHE_PIN root={rootName} key={key}\n").map fun () => (0 : UInt32)
    | _      => (writeErr s!"ERR_CACHE_PIN: failed writing root {rootName}\n").map fun () => (1 : UInt32)

private def cmdUnpinMach (storeDir rootName : String) :=
  (PosixMachine.ofFree (A := Unit) do
    unlinkQuietFree (joinP (joinP storeDir "roots") rootName)
  ).bind fun () =>
  (writeOut s!"OK_CACHE_UNPIN root={rootName}\n").map fun () => (0 : UInt32)

private def cmdGcMach (storeDir : String) (maxEntries : Nat) :=
  let rootsDir := joinP storeDir "roots"
  let metaDir  := joinP storeDir "meta"
  (readDirNamesMach rootsDir).bind fun rootNames =>
  let rootPaths := rootNames.map (joinP rootsDir)
  (readManyFilesMach rootPaths).bind fun rootFiles =>
  let pinnedKeys := rootFiles.filterMap fun (_, txt) =>
    let t := txt.trimAscii.toString
    if t.isEmpty then none else some t
  (readDirNamesMach metaDir).bind fun metaNames =>
  let metaPaths := (metaNames.filter (·.endsWith ".meta")).map (joinP metaDir)
  (readManyFilesMach metaPaths).bind fun metaFiles =>
  let parsedMetas := metaFiles.filterMap fun (_, txt) => parseDiskMeta txt
  let store0 := buildStoreFromDiskMetas parsedMetas pinnedKeys
  let (store1, evicted) := store0.gcToTarget maxEntries
  (PosixMachine.ofFree (A := Unit) do
    for k in evicted do
      unlinkQuietFree (joinP (joinP storeDir "meta") (k ++ ".meta"))
      unlinkQuietFree (joinP (joinP storeDir "elab") (k ++ ".olean"))
      unlinkQuietFree (joinP (joinP storeDir "ir") (k ++ ".olean"))
      unlinkQuietFree (joinP (joinP storeDir "ir") (k ++ ".sha"))
      unlinkQuietFree (joinP (joinP storeDir "obj") ("mod-" ++ k ++ ".o"))
  ).bind fun () =>
  (writeOut s!"OK_CACHE_GC store={storeDir} before={store0.size} after={store1.size} evicted={evicted.length} pinned={pinnedKeys.length}\n").map fun () => (0 : UInt32)

private def usageStr : String :=
  String.intercalate "\n" [
    "Usage: lojita-cache-ctl <cmd> [args...]",
    "  init        <storeDir> <configPath> [--max-entries N] [--high-water-mib N] [--max-dead-drafts N] [--disk-l2 0|1] [--disk-max-entries N] [--routing slot_sticky|root_sticky|round_robin]",
    "  show-config <configPath>",
    "  status      <storeDir>",
    "  pin         <storeDir> <rootName> <contentKey>",
    "  unpin       <storeDir> <rootName>",
    "  gc          <storeDir> [--max-entries N]",
    ""
  ]

private def parseGcTarget : List String → Nat
  | "--max-entries" :: v :: _ => v.toNat?.getD 256
  | _ :: rest => parseGcTarget rest
  | [] => 256

def app :=
  (PosixMachine.ofFree (A := List String) do
    match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
    | .ok xs => return xs.map toStr
    | _      => return []
  ).bind fun args =>
    eitherMach <|
      match args with
      | "init" :: storeDir :: confPath :: flags => .inl (cmdInitMach storeDir confPath flags)
      | _ => .inr <| eitherMach <|
        match args with
        | "show-config" :: confPath :: _ => .inl (cmdShowConfigMach confPath)
        | _ => .inr <| eitherMach <|
          match args with
          | "status" :: storeDir :: _ => .inl (cmdStatusMach storeDir)
          | _ => .inr <| eitherMach <|
            match args with
            | "pin" :: storeDir :: rootName :: key :: _ => .inl (cmdPinMach storeDir rootName key)
            | _ => .inr <| eitherMach <|
              match args with
              | "unpin" :: storeDir :: rootName :: _ => .inl (cmdUnpinMach storeDir rootName)
              | _ => .inr <| eitherMach <|
                match args with
                | "gc" :: storeDir :: flags => .inl (cmdGcMach storeDir (parseGcTarget flags))
                | _ => .inr ((writeErr usageStr).map fun () => (2 : UInt32))

end LojitaSys.Cache.CacheCtlMain
