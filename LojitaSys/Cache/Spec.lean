import LojitaCtx.Posix.Types
import LojitaSys.Closure.Sha256

namespace LojitaSys.Cache.Spec
open LojitaCtx.Posix LojitaSys.Closure.Sha256

/- ## 1. Nix-Style Content-Addressed Cache Configuration & Routing Policy -/

abbrev ContentKey := String

/-- Worker routing strategy for multi-worker daemon pools. -/
inductive RoutingMode where
  | slotSticky
  | rootSticky
  | roundRobin
  deriving Repr, DecidableEq, Inhabited

def RoutingMode.toString : RoutingMode → String
  | .slotSticky => "slot_sticky"
  | .rootSticky => "root_sticky"
  | .roundRobin => "round_robin"

def RoutingMode.ofString? (s : String) : Option RoutingMode :=
  match s.trimAscii.toString with
  | "slot_sticky" | "sticky" => some .slotSticky
  | "root_sticky" | "root"   => some .rootSticky
  | "round_robin" | "rr"     => some .roundRobin
  | _                        => none

/-- Declarative configuration for the standalone Nix-style content-addressed cache component.
    Authored via `cache.conf` or env vars and wired into `lojita-kerneld` / `lojita-cache-ctl`
    by deployment `.prog` scripts. -/
structure CacheConfig where
  maxEntries           : Nat := 256
  highWaterMiB         : Nat := 8192
  evictTargetPct       : Nat := 75
  maxDeadDraftsPerSlot : Nat := 0
  protectDependents    : Bool := true
  enableDiskL2         : Bool := true
  diskStoreDir         : String := ""
  diskMaxEntries       : Nat := 4096
  maxMappedRegions     : Nat := 512
  routingMode          : RoutingMode := .slotSticky
  deriving Repr, DecidableEq, Inhabited

private def parseBoolCfg (s : String) (d : Bool) : Bool :=
  match s.trimAscii.toString with
  | "1" | "true" | "yes" | "on"   => true
  | "0" | "false" | "no" | "off"  => false
  | _                             => d

private def applyConfigKv (cfg : CacheConfig) (k v : String) : CacheConfig :=
  let key := k.trimAscii.toString
  let val := v.trimAscii.toString
  match key with
  | "max_entries"              => { cfg with maxEntries := max 1 (val.toNat?.getD cfg.maxEntries) }
  | "high_water_mib"           => { cfg with highWaterMiB := max 256 (val.toNat?.getD cfg.highWaterMiB) }
  | "evict_target_pct"         => { cfg with evictTargetPct := min 95 (max 10 (val.toNat?.getD cfg.evictTargetPct)) }
  | "max_dead_drafts_per_slot" => { cfg with maxDeadDraftsPerSlot := val.toNat?.getD cfg.maxDeadDraftsPerSlot }
  | "protect_dependents"       => { cfg with protectDependents := parseBoolCfg val cfg.protectDependents }
  | "enable_disk_l2"           => { cfg with enableDiskL2 := parseBoolCfg val cfg.enableDiskL2 }
  | "disk_store_dir"           => { cfg with diskStoreDir := val }
  | "disk_max_entries"         => { cfg with diskMaxEntries := max 16 (val.toNat?.getD cfg.diskMaxEntries) }
  | "max_mapped_regions"       => { cfg with maxMappedRegions := max 16 (val.toNat?.getD cfg.maxMappedRegions) }
  | "routing_mode"             =>
    match RoutingMode.ofString? val with
    | some rm => { cfg with routingMode := rm }
    | none    => cfg
  | _                          => cfg

private def splitFirstEq (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | k :: rest =>
    if rest.isEmpty then none
    else some (k, String.intercalate "=" rest)
  | [] => none

/-- Parse declarative `key=value` lines into a `CacheConfig` (ignores `#` comments and blanks). -/
def parseCacheConfig (text : String) (base : CacheConfig := {}) : CacheConfig :=
  (text.splitOn "\n").foldl (init := base) fun acc rawLine =>
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then acc
    else
      match splitFirstEq line with
      | some (k, v) => applyConfigKv acc k v
      | none        => acc

/-- Render a `CacheConfig` into canonical `key=value` lines. -/
def renderCacheConfig (cfg : CacheConfig) : String :=
  String.intercalate "\n" [
    "# LojitaSys Nix-Style Content-Addressed Cache Configuration",
    s!"max_entries={cfg.maxEntries}",
    s!"high_water_mib={cfg.highWaterMiB}",
    s!"evict_target_pct={cfg.evictTargetPct}",
    s!"max_dead_drafts_per_slot={cfg.maxDeadDraftsPerSlot}",
    s!"protect_dependents={if cfg.protectDependents then 1 else 0}",
    s!"enable_disk_l2={if cfg.enableDiskL2 then 1 else 0}",
    s!"disk_store_dir={cfg.diskStoreDir}",
    s!"disk_max_entries={cfg.diskMaxEntries}",
    s!"max_mapped_regions={cfg.maxMappedRegions}",
    s!"routing_mode={cfg.routingMode.toString}",
    ""
  ]

/- ## 2. Canonical Nix-Style Content-Addressed Derivation Keys -/

def insertSortedUnique (x : String) : List String → List String
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertSortedUnique x ys

/-- Canonically sort and deduplicate dependency keys so derivation hashing is order-independent. -/
def canonicalDeps : List ContentKey → List ContentKey
  | [] => []
  | x :: xs => insertSortedUnique x (canonicalDeps xs)

/-- Deterministic Nix-style content-addressed derivation key (`LOJITA_CA_V1`). -/
def computeDerivationKey (toolchain kind slotName payloadHash : String)
    (depKeys : List ContentKey) : ContentKey :=
  let depsStr := String.intercalate "," (canonicalDeps depKeys)
  let preimage :=
    "LOJITA_CA_V1|" ++ toolchain ++ "|" ++ kind ++ "|" ++ slotName ++ "|" ++
    payloadHash ++ "|" ++ depsStr
  sha256Hex preimage.toUTF8.data.toList

/- ## 3. Pure Content-Addressed DAG Store (`CaStore`) -/

/-- Single immutable content-addressed artifact stored in the DAG cache. -/
structure CaEntry (α : Type) where
  key        : ContentKey
  slotName   : String
  deps       : List ContentKey := []
  sizeWeight : Nat := 1
  lastTouch  : Nat := 0
  hits       : Nat := 1
  pinned     : Bool := false
  val        : α
  deriving Repr, Inhabited

/-- Nix-style content-addressed DAG store tracking explicit dependency edges (`deps`),
    live slot heads (`liveHeads`), explicit GC roots (`pinned`), and monotonic access ticks. -/
structure CaStore (α : Type) where
  tick      : Nat := 0
  entries   : List (ContentKey × CaEntry α) := []
  liveHeads : List (String × ContentKey) := []
  deriving Repr, Inhabited

def CaStore.empty {α : Type} : CaStore α := {}

def lookupKey {α : Type} (k : ContentKey) : List (ContentKey × α) → Option α
  | [] => none
  | (ek, ev) :: rest => if ek == k then some ev else lookupKey k rest

def eraseKey {α : Type} (k : ContentKey) : List (ContentKey × α) → List (ContentKey × α)
  | [] => []
  | (ek, ev) :: rest =>
    if ek == k then eraseKey k rest else (ek, ev) :: eraseKey k rest

def setKey {α : Type} (k : ContentKey) (v : α) (xs : List (ContentKey × α)) :
    List (ContentKey × α) :=
  (k, v) :: eraseKey k xs

def allKeys {α : Type} (xs : List (ContentKey × α)) : List ContentKey :=
  xs.map Prod.fst

def lookupSlot (slot : String) : List (String × ContentKey) → Option ContentKey
  | [] => none
  | (s, k) :: rest => if s == slot then some k else lookupSlot slot rest

def eraseSlot (slot : String) : List (String × ContentKey) → List (String × ContentKey)
  | [] => []
  | (s, k) :: rest => if s == slot then eraseSlot slot rest else (s, k) :: eraseSlot slot rest

def setSlot (slot : String) (k : ContentKey) (xs : List (String × ContentKey)) :
    List (String × ContentKey) :=
  (slot, k) :: eraseSlot slot xs

def CaStore.get? {α : Type} (s : CaStore α) (k : ContentKey) : Option (CaEntry α) :=
  lookupKey k s.entries

def CaStore.contains {α : Type} (s : CaStore α) (k : ContentKey) : Bool :=
  (s.get? k).isSome

/-- Every live entry in `s` has all its declared direct dependencies present in `s`
    (Nix closure completeness: zero dangling dependency references). -/
def CaStore.Closed {α : Type} (s : CaStore α) : Prop :=
  ∀ p ∈ s.entries, ∀ d ∈ p.2.deps, d ∈ allKeys s.entries

def CaStore.size {α : Type} (s : CaStore α) : Nat :=
  s.entries.length

def CaStore.isLiveHead {α : Type} (s : CaStore α) (e : CaEntry α) : Bool :=
  lookupSlot e.slotName s.liveHeads == some e.key

/-- True iff some other live entry in `s` directly depends on `k` (`inDegree(k) > 0`). -/
def CaStore.hasReferrer {α : Type} (s : CaStore α) (k : ContentKey) : Bool :=
  s.entries.any fun (ek, e) => ek != k && e.deps.contains k

/-- Number of live entries in `s` directly depending on `k`. -/
def CaStore.referrerCount {α : Type} (s : CaStore α) (k : ContentKey) : Nat :=
  (s.entries.filter fun (ek, e) => ek != k && e.deps.contains k).length

/-- An entry may be evicted ONLY if it is neither pinned (GC root) nor depended on by any live entry. -/
def CaStore.isEvictableLeaf {α : Type} (s : CaStore α) (e : CaEntry α) : Bool :=
  !e.pinned && !s.hasReferrer e.key

/-- True iff `e` is an unreferenced, unpinned, superseded (non-live-head) draft. -/
def CaStore.isDeadDraft {α : Type} (s : CaStore α) (e : CaEntry α) : Bool :=
  !s.isLiveHead e && s.isEvictableLeaf e

/- ## 4. Reverse-Order Transitive Dependency Refresh (`touchClosure`) -/

private def addUniqueKeys (xs acc : List ContentKey) : List ContentKey :=
  xs.foldl (fun a k => if a.contains k then a else k :: a) acc

private def collectTransDepsAux {α : Type} (entries : List (ContentKey × CaEntry α)) :
    Nat → List ContentKey → List ContentKey → List ContentKey
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, frontier, visited =>
    let nextDeps := frontier.foldl (init := ([] : List ContentKey)) fun acc k =>
      match lookupKey k entries with
      | none   => acc
      | some e =>
        e.deps.foldl (fun a d => if visited.contains d || a.contains d then a else d :: a) acc
    let visited' := addUniqueKeys nextDeps visited
    collectTransDepsAux entries fuel nextDeps visited'

/-- Collect all transitive dependency keys of `root` (excluding `root` itself). -/
def CaStore.transitiveDeps {α : Type} (s : CaStore α) (root : ContentKey) : List ContentKey :=
  let direct := match s.get? root with
    | none   => []
    | some e => e.deps.filter (fun d => d != root)
  collectTransDepsAux s.entries s.entries.length direct direct

/-- Touch `root` with `tick + 1` and refresh every transitive dependency with `tick + 2`
    (strictly fresher than `root`!) so upstream dependencies are NEVER older than their dependents. -/
def CaStore.touchClosure {α : Type} (s : CaStore α) (root : ContentKey) : CaStore α :=
  let tLeaf := s.tick + 1
  let tDep  := s.tick + 2
  let deps  := s.transitiveDeps root
  let entries' := s.entries.map fun (ek, e) =>
    if ek == root then
      (ek, { e with lastTouch := tLeaf, hits := e.hits + 1 })
    else if deps.contains ek then
      (ek, { e with lastTouch := tDep, hits := e.hits + 1 })
    else
      (ek, e)
  { s with tick := tDep, entries := entries' }

/- ## 5. Nix-Style Leaf-Only & Dead-Draft-First GC -/

/-- Strict victim ordering among evictable leaves (`isEvictableLeaf`):
    1. Superseded non-head drafts ALWAYS beat live heads (oldest `lastTouch` first).
    2. Among live-head leaves: lowest reuse `hits` first, tie-break oldest `lastTouch`. -/
def CaStore.betterVictim {α : Type} (s : CaStore α) (a b : CaEntry α) : Bool :=
  let aHead := s.isLiveHead a
  let bHead := s.isLiveHead b
  if !aHead && bHead then true
  else if aHead && !bHead then false
  else if !aHead then a.lastTouch < b.lastTouch
  else if a.hits != b.hits then a.hits < b.hits
  else a.lastTouch < b.lastTouch

def pickLeafVictimAux {α : Type} (s : CaStore α) :
    List (ContentKey × CaEntry α) → Option (CaEntry α) → Option (CaEntry α)
  | [], best => best
  | (ek, e) :: rest, best =>
    if ek == e.key && s.isEvictableLeaf e then
      let best' := match best with
        | none   => some e
        | some b => if s.betterVictim e b then some e else some b
      pickLeafVictimAux s rest best'
    else
      pickLeafVictimAux s rest best

/-- Evict a single leaf (`!pinned && !hasReferrer`) following Nix GC priority.
    Returns `none` if all remaining entries are pinned or protected by dependents. -/
def CaStore.evictOneLeaf {α : Type} (s : CaStore α) : Option (ContentKey × CaStore α) :=
  match pickLeafVictimAux s s.entries none with
  | none => none
  | some v => some (v.key, { s with entries := eraseKey v.key s.entries })

def gcToTargetAux {α : Type} :
    Nat → CaStore α → Nat → List ContentKey → CaStore α × List ContentKey
  | 0, s, _, acc => (s, acc.reverse)
  | fuel + 1, s, target, acc =>
    if s.entries.length <= target then
      (s, acc.reverse)
    else
      match s.evictOneLeaf with
      | none => (s, acc.reverse)
      | some (vk, s') => gcToTargetAux fuel s' target (vk :: acc)

/-- Repeatedly peel evictable leaves (reverse-topological Nix GC) until `size ≤ target`
    or no evictable leaves remain. Returns `(newStore, evictedKeys)`. -/
def CaStore.gcToTarget {α : Type} (s : CaStore α) (target : Nat) :
    CaStore α × List ContentKey :=
  gcToTargetAux s.entries.length s target []

def pickDeadDraftForSlotAux {α : Type} (s : CaStore α) (slot : String) :
    List (ContentKey × CaEntry α) → Option (CaEntry α) → Option (CaEntry α)
  | [], best => best
  | (ek, e) :: rest, best =>
    if ek == e.key && e.slotName == slot && s.isDeadDraft e then
      let best' := match best with
        | none   => some e
        | some b => if e.lastTouch < b.lastTouch then some e else some b
      pickDeadDraftForSlotAux s slot rest best'
    else
      pickDeadDraftForSlotAux s slot rest best

def countDeadDraftsForSlot {α : Type} (s : CaStore α) (slot : String) : Nat :=
  (s.entries.filter fun (ek, e) => ek == e.key && e.slotName == slot && s.isDeadDraft e).length

def reclaimSlotDraftsAux {α : Type} (slot : String) (keepMax : Nat) :
    Nat → CaStore α → List ContentKey → CaStore α × List ContentKey
  | 0, s, acc => (s, acc.reverse)
  | fuel + 1, s, acc =>
    if countDeadDraftsForSlot s slot <= keepMax then
      (s, acc.reverse)
    else
      match pickDeadDraftForSlotAux s slot s.entries none with
      | none => (s, acc.reverse)
      | some v =>
        let s' := { s with entries := eraseKey v.key s.entries }
        reclaimSlotDraftsAux slot keepMax fuel s' (v.key :: acc)

/-- Eagerly reclaim unreferenced superseded drafts of `slot` down to `keepMax` (default `0`).
    Any draft still referenced by a live downstream entry is preserved automatically. -/
def CaStore.reclaimDeadDrafts {α : Type} (s : CaStore α) (slot : String) (keepMax : Nat := 0) :
    CaStore α × List ContentKey :=
  reclaimSlotDraftsAux slot keepMax s.entries.length s []

/-- Insert or update a content-addressed artifact:
    1. Ensures `entry.key` is stored and marks `liveHeads[slotName] := entry.key`.
    2. Refreshes `entry.key` and its entire transitive dependency closure (deps fresher than leaf!).
    3. Eagerly reclaims unreferenced dead drafts of the same `slotName`.
    4. If `size > cfg.maxEntries`, peels coldest evictable leaves down to `cfg.maxEntries`.
    Returns `(store', evictedKeys)` so dependent satellite maps stay synchronized. -/
def CaStore.put {α : Type} (s : CaStore α) (entry : CaEntry α) (cfg : CacheConfig := {}) :
    CaStore α × List ContentKey :=
  let entry' := { entry with lastTouch := s.tick + 1 }
  let s1 : CaStore α := {
    tick      := s.tick + 1
    entries   := setKey entry'.key entry' s.entries
    liveHeads := setSlot entry'.slotName entry'.key s.liveHeads
  }
  let s2 := s1.touchClosure entry'.key
  let (s3, evDrafts) := s2.reclaimDeadDrafts entry'.slotName cfg.maxDeadDraftsPerSlot
  let (s4, evCap) :=
    if s3.entries.length > cfg.maxEntries then s3.gcToTarget cfg.maxEntries else (s3, [])
  (s4, evDrafts ++ evCap)

/-- Lookup an entry and refresh its transitive dependency closure on hit. -/
def CaStore.getAndTouch {α : Type} (s : CaStore α) (k : ContentKey) :
    Option (CaEntry α) × CaStore α :=
  match s.get? k with
  | none => (none, s)
  | some e => (some e, s.touchClosure k)

/-- Pin or unpin an entry as a Nix GC root (pinned entries are never evicted). -/
def CaStore.setPinned {α : Type} (s : CaStore α) (k : ContentKey) (pin : Bool) : CaStore α :=
  let entries' := s.entries.map fun (ek, e) =>
    if ek == k then (ek, { e with pinned := pin }) else (ek, e)
  { s with entries := entries' }

/- ## 6. Stable Multi-Worker Sticky Routing (Zero Content-Hash Drift!) -/

private def isModIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\''

/-- Extract stable module name from Lean source (`namespace <ModName>`) so edits to a file
    always hash to the SAME warm worker slot instead of drifting on volatile content SHA-256. -/
def extractStableSlotFromSource (src : String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | raw :: rest =>
      let line := raw.trimAscii.toString
      if line.startsWith "namespace " then
        let tok := ((line.drop 10).toString.trimAscii.toString).takeWhile isModIdentChar |>.toString
        if tok.isEmpty then go rest else some tok
      else if line.startsWith "def " || line.startsWith "theorem " || line.startsWith "structure " || line.startsWith "inductive " then
        none
      else
        go rest
  go ((src.splitOn "\n").take 80)

/-- Strip the final `.declName` segment from a qualified declaration name (`A.B.foo` → `A.B`)
    so `checkModule`, `evalFast`, and `buildExe` on the same module route to the SAME worker. -/
def slotFromDeclName (decl : String) : String :=
  let parts := decl.splitOn "."
  if parts.length <= 1 then decl
  else String.intercalate "." (parts.take (parts.length - 1))

/-- Extract the top-level namespace root (`LojitaSys.Chassis.OrchEngine` → `LojitaSys`) for
    `.rootSticky` project-affine routing. -/
def rootOfSlot (slot : String) : String :=
  match slot.splitOn "." with
  | h :: _ => h
  | []     => slot

/-- Deterministic polynomial hash mod `numSlots` over stable routing hint. -/
def computeStickySlot (mode : RoutingMode) (numSlots : Nat) (slotHint : String) : Nat :=
  if numSlots == 0 then 0
  else
    let eff := match mode with
      | .slotSticky => slotHint
      | .rootSticky => rootOfSlot slotHint
      | .roundRobin => slotHint
    let h := eff.toUTF8.data.foldl (fun acc b => (acc * 131 + b.toNat) % 1000000007) 17
    h % numSlots

/- ## 7. Cache Telemetry & Observability -/

structure CacheStats where
  l1Hits          : Nat := 0
  l2DiskHits      : Nat := 0
  misses          : Nat := 0
  draftsReclaimed : Nat := 0
  leavesEvicted   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/- ## 8. Shared Nix Disk Store Manifest (`meta/<key>.meta`) Codec -/

/-- Canonical content-addressed metadata manifest written alongside `<store>/elab/<key>.olean`,
    `<store>/ir/<key>.olean`, and `<store>/obj/mod-<key>.o`. Shared by both `lojita-cache-ctl`
    (offline Nix GC & inspection) and `lojita-kerneld` (`NixCacheBridge`). -/
structure DiskMeta where
  version        : String := "LOJITA_NIX_META_V1"
  key            : ContentKey := ""
  slotName       : String := ""
  deps           : List ContentKey := []
  tsMs           : Nat := 0
  toolchain      : String := ""
  elabSha        : String := ""
  irSha          : String := ""
  axioms         : List String := []
  declaredAxioms : List String := []
  constants      : List String := []
  contextModules : List String := []
  extraAmbient   : List String := []
  deriving Repr, DecidableEq, Inhabited

private def splitCsvNonEmpty (s : String) : List String :=
  if s.trimAscii.toString.isEmpty then []
  else (s.splitOn ",").filterMap fun tok =>
    let t := tok.trimAscii.toString
    if t.isEmpty then none else some t

def renderDiskMeta (m : DiskMeta) : String :=
  String.intercalate "\n" [
    s!"version={m.version}",
    s!"key={m.key}",
    s!"slot={m.slotName}",
    s!"deps={String.intercalate "," m.deps}",
    s!"ts_ms={m.tsMs}",
    s!"toolchain={m.toolchain}",
    s!"elab_sha={m.elabSha}",
    s!"ir_sha={m.irSha}",
    s!"axioms={String.intercalate "," m.axioms}",
    s!"declared_axioms={String.intercalate "," m.declaredAxioms}",
    s!"constants={String.intercalate "," m.constants}",
    s!"context_modules={String.intercalate "," m.contextModules}",
    s!"extra_ambient={String.intercalate "," m.extraAmbient}",
    ""
  ]

def parseDiskMeta (text : String) : Option DiskMeta :=
  let parsed := (text.splitOn "\n").foldl (init := ({} : DiskMeta)) fun acc rawLine =>
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then acc
    else
      match splitFirstEq line with
      | none => acc
      | some (k, v) =>
        let val := v.trimAscii.toString
        match k.trimAscii.toString with
        | "version"         => { acc with version := val }
        | "key"             => { acc with key := val }
        | "slot"            => { acc with slotName := val }
        | "deps"            => { acc with deps := splitCsvNonEmpty val }
        | "ts_ms"           => { acc with tsMs := val.toNat?.getD 0 }
        | "toolchain"       => { acc with toolchain := val }
        | "elab_sha"        => { acc with elabSha := val }
        | "ir_sha"          => { acc with irSha := val }
        | "axioms"          => { acc with axioms := splitCsvNonEmpty val }
        | "declared_axioms" => { acc with declaredAxioms := splitCsvNonEmpty val }
        | "constants"       => { acc with constants := splitCsvNonEmpty val }
        | "context_modules" => { acc with contextModules := splitCsvNonEmpty val }
        | "extra_ambient"   => { acc with extraAmbient := splitCsvNonEmpty val }
        | _                 => acc
  if parsed.version == "LOJITA_NIX_META_V1" && !parsed.key.isEmpty && !parsed.slotName.isEmpty then
    some parsed
  else
    none

end LojitaSys.Cache.Spec
