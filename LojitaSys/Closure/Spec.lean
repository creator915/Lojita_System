import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.WireFunctor
import Ownership.Spec
import LojitaSys.Closure.Sha256

namespace LojitaSys.Closure.Spec
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec LojitaSys.Closure.Sha256

/-- Canonical `(moduleName, ModSeal.snapHash)` entry committed into a derivation preimage. -/
structure ModSealEntry where
  modName  : Bytes
  snapHash : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Canonical `(toolName, binarySha256)` entry for pinned external CLI tools. -/
structure ExtToolHashEntry where
  toolName  : Bytes
  binSha256 : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- Input-addressed derivation manifest hashed to compute `drvKey` (§7.2). -/
structure DrvInputManifest where
  assemblerBinSha256 : Bytes
  profileDeclName    : Bytes
  profileModSnapHash : Bytes
  componentModSeals  : List ModSealEntry
  externalToolHashes : List ExtToolHashEntry
  deriving Repr, DecidableEq, Inhabited

/-- Top-level `closure.manifest` record stored at the root of every `LJT1` `SystemClosure` (§7.3). -/
structure ClosureManifest where
  drvKey          : Bytes
  profileName     : Bytes
  rootRole        : Bytes
  defaultLeafRole : Bytes
  roleIds         : List Bytes := []
  maxConcurrency  : Nat := 4
  deriving Repr, DecidableEq, Inhabited

/-- Per-role `role.manifest` record stored under `roles/<roleId>/role.manifest` (§7.3 & §8.2). -/
structure RoleManifest where
  roleId            : Bytes
  allowedChildRoles : List Bytes := []
  allowedScopeKinds : List Bytes := []
  mathSysId         : Bytes
  mathSysMod        : Bytes
  mathSysDecl       : Bytes
  worldPreludeFiles : List Bytes := []
  allowedObjImports : List Bytes := []
  defaultBackend    : Bytes
  defaultTimeoutMs  : Nat := 600000
  enableEvalFast    : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Policy table matching `Ownership.PosixFunctor.ActivationPolicyTable` (`activation.conf`). -/
abbrev ActivationConfTable := List (Bytes × ActivationPolicy)

/-- Check whether a parent role manifest permits delegating to `childRole`. -/
def RoleManifest.allowsChildRole (rm : RoleManifest) (childRole : Bytes) : Bool :=
  rm.allowedChildRoles.contains childRole

/-- Check whether a role manifest permits a canonical `ToolScopeKind` tag. -/
def RoleManifest.allowsScopeTag (rm : RoleManifest) (scopeTag : Bytes) : Bool :=
  rm.allowedScopeKinds.contains scopeTag

/-- Total lexicographic byte-list comparison used for canonical derivation sorting. -/
def bytesLt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then bytesLt as bs else a < b

private def insertModEntry (e : ModSealEntry) : List ModSealEntry → List ModSealEntry
  | [] => [e]
  | x :: xs => if bytesLt e.modName x.modName then e :: x :: xs else x :: insertModEntry e xs

/-- Canonically sort `ModSealEntry` records by `modName` (total insertion sort). -/
def sortModEntries : List ModSealEntry → List ModSealEntry
  | [] => []
  | x :: xs => insertModEntry x (sortModEntries xs)

private def insertExtEntry (e : ExtToolHashEntry) : List ExtToolHashEntry → List ExtToolHashEntry
  | [] => [e]
  | x :: xs => if bytesLt e.toolName x.toolName then e :: x :: xs else x :: insertExtEntry e xs

/-- Canonically sort `ExtToolHashEntry` records by `toolName` (total insertion sort). -/
def sortExtToolEntries : List ExtToolHashEntry → List ExtToolHashEntry
  | [] => []
  | x :: xs => insertExtEntry x (sortExtToolEntries xs)

/-- ASCII magic prefix `"LOJITA_DRV_V1"` for canonical input-addressed derivation hashing. -/
def drvMagicV1 : Bytes :=
  [76, 79, 74, 73, 84, 65, 95, 68, 82, 86, 95, 86, 49]

/-- Canonical length-prefixed byte preimage for `LOJITA_DRV_V1` (§7.2). -/
def drvPreimage (m : DrvInputManifest) : Bytes :=
  let mods := sortModEntries m.componentModSeals
  let exts := sortExtToolEntries m.externalToolHashes
  let modBytes := mods.foldl (fun acc e => acc ++ packChunk e.modName ++ packChunk e.snapHash) []
  let extBytes := exts.foldl (fun acc e => acc ++ packChunk e.toolName ++ packChunk e.binSha256) []
  drvMagicV1 ++
  packChunk m.assemblerBinSha256 ++
  packChunk m.profileDeclName ++
  packChunk m.profileModSnapHash ++
  u32be mods.length ++ modBytes ++
  u32be exts.length ++ extBytes

/-- Canonical 64-byte lowercase ASCII hex `drvKey` (`LOJITA_DRV_V1`). -/
def computeDrvKeyBytes (m : DrvInputManifest) : Bytes :=
  sha256HexBytes (drvPreimage m)

/-- Canonical 64-character lowercase hex `drvKey` `String` (`LOJITA_DRV_V1`). -/
def computeDrvKey (m : DrvInputManifest) : String :=
  sha256Hex (drvPreimage m)

theorem computeDrvKeyBytes_length (m : DrvInputManifest) :
    (computeDrvKeyBytes m).length = 64 :=
  sha256HexBytes_length (drvPreimage m)

/-- Framing validity predicate ensuring every encoded field of `ClosureManifest` fits in `u32be`. -/
def ClosureManifest.Valid (c : ClosureManifest) : Prop :=
  U32Small c.drvKey.length ∧
  U32Small c.profileName.length ∧
  U32Small c.rootRole.length ∧
  U32Small c.defaultLeafRole.length ∧
  U32Small c.roleIds.length ∧
  (∀ r ∈ c.roleIds, U32Small (r.length + 4)) ∧
  U32Small c.maxConcurrency

/-- Framing validity predicate ensuring every encoded field of `RoleManifest` fits in `u32be`. -/
def RoleManifest.Valid (r : RoleManifest) : Prop :=
  U32Small r.roleId.length ∧
  U32Small r.allowedChildRoles.length ∧
  (∀ c ∈ r.allowedChildRoles, U32Small (c.length + 4)) ∧
  U32Small r.allowedScopeKinds.length ∧
  (∀ s ∈ r.allowedScopeKinds, U32Small (s.length + 4)) ∧
  U32Small r.mathSysId.length ∧
  U32Small r.mathSysMod.length ∧
  U32Small r.mathSysDecl.length ∧
  U32Small r.worldPreludeFiles.length ∧
  (∀ f ∈ r.worldPreludeFiles, U32Small (f.length + 4)) ∧
  U32Small r.allowedObjImports.length ∧
  (∀ i ∈ r.allowedObjImports, U32Small (i.length + 4)) ∧
  U32Small r.defaultBackend.length ∧
  U32Small r.defaultTimeoutMs

end LojitaSys.Closure.Spec
