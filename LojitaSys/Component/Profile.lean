import LojitaCtx.Posix.Types
import Ownership.Base
import Ownership.Spec
import LojitaSys.Closure.Spec
import LojitaSys.Component.Spec

namespace LojitaSys.Component.Profile
open LojitaCtx.Posix Ownership.Spec LojitaSys.Closure.Spec LojitaSys.Component.Spec

/-- Strongly-structured fully qualified Lean declaration reference (`moduleName`, `declName`).
    Verified for existence and exact type signature by `LojitaAssembler` in `MetaM`. -/
structure DeclRef where
  moduleName : String
  declName   : String
  deriving Repr, DecidableEq, Inhabited

/-- Pluggable Mathematical System Package (`MathSysPkg`):
    connects a categorical `MathSystem` (`Stmt` + `Points`) to compiler verification gates
    and object-layer ambient context imports. -/
structure MathSysPkg where
  sysId             : String
  mathSystemDecl    : DeclRef
  allowedObjImports : List String
  worldPreludeFiles : List String
  highlightedDecls  : List DeclRef := []
  enableEvalFast    : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Object-layer environment & formal service context (`Ψ_obj / Θ_obj`) visible inside `src/*.lean`. -/
structure ObjectLayerEnv where
  mathSys            : MathSysPkg
  objServiceSpecs    : List String := []
  deliverableHasMain : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Scope-checked Role Specification within a `SystemProfile`. -/
structure RoleSpec where
  roleId            : String
  allowedScopeKinds : List ToolScopeKind
  metaTools         : List DeclRef
  objectEnv         : ObjectLayerEnv
  allowedChildRoles : List String := []
  defaultBackend    : String := "codex"
  defaultTimeoutMs  : Nat    := 600000
  deriving Repr, DecidableEq, Inhabited

/-- Local `Ownership` `LoopServer` activation policy entry emitted into `activation.conf`. -/
structure ServiceActivationEntry where
  serviceId : String
  policy    : ActivationPolicy
  deriving Repr, DecidableEq, Inhabited

/-- Top-level Declarative System Configuration (`SystemProfile` — Lojita's `configuration.nix`). -/
structure SystemProfile where
  profileName        : String
  roles              : List RoleSpec
  rootRole           : String
  defaultLeafRole    : String
  serviceActivations : List ServiceActivationEntry := [
    { serviceId := "checkpoint_srv", policy := .lazySocket (some 200) }
  ]
  maxConcurrency           : Nat := 4
  /-- Mount the programming-oriented empirical observation, interactive alignment & inter-layer fiber testing prompt (disable in pure fixed-theorem math profiles). -/
  enableEmpiricalObservation : Bool := true
  customGlobalPrompt       : String := ""
  deriving Repr, DecidableEq, Inhabited

/- ## Composable Role & Profile Algebra -/

/-- Append pluggable tools to a `RoleSpec` without duplicating existing `DeclRef` entries. -/
def RoleSpec.addTools (r : RoleSpec) (extra : List DeclRef) : RoleSpec :=
  { r with metaTools := r.metaTools ++ extra.filter (fun d => !r.metaTools.contains d) }

/-- Replace the mathematical system mounted in a `RoleSpec`'s object layer. -/
def RoleSpec.withMathSys (r : RoleSpec) (ms : MathSysPkg) : RoleSpec :=
  { r with objectEnv := { r.objectEnv with mathSys := ms } }

/-- Monotonically restrict `allowedChildRoles` to the intersection with `allowed`. -/
def RoleSpec.restrictChildRoles (r : RoleSpec) (allowed : List String) : RoleSpec :=
  { r with allowedChildRoles := r.allowedChildRoles.filter (fun cid => allowed.contains cid) }

/-- Declaratively set the list of child role IDs a role may delegate to. -/
def RoleSpec.withChildRoles (r : RoleSpec) (children : List String) : RoleSpec :=
  { r with allowedChildRoles := children }

/-- Check whether every scope kind in `r.allowedScopeKinds` stays within `ceiling`. -/
def RoleSpec.scopesWithin (r : RoleSpec) (ceiling : List ToolScopeKind) : Bool :=
  r.allowedScopeKinds.all (fun sk => ceiling.contains sk)

/-- Lower a declarative `RoleSpec` to its serialized `Closure.Spec.RoleManifest` record. -/
def RoleSpec.toRoleManifest (r : RoleSpec) : RoleManifest where
  roleId            := r.roleId.toUTF8.data.toList
  allowedChildRoles := r.allowedChildRoles.map (fun s => s.toUTF8.data.toList)
  allowedScopeKinds := r.allowedScopeKinds.map ToolScopeKind.toTagBytes
  mathSysId         := r.objectEnv.mathSys.sysId.toUTF8.data.toList
  mathSysMod        := r.objectEnv.mathSys.mathSystemDecl.moduleName.toUTF8.data.toList
  mathSysDecl       := r.objectEnv.mathSys.mathSystemDecl.declName.toUTF8.data.toList
  worldPreludeFiles := r.objectEnv.mathSys.worldPreludeFiles.map (fun s => s.toUTF8.data.toList)
  allowedObjImports := r.objectEnv.mathSys.allowedObjImports.map (fun s => s.toUTF8.data.toList)
  defaultBackend    := r.defaultBackend.toUTF8.data.toList
  defaultTimeoutMs  := r.defaultTimeoutMs
  enableEvalFast    := r.objectEnv.mathSys.enableEvalFast

/-- Look up a role by `roleId` in a `SystemProfile`. -/
def SystemProfile.findRole? (p : SystemProfile) (roleId : String) : Option RoleSpec :=
  p.roles.find? (fun r => r.roleId == roleId)

private def upsertRole (roles : List RoleSpec) (r : RoleSpec) : List RoleSpec :=
  if roles.any (fun x => x.roleId == r.roleId) then
    roles.map (fun x => if x.roleId == r.roleId then r else x)
  else
    roles ++ [r]

/-- Merge additional or overridden `RoleSpec`s into a `SystemProfile` (preserving roleId uniqueness). -/
def SystemProfile.mergeRoles (p : SystemProfile) (extra : List RoleSpec) : SystemProfile :=
  { p with roles := extra.foldl upsertRole p.roles }

/-- Convert profile service activation policies into an `ActivationConfTable` for `encodeActivationConf`. -/
def SystemProfile.toActivationConfTable (p : SystemProfile) : ActivationConfTable :=
  p.serviceActivations.map (fun e => (e.serviceId.toUTF8.data.toList, e.policy))

/-- Check that every role in `p` stays within a parent's scope ceiling (§8.4 dynamic sub-assembly). -/
def SystemProfile.checkCeiling (p : SystemProfile) (ceiling : List ToolScopeKind) :
    Except String Unit :=
  match p.roles.find? (fun r => !r.scopesWithin ceiling) with
  | some bad =>
    .error ("SCOPE_CEILING_VIOLATION: role `" ++ bad.roleId ++ "` exceeds parent scope ceiling")
  | none => .ok ()

private def findDupRoleId : List String → List String → Option String
  | [], _ => none
  | x :: xs, seen => if seen.contains x then some x else findDupRoleId xs (x :: seen)

/-- Check strict child-scope non-escalation across every role (`child.allowedScopeKinds ⊆ parent.allowedScopeKinds`). -/
def SystemProfile.checkChildScopeNonEscalation (p : SystemProfile)
    (includeRoot : Bool := false) : Except String Unit :=
  let rec goRoles : List RoleSpec → Except String Unit
    | [] => .ok ()
    | r :: rs =>
      if !includeRoot && r.roleId == p.rootRole then goRoles rs
      else
        match r.allowedChildRoles.find? (fun cid =>
          match p.findRole? cid with
          | none => true
          | some child => !child.scopesWithin r.allowedScopeKinds) with
        | some badChild =>
          .error ("CHILD_SCOPE_ESCALATION: role `" ++ r.roleId ++ "` cannot delegate to `" ++ badChild ++ "`")
        | none => goRoles rs
  goRoles p.roles

/-- Validate static profile contracts: unique roleIds, valid root/leaf roles, delegation closure,
    and non-root child-scope non-escalation. -/
def SystemProfile.validateStaticContracts (p : SystemProfile) : Except String Unit := do
  if p.profileName.isEmpty then throw "EMPTY_PROFILE_NAME"
  if p.roles.isEmpty then throw "EMPTY_ROLES"
  if p.roles.any (fun r => r.roleId.isEmpty) then throw "EMPTY_ROLE_ID"
  match findDupRoleId (p.roles.map (fun r => r.roleId)) [] with
  | some dup => throw ("DUPLICATE_ROLE_ID: " ++ dup)
  | none => pure ()
  if (p.findRole? p.rootRole).isNone then
    throw ("UNKNOWN_ROOT_ROLE: " ++ p.rootRole)
  match p.findRole? p.defaultLeafRole with
  | none => throw ("UNKNOWN_DEFAULT_LEAF_ROLE: " ++ p.defaultLeafRole)
  | some leaf =>
    if !leaf.allowedChildRoles.isEmpty then
      throw ("DEFAULT_LEAF_HAS_CHILDREN: " ++ p.defaultLeafRole)
  for r in p.roles do
    if !r.allowedChildRoles.isEmpty && !r.allowedScopeKinds.contains .metaOrch then
      throw ("MISSING_META_ORCH_SCOPE: role `" ++ r.roleId ++ "` declares allowedChildRoles")
    for cid in r.allowedChildRoles do
      if (p.findRole? cid).isNone then
        throw ("UNKNOWN_CHILD_ROLE: role `" ++ r.roleId ++ "` references `" ++ cid ++ "`")
  p.checkChildScopeNonEscalation false

end LojitaSys.Component.Profile
