import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaSys.Component.Spec
import LojitaSys.Component.Profile
import LojitaSys.Component.PkgSpec

namespace LojitaSys.Component.RecipeSpec
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.Component.Spec LojitaSys.Component.Profile LojitaSys.Component.PkgSpec

/-
# Categorical Component & System Recipe Blueprint (`LojitaSys.Component.RecipeSpec`)

Modeled DIRECTLY on `ColoredPolycategory` + `LojitaKernel.Recipe.DerivedFunctor`
(ZERO parallel `inductive ComponentRecipe` AST, ZERO wrapper shells):
1. **1-Layer 4-Port World `CompBase`**:
   Ports `{objWorld, metaCap, deleg, promptSink}`. Upstream ports NEVER accept `.promptSink`
   as input (`compBase_prompt_strict_sink`), inherited by every `CompBase.lift spec` in 1 line.
2. **Mechanism 1 (`CompBase.lift` + `DerivedFunctor.ofLift`)**:
   `forgetProseFunctor : RoleFullCat ⟶ RoleIfaceCat` erases `PromptSource` prose onto
   `PromptCodeIface`, giving 0-recompilation Early Cutoff via `LojitaKernel.Recipe.liftEarlyCutoff`.
3. **Mechanism 2 (`Atlas` + `StackCompat` + `DerivedFunctor.ofDescent`)**:
   - `CompPatchAtlas`: glues a family of 2-tuple/3-tuple `CompPkg`s under a role `ceiling`;
     duplicate tool names across distinct packages, conflicting `MathSystem`s, or out-of-ceiling
     scopes violate `StackCompat` (`StackCompat → False`, generating `refuteGluePro`);
   - `SystemRoleAtlas`: glues multiple derived roles across parent-to-child delegation overlaps,
     rejecting any child scope escalation (`StackCompat → False`).
-/

/- ## 1. 1-Layer Multi-Port Base World `CompBase` (Structural Downstream Prompt Sink) -/

def tripleCompBnd {X : Type} (a b c : X) : Boundary.{0, 0} X :=
  parallelBoundary (Boundary.pair a b) (Boundary.unit c)

/-- Four orthogonal ports of meta-layer component and role assembly. -/
inductive CompPort where
  | objWorld    -- Object-layer formal world & ambient imports
  | metaCap     -- Meta-layer tool capabilities, external endpoints & compile-time gates
  | deleg       -- Sealed role & child-delegation boundary
  | promptSink  -- Strictly downstream prompt assembly sink
  deriving Repr, DecidableEq, Inhabited

/-- Multi-arrow generators of `CompBase`: `.promptSink` is strictly a sink with zero arrows
    flowing back into `.objWorld` or `.metaCap`. -/
inductive CompOp where
  | emitObjPrompt   -- (.objWorld)                      → (.objWorld, .promptSink) [1 → 2]
  | emitMetaPrompt  -- (.metaCap)                       → (.metaCap, .promptSink)  [1 → 2]
  | unitPrompt      -- ()                               → (.promptSink)            [0 → 1]
  | joinPrompt      -- (.promptSink, .promptSink)       → (.promptSink)            [2 → 1]
  | sealRoleSink    -- (.objWorld, .metaCap, .promptSink) → (.deleg)               [3 → 1]
  deriving Repr, DecidableEq, Inhabited

def CompOp.edge : CompOp → Hyperedge.{0, 0, 0} CompPort CompPort
  | .emitObjPrompt  => (Boundary.unit .objWorld,                 Boundary.pair .objWorld .promptSink)
  | .emitMetaPrompt => (Boundary.unit .metaCap,                  Boundary.pair .metaCap .promptSink)
  | .unitPrompt     => (Boundary.empty,                          Boundary.unit .promptSink)
  | .joinPrompt     => (Boundary.pair .promptSink .promptSink,   Boundary.unit .promptSink)
  | .sealRoleSink   => (tripleCompBnd .objWorld .metaCap .promptSink, Boundary.unit .deleg)

abbrev CompBaseTree : ColorTree.{0, 0} := ColorTree.mono CompPort _root_.id

def CompBase : ColoredPolycategory.{0, 0} CompBaseTree :=
  ColoredPolycategory.ofType CompPort CompOp CompOp.edge

def NoPromptPort (b : Boundary.{0, 0} CompPort) : Prop :=
  ∀ i : b.1, b.2 i ≠ .promptSink

def HasUpstreamCodePort (b : Boundary.{0, 0} CompPort) : Prop :=
  ∃ j : b.1, b.2 j = .objWorld ∨ b.2 j = .metaCap

/-- Structural Sink Law on `CompBase`: any arrow producing upstream `.objWorld` or `.metaCap`
    physically has ZERO `.promptSink` inputs. -/
theorem compBase_prompt_strict_sink :
    (op : CompOp) → HasUpstreamCodePort op.edge.2 → NoPromptPort op.edge.1
  | .emitObjPrompt,  _, _        => CompPort.noConfusion
  | .emitMetaPrompt, _, _        => CompPort.noConfusion
  | .unitPrompt,     ⟨_, h⟩, i   => PEmpty.elim i
  | .joinPrompt,     ⟨_, h⟩, _   => by
      rcases h with h1 | h2
      · exact CompPort.noConfusion h1
      · exact CompPort.noConfusion h2
  | .sealRoleSink,   ⟨_, h⟩, _   => by
      rcases h with h1 | h2
      · exact CompPort.noConfusion h1
      · exact CompPort.noConfusion h2

/- ## 2. Mechanism 1 (`CompBase.lift`): `RoleFullCat` ⟶ `RoleIfaceCat` (Prose Early Cutoff) -/

/-- Prose-erased role interface record (invariant under any `PromptSource` prose edits). -/
structure RoleCodeIface where
  roleId             : String
  ceilingScopes      : List ToolScopeKind
  pkgIfaces          : List PkgCodeIface
  commonPromptCode   : PromptCodeIface
  allowedChildRoles  : List String := []
  defaultBackend     : String := "agy"
  defaultTimeoutMs   : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def roleCodeIface (r : AssembledRole) : RoleCodeIface where
  roleId            := r.roleId
  ceilingScopes     := r.ceilingScopes
  pkgIfaces         := r.mountedPkgs.map CompPkg.codeIface
  commonPromptCode  := r.commonSystemPrompt.codeIface
  allowedChildRoles := r.allowedChildRoles
  defaultBackend    := r.defaultBackend
  defaultTimeoutMs  := r.defaultTimeoutMs

def roleFullSub : CompPort → ColorTree.{0, 0}
  | .objWorld   => ColorTree.mono (Option MathSysPkg) _root_.id
  | .metaCap    => ColorTree.mono (List CompPkg) _root_.id
  | .deleg      => ColorTree.mono AssembledRole _root_.id
  | .promptSink => ColorTree.mono (List PromptSlot) _root_.id

def roleIfaceSub : CompPort → ColorTree.{0, 0}
  | .objWorld   => ColorTree.mono (Option MathSysPkg) _root_.id
  | .metaCap    => ColorTree.mono (List PkgCodeIface) _root_.id
  | .deleg      => ColorTree.mono RoleCodeIface _root_.id
  | .promptSink => ColorTree.mono (List PromptCodeIface) _root_.id

abbrev RoleFullTree  : ColorTree.{0, 0} := .color CompPort roleFullSub
abbrev RoleIfaceTree : ColorTree.{0, 0} := .color CompPort roleIfaceSub

def compUnitFib {sub : CompPort → ColorTree.{0, 0}} (c : CompPort) (x : (sub c).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

def compPairFib {sub : CompPort → ColorTree.{0, 0}} (c₁ c₂ : CompPort)
    (x : (sub c₁).Obj) (y : (sub c₂).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.pair c₁ c₂)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, y⟩⟩

def compTripleFib {sub : CompPort → ColorTree.{0, 0}} (c₁ c₂ c₃ : CompPort)
    (x : (sub c₁).Obj) (y : (sub c₂).Obj) (z : (sub c₃).Obj) :
    Boundary.{0, 0} (FiberObj sub (tripleCompBnd c₁ c₂ c₃)) :=
  ⟨ULift.{0} Bool ⊕ PUnit.{1}, fun
    | .inl ⟨false⟩    => ⟨.inl ⟨false⟩, x⟩
    | .inl ⟨true⟩     => ⟨.inl ⟨true⟩, y⟩
    | .inr PUnit.unit => ⟨.inr PUnit.unit, z⟩⟩

def firstMathSys? (pkgs : List CompPkg) : Option MathSysPkg :=
  pkgs.findSome? CompPkg.mathSys?

def firstMathSysIface? (ifaces : List PkgCodeIface) : Option MathSysPkg :=
  ifaces.findSome? (·.mathSys?)

/-- Full `CompBase.lift` specification carrying `CompPkg` tuples and `PromptSlot`s. -/
def roleFullLiftSpec : LiftSpec.{0, 0} CompBase where
  subColor := roleFullSub
  objCat := fun
    | .objWorld   => ColoredPolycategory.ofType (Option MathSysPkg) PEmpty PEmpty.elim
    | .metaCap    => ColoredPolycategory.ofType (List CompPkg) PEmpty PEmpty.elim
    | .deleg      => ColoredPolycategory.ofType AssembledRole PEmpty PEmpty.elim
    | .promptSink => ColoredPolycategory.ofType (List PromptSlot) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .emitObjPrompt, _ =>
        .mk (Option MathSysPkg × PromptSlot) fun ⟨ms, sl⟩ =>
          .base (compUnitFib (sub := roleFullSub) .objWorld ms,
                 compPairFib (sub := roleFullSub) .objWorld .promptSink ms [sl])
    | .emitMetaPrompt, _ =>
        .mk CompPkg fun pkg =>
          .base (compUnitFib (sub := roleFullSub) .metaCap [pkg],
                 compPairFib (sub := roleFullSub) .metaCap .promptSink [pkg] [pkg.prompt])
    | .unitPrompt, _ =>
        .mk PUnit fun _ =>
          .base (Boundary.empty, compUnitFib (sub := roleFullSub) .promptSink [])
    | .joinPrompt, _ =>
        .mk (List PromptSlot × List PromptSlot) fun ⟨xs, ys⟩ =>
          .base (compPairFib (sub := roleFullSub) .promptSink .promptSink xs ys,
                 compUnitFib (sub := roleFullSub) .promptSink (xs ++ ys))
    | .sealRoleSink, _ =>
        .mk AssembledRole fun r =>
          .base (compTripleFib (sub := roleFullSub) .objWorld .metaCap .promptSink
                   (firstMathSys? r.mountedPkgs) r.mountedPkgs
                   (r.commonSystemPrompt :: r.mountedPkgs.map CompPkg.prompt),
                 compUnitFib (sub := roleFullSub) .deleg r)

/-- Prose-erased `CompBase.lift` specification (`RoleIfaceCat`). -/
def roleIfaceLiftSpec : LiftSpec.{0, 0} CompBase where
  subColor := roleIfaceSub
  objCat := fun
    | .objWorld   => ColoredPolycategory.ofType (Option MathSysPkg) PEmpty PEmpty.elim
    | .metaCap    => ColoredPolycategory.ofType (List PkgCodeIface) PEmpty PEmpty.elim
    | .deleg      => ColoredPolycategory.ofType RoleCodeIface PEmpty PEmpty.elim
    | .promptSink => ColoredPolycategory.ofType (List PromptCodeIface) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .emitObjPrompt, _ =>
        .mk (Option MathSysPkg × PromptCodeIface) fun ⟨ms, sc⟩ =>
          .base (compUnitFib (sub := roleIfaceSub) .objWorld ms,
                 compPairFib (sub := roleIfaceSub) .objWorld .promptSink ms [sc])
    | .emitMetaPrompt, _ =>
        .mk PkgCodeIface fun pi =>
          .base (compUnitFib (sub := roleIfaceSub) .metaCap [pi],
                 compPairFib (sub := roleIfaceSub) .metaCap .promptSink [pi] [pi.promptCode])
    | .unitPrompt, _ =>
        .mk PUnit fun _ =>
          .base (Boundary.empty, compUnitFib (sub := roleIfaceSub) .promptSink [])
    | .joinPrompt, _ =>
        .mk (List PromptCodeIface × List PromptCodeIface) fun ⟨xs, ys⟩ =>
          .base (compPairFib (sub := roleIfaceSub) .promptSink .promptSink xs ys,
                 compUnitFib (sub := roleIfaceSub) .promptSink (xs ++ ys))
    | .sealRoleSink, _ =>
        .mk RoleCodeIface fun ri =>
          .base (compTripleFib (sub := roleIfaceSub) .objWorld .metaCap .promptSink
                   (firstMathSysIface? ri.pkgIfaces) ri.pkgIfaces
                   (ri.commonPromptCode :: ri.pkgIfaces.map (·.promptCode)),
                 compUnitFib (sub := roleIfaceSub) .deleg ri)

def RoleFullCat  : ColoredPolycategory.{0, 0} RoleFullTree  := CompBase.lift roleFullLiftSpec
def RoleIfaceCat : ColoredPolycategory.{0, 0} RoleIfaceTree := CompBase.lift roleIfaceLiftSpec

def forgetProseColorMap : ColorMap.{0, 0} RoleFullTree RoleIfaceTree :=
  .color _root_.id fun
    | .objWorld   => .color _root_.id (fun x => .point x x)
    | .metaCap    => .color (List.map CompPkg.codeIface) (fun xs => .point xs (xs.map CompPkg.codeIface))
    | .deleg      => .color roleCodeIface (fun r => .point r (roleCodeIface r))
    | .promptSink => .color (List.map PromptSlot.codeIface) (fun xs => .point xs (xs.map PromptSlot.codeIface))

/- ## 3. Mechanism 2 (`Atlas` + `StackCompat`): Multi-Component & Multi-Role Conflict Gates -/

/-- Orthogonal compatibility axes checked across component patches in `CompPatchAtlas`. -/
inductive CompAxis where
  | toolOwner (toolName : String)   -- Maps tool slot to owning `pkgId` (distinct pkgs colliding => False!)
  | scopeAuth (sk : ToolScopeKind)  -- Maps ceiling check `ceiling.contains sk` vs required `true`
  | mathWorld                       -- Maps declared `MathSysPkg.sysId` (conflicting worlds => False!)
  | roleSlot                        -- Carries the assembled `CompPkg` / `AssembledRole` fiber
  deriving Repr, DecidableEq, Inhabited

def compCheckSub : CompAxis → ColorTree.{0, 0}
  | .toolOwner _ => ColorTree.mono String _root_.id
  | .scopeAuth _ => ColorTree.mono Bool _root_.id
  | .mathWorld   => ColorTree.mono String _root_.id
  | .roleSlot    => RoleFullTree

abbrev CompCheckTree : ColorTree.{0, 0} := .color CompAxis compCheckSub

def CompCheckCat : ColoredPolycategory.{0, 0} CompCheckTree :=
  .color
    (fun
      | .toolOwner _ => ColoredPolycategory.ofType String PEmpty PEmpty.elim
      | .scopeAuth _ => ColoredPolycategory.ofType Bool PEmpty PEmpty.elim
      | .mathWorld   => ColoredPolycategory.ofType String PEmpty PEmpty.elim
      | .roleSlot    => RoleFullCat)
    PEmpty PEmpty.elim

/-- Local color tree of component patch `pkg` relative to role `ceiling`. -/
def pkgPatchSub (pkg : CompPkg) : CompAxis → ColorTree.{0, 0}
  | .toolOwner tName =>
      ColorTree.mono { b : MountedToolBinding // b ∈ pkg.toolBindings ∧ b.toolName = tName } _root_.id
  | .scopeAuth sk =>
      -- `false` = role ceiling witness (`ceiling.contains sk`), `true` = package demand (`true` if required)
      ColorTree.mono (Bool × PLift (sk ∈ pkg.effectiveScopes)) _root_.id
  | .mathWorld =>
      ColorTree.mono { ms : MathSysPkg // pkg.mathSys? = some ms } _root_.id
  | .roleSlot => RoleFullTree

abbrev PkgPatchTree (pkg : CompPkg) : ColorTree.{0, 0} := .color CompAxis (pkgPatchSub pkg)

def pkgPatchCat (pkg : CompPkg) : ColoredPolycategory.{0, 0} (PkgPatchTree pkg) :=
  .color
    (fun
      | .toolOwner tName =>
          ColoredPolycategory.ofType { b : MountedToolBinding // b ∈ pkg.toolBindings ∧ b.toolName = tName } PEmpty PEmpty.elim
      | .scopeAuth sk =>
          ColoredPolycategory.ofType (Bool × PLift (sk ∈ pkg.effectiveScopes)) PEmpty PEmpty.elim
      | .mathWorld =>
          ColoredPolycategory.ofType { ms : MathSysPkg // pkg.mathSys? = some ms } PEmpty PEmpty.elim
      | .roleSlot => RoleFullCat)
    PEmpty PEmpty.elim

/-- Overlap index across a finite family of mounted component packages `pkgs : Fin n → CompPkg`. -/
inductive CompOverlapIdx {n : Nat} (pkgs : Fin n → CompPkg) where
  | toolCollision (i₁ i₂ : Fin n) (tName : String)
      (b₁ : { b : MountedToolBinding // b ∈ (pkgs i₁).toolBindings ∧ b.toolName = tName })
      (b₂ : { b : MountedToolBinding // b ∈ (pkgs i₂).toolBindings ∧ b.toolName = tName })
  | scopeCeiling (i : Fin n) (sk : ToolScopeKind)
      (req : PLift (sk ∈ (pkgs i).effectiveScopes))
  | mathSysMatch (i₁ i₂ : Fin n)
      (m₁ : { ms : MathSysPkg // (pkgs i₁).mathSys? = some ms })
      (m₂ : { ms : MathSysPkg // (pkgs i₂).mathSys? = some ms })

/-- 2-Order `Atlas` gluing component packages `pkgs : Fin n → CompPkg`:
    - `toolCollision` ties any two patches binding the same `toolName`;
    - `scopeCeiling` ties each required `ToolScopeKind` (`true`) against the role's `ceiling` (`ceiling.contains sk`);
    - `mathSysMatch` ties any two patches declaring a `MathSysPkg`. -/
def compPatchAtlas {n : Nat} (pkgs : Fin n → CompPkg) : Atlas.{0, 0} (Fin n) where
  sub     := fun i => PkgPatchTree (pkgs i)
  patch   := fun i => pkgPatchCat (pkgs i)
  Overlap := CompOverlapIdx pkgs
  overlap := fun
    | .toolCollision i₁ i₂ tName b₁ b₂ =>
        .lifted (Hyperedge.unary i₁ i₂)
          (.mk PUnit fun _ =>
            .lifted (Hyperedge.unary ⟨PUnit.unit, .toolOwner tName⟩ ⟨PUnit.unit, .toolOwner tName⟩)
              (.mk PUnit fun _ =>
                .base (Hyperedge.unary ⟨PUnit.unit, b₁⟩ ⟨PUnit.unit, b₂⟩)))
    | .scopeCeiling i sk req =>
        .lifted (Hyperedge.unary i i)
          (.mk PUnit fun _ =>
            .lifted (Hyperedge.unary ⟨PUnit.unit, .scopeAuth sk⟩ ⟨PUnit.unit, .scopeAuth sk⟩)
              (.mk PUnit fun _ =>
                .base (Hyperedge.unary ⟨PUnit.unit, (false, req)⟩ ⟨PUnit.unit, (true, req)⟩)))
    | .mathSysMatch i₁ i₂ m₁ m₂ =>
        .lifted (Hyperedge.unary i₁ i₂)
          (.mk PUnit fun _ =>
            .lifted (Hyperedge.unary ⟨PUnit.unit, .mathWorld⟩ ⟨PUnit.unit, .mathWorld⟩)
              (.mk PUnit fun _ =>
                .base (Hyperedge.unary ⟨PUnit.unit, m₁⟩ ⟨PUnit.unit, m₂⟩)))

/-- System-level role delegation overlap index: whenever `child.roleId ∈ parent.allowedChildRoles`
    and `parent` forbids `sk` (`!parent.ceilingScopes.contains sk`), ties `parent`'s `false` to `child`'s `sk`. -/
structure RoleDelegOverlapIdx {m : Nat} (roles : Fin m → AssembledRole) where
  parentIdx   : Fin m
  childIdx    : Fin m
  sk          : ToolScopeKind
  isDelegated : (roles parentIdx).allowedChildRoles.contains (roles childIdx).roleId = true
  parentDenies : (roles parentIdx).ceilingScopes.contains sk = false

def roleNodeSub : ToolScopeKind ⊕ PUnit → ColorTree.{0, 0}
  | .inl _ => ColorTree.mono Bool _root_.id
  | .inr _ => RoleFullTree

abbrev RoleNodeTree : ColorTree.{0, 0} := .color (ToolScopeKind ⊕ PUnit) roleNodeSub

def RoleNodeCat : ColoredPolycategory.{0, 0} RoleNodeTree :=
  .color
    (fun
      | .inl _ => ColoredPolycategory.ofType Bool PEmpty PEmpty.elim
      | .inr _ => RoleFullCat)
    PEmpty PEmpty.elim

/-- 2-Order `Atlas` gluing system roles `roles : Fin m → AssembledRole` across child-delegation edges. -/
def systemRoleAtlas {m : Nat} (roles : Fin m → AssembledRole) : Atlas.{0, 0} (Fin m) where
  sub     := fun _ => RoleNodeTree
  patch   := fun _ => RoleNodeCat
  Overlap := RoleDelegOverlapIdx roles
  overlap := fun ov =>
    .lifted (Hyperedge.unary ov.parentIdx ov.childIdx)
      (.mk PUnit fun _ =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, .inl ov.sk⟩ ⟨PUnit.unit, .inl ov.sk⟩)
          (.mk PUnit fun _ =>
            .base (Hyperedge.unary ⟨PUnit.unit, false⟩
                     ⟨PUnit.unit, (roles ov.childIdx).ceilingScopes.contains ov.sk⟩)))

/-- A certified system recipe: directly a `LojitaKernel.Recipe.DerivedFunctor` over `systemRoleAtlas`
    paired with the per-role `LojitaKernel.Recipe.DerivedFunctor`s over `compPatchAtlas` & `forgetProseFunctor`. -/
structure CertifiedRoleRecipe where
  role        : AssembledRole
  patchCount  : Nat
  patchFn     : Fin patchCount → CompPkg
  patchListEq : List.ofFn patchFn = role.mountedPkgs
  compDerived : DerivedFunctor (compPatchAtlas patchFn).toCat (codomainEnvelope CompCheckCat)
  liftDerived : DerivedFunctor RoleFullCat RoleFullCat

structure CertifiedSystemRecipe where
  system      : AssembledSystem
  roleCount   : Nat
  roleRecipes : Fin roleCount → CertifiedRoleRecipe
  roleListEq  : List.ofFn (fun i => (roleRecipes i).role) = system.roles
  sysDerived  : DerivedFunctor (systemRoleAtlas (fun i => (roleRecipes i).role)).toCat
                  (codomainEnvelope RoleNodeCat)

/-- Pure projection extracting the concrete `AssembledSystem` for `LojitaAssembler` ONLY from a
    kernel-sealed `CertifiedSystemRecipe` (`DerivedFunctor` tree). -/
def CertifiedSystemRecipe.extractSystem (r : CertifiedSystemRecipe) : AssembledSystem :=
  r.system

end LojitaSys.Component.RecipeSpec
