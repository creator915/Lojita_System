import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaKernel.Recipe
import LojitaSys.Cache.Spec
import LojitaSys.Resource.ElementSpec

namespace LojitaSys.Cache.RecipeCache
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.Recipe
open LojitaSys.Cache.Spec LojitaSys.Resource.ElementSpec

/-
# NixOS Dual-Mechanism Multi-Port Recipe Cache (`LojitaSys.Cache.RecipeCache` — Blueprint)

Modeled DIRECTLY in `ColoredPolycategory` (zero parallel recipe/plan inductives, zero packed
`L1L2NixStore` / `SoundCaStore` state structs, zero hardcoded `CacheConfig`, zero copied `ValidChain`):
1. `NixBase : ColoredPolycategory (ColorTree.mono NixPort id)` with 4 separate ports
   `{.l1, .l2, .drv, .art}`:
   - `evalDrv : (.l1, .l2, .drv) → (.l1, .l2, .art)` (native `3 → 3` multi-arrow);
   - `gcL1    : (.l1) → (.l1)` (physically has NO `.l2` port — L2 immutability is structural!);
   - `pinL2` / `unpinL2 : (.l2) → (.l2)` (physically have NO `.l1` port!).
2. `SoundStore eval keyOf`: standard Lean subtype `{ s : CaStore Art // s.Closed ∧ StoreSound eval keyOf s }`
   with zero-magic-number `insertClosed` (all eviction delegated to pluggable `EvictStrategy`).
3. `RecipeHash`: Nix content-addressed `drvKey`, `ifaceKey`, `compatKey`, and exact DAG
   `directDeps` computed directly by structural recursion on `LojitaKernel.Recipe.Recipe`.
-/

/- ## 1. Native Multi-Port `T0` World `NixBase` (No Packed State Structs) -/

/-- Three-port boundary `(a, b, c)` via `parallelBoundary` (zero `List`, zero `×` packing). -/
def tripleBnd {X : Type} (a b c : X) : Boundary.{0, 0} X :=
  parallelBoundary (Boundary.pair a b) (Boundary.unit c)

/-- Four orthogonal ports of a two-tier NixOS content-addressed cache. -/
inductive NixPort where
  | l1   -- Volatile per-worker RAM `CaStore`
  | l2   -- Shared immutable cross-worker disk `CaStore`
  | drv  -- Input derivation
  | art  -- Evaluated content-addressed artifact
  deriving Repr, DecidableEq, Inhabited

/-- Native `n → m` multi-arrows of `NixBase`: frame isolation (`gcL1` cannot touch `.l2`,
    `pinL2`/`unpinL2` cannot touch `.l1`) is structural in the base world. -/
inductive NixOp where
  | evalDrv  -- (.l1, .l2, .drv) → (.l1, .l2, .art)   [3 → 3]
  | gcL1     -- (.l1)            → (.l1)              [1 → 1, zero `.l2` port!]
  | pinL2    -- (.l2)            → (.l2)              [1 → 1, zero `.l1` port!]
  | unpinL2  -- (.l2)            → (.l2)              [1 → 1, zero `.l1` port!]
  deriving Repr, DecidableEq, Inhabited

def NixOp.edge : NixOp → Hyperedge.{0, 0, 0} NixPort NixPort
  | .evalDrv => (tripleBnd .l1 .l2 .drv, tripleBnd .l1 .l2 .art)
  | .gcL1    => (Boundary.unit .l1,      Boundary.unit .l1)
  | .pinL2   => (Boundary.unit .l2,      Boundary.unit .l2)
  | .unpinL2 => (Boundary.unit .l2,      Boundary.unit .l2)

abbrev NixBaseTree : ColorTree.{0, 0} := ColorTree.mono NixPort _root_.id

def NixBase : ColoredPolycategory.{0, 0} NixBaseTree :=
  ColoredPolycategory.ofType NixPort NixOp NixOp.edge

/-- Structural non-interference predicates on `NixBase` boundaries. -/
def NoL2Port (b : Boundary.{0, 0} NixPort) : Prop := ∀ i : b.1, b.2 i ≠ .l2
def NoL1Port (b : Boundary.{0, 0} NixPort) : Prop := ∀ i : b.1, b.2 i ≠ .l1

/-- Any `NixBase.lift spec` automatically inherits structural L1/L2 port isolation in 1 line. -/
theorem NixBase.lift_gcL1_noL2 (spec : LiftSpec.{0, 0} NixBase) (l : spec.L .gcL1) :
    NoL2Port ((NixBase.lift spec).arrowEdge ⟨.gcL1, l⟩).1 ∧
    NoL2Port ((NixBase.lift spec).arrowEdge ⟨.gcL1, l⟩).2 :=
  ⟨fun _ h => NixPort.noConfusion h, fun _ h => NixPort.noConfusion h⟩

theorem NixBase.lift_pinL2_noL1 (spec : LiftSpec.{0, 0} NixBase) (l : spec.L .pinL2) :
    NoL1Port ((NixBase.lift spec).arrowEdge ⟨.pinL2, l⟩).1 ∧
    NoL1Port ((NixBase.lift spec).arrowEdge ⟨.pinL2, l⟩).2 :=
  ⟨fun _ h => NixPort.noConfusion h, fun _ h => NixPort.noConfusion h⟩

/- ## 2. Zero-Magic-Number Closed & Sound `CaStore` Subtype (Zero Struct Shell) -/

/-- Pure closure-preserving insert with transitive refresh — ZERO hardcoded `CacheConfig`
    capacity or watermark thresholds (all eviction is delegated to pluggable `EvictStrategy`). -/
def insertClosed {α : Type} (s : CaStore α) (entry : CaEntry α) : CaStore α :=
  let entry' := { entry with lastTouch := s.tick + 1 }
  let s1 : CaStore α := {
    tick      := s.tick + 1
    entries   := setKey entry'.key entry' s.entries
    liveHeads := setSlot entry'.slotName entry'.key s.liveHeads
  }
  s1.touchClosure entry'.key

/-- Content-address soundness: every entry stored under `keyOf d` equals `eval d`. -/
def StoreSound {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey)
    (s : CaStore Art) : Prop :=
  ∀ (d : Drv) (e : CaEntry Art), s.get? (keyOf d) = some e → e.val = eval d

/-- Certified closed & sound Nix `CaStore` as a direct Lean subtype (no wrapper struct). -/
abbrev SoundStore {Drv Art : Type} (eval : Drv → Art) (keyOf : Drv → ContentKey) : Type :=
  { s : CaStore Art // s.Closed ∧ StoreSound eval keyOf s }

/- ## 3. Pure Uncached `NixBase.lift` Specification (`nixPureCat`) -/

def nixPureSub (Drv Art : Type) : NixPort → ColorTree.{0, 0}
  | .l1  => ColorTree.mono PUnit _root_.id
  | .l2  => ColorTree.mono PUnit _root_.id
  | .drv => ColorTree.mono Drv _root_.id
  | .art => ColorTree.mono Art _root_.id

abbrev NixPureTree (Drv Art : Type) : ColorTree.{0, 0} := .color NixPort (nixPureSub Drv Art)

def nixUnitFib {sub : NixPort → ColorTree.{0, 0}} (c : NixPort) (x : (sub c).Obj) :
    Boundary.{0, 0} (FiberObj sub (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

def nixTripleFib {sub : NixPort → ColorTree.{0, 0}} (c₁ c₂ c₃ : NixPort)
    (x : (sub c₁).Obj) (y : (sub c₂).Obj) (z : (sub c₃).Obj) :
    Boundary.{0, 0} (FiberObj sub (tripleBnd c₁ c₂ c₃)) :=
  ⟨ULift.{0} Bool ⊕ PUnit.{1}, fun
    | .inl ⟨false⟩    => ⟨.inl ⟨false⟩, x⟩
    | .inl ⟨true⟩     => ⟨.inl ⟨true⟩, y⟩
    | .inr PUnit.unit => ⟨.inr PUnit.unit, z⟩⟩

def nixPureLiftSpec {Drv Art : Type} (eval : Drv → Art) : LiftSpec.{0, 0} NixBase where
  subColor := nixPureSub Drv Art
  objCat := fun
    | .l1  => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
    | .l2  => ColoredPolycategory.ofType PUnit PEmpty PEmpty.elim
    | .drv => ColoredPolycategory.ofType Drv PEmpty PEmpty.elim
    | .art => ColoredPolycategory.ofType Art PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .evalDrv, _ =>
        .mk Drv fun d =>
          .base (nixTripleFib (sub := nixPureSub Drv Art) .l1 .l2 .drv .unit .unit d,
                 nixTripleFib (sub := nixPureSub Drv Art) .l1 .l2 .art .unit .unit (eval d))
    | .gcL1, _ =>
        .mk PUnit fun _ =>
          .base (nixUnitFib (sub := nixPureSub Drv Art) .l1 .unit,
                 nixUnitFib (sub := nixPureSub Drv Art) .l1 .unit)
    | .pinL2, _ =>
        .mk PUnit fun _ =>
          .base (nixUnitFib (sub := nixPureSub Drv Art) .l2 .unit,
                 nixUnitFib (sub := nixPureSub Drv Art) .l2 .unit)
    | .unpinL2, _ =>
        .mk PUnit fun _ =>
          .base (nixUnitFib (sub := nixPureSub Drv Art) .l2 .unit,
                 nixUnitFib (sub := nixPureSub Drv Art) .l2 .unit)

def nixPureCat {Drv Art : Type} (eval : Drv → Art) :
    ColoredPolycategory.{0, 0} (NixPureTree Drv Art) :=
  NixBase.lift (nixPureLiftSpec eval)

/- ## 4. Direct NixOS Content-Addressing & DAG Deps on `LojitaKernel.Recipe` -/

/-- Polymorphic Nix hash valuation directly over `LojitaKernel.Recipe.Recipe`:
    - `ifaceKey` depends ONLY on `ColorMap` (decoupled from internal `ColorFunctor` arrows);
    - `compatKey` depends ONLY on `(Atlas.overlap, fun i => cmKey (cms i))`. -/
structure RecipeHash.{u, w} where
  toolchain    : String
  cmKey        : {c₁ c₂ : ColorTree.{u, w}} → ColorMap c₁ c₂ → ContentKey
  fnKey        : {c₁ c₂ : ColorTree.{u, w}} →
                 {E₁ : ColoredPolycategory.{u, w} c₁} →
                 {E₂ : ColoredPolycategory.{u, w} c₂} →
                 BundledColorFunctor E₁ E₂ → ContentKey
  ovKey        : {I : Type w} → Atlas.{u, w} I → ContentKey
  famKey       : {I : Type w} → (I → ContentKey) → ContentKey
  patchDepList : {I : Type w} → (I → ContentKey) → List ContentKey

def RecipeHash.ifaceKey.{u, w} (rh : RecipeHash.{u, w})
    {c₁ c₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (f : BundledColorFunctor E₁ E₂) : ContentKey :=
  rh.cmKey f.colorMap

def RecipeHash.compatKey.{u, w} (rh : RecipeHash.{u, w})
    {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (cms : (i : I) → ColorMap (A.sub i) cD) : ContentKey :=
  computeDerivationKey rh.toolchain "recipe:compat" (rh.ovKey A)
    (rh.famKey (fun i => rh.cmKey (cms i))) []

/-- Structural Nix input-addressed derivation hash directly over `LojitaKernel.Recipe.Recipe`. -/
def RecipeHash.drvKey.{u, w} (rh : RecipeHash.{u, w}) :
    {c₁ c₂ : ColorTree.{u, w}} →
    {E₁ : ColoredPolycategory.{u, w} c₁} → {E₂ : ColoredPolycategory.{u, w} c₂} →
    {f : BundledColorFunctor E₁ E₂} → Recipe.{u, w} f → ContentKey
  | _, _, _, _, _, .atom f =>
      computeDerivationKey rh.toolchain "recipe:atom" (rh.ifaceKey f) (rh.fnKey f) []
  | _, _, _, _, _, .comp (f₂ := f₂) (f₁ := f₁) r₂ r₁ =>
      computeDerivationKey rh.toolchain "recipe:comp" (rh.ifaceKey (f₂.comp f₁)) ""
        [rh.drvKey r₂, rh.drvKey r₁]
  | _, _, _, _, _, .lift _ p₂ base upper _ =>
      let baseProj := rh.cmKey (p₂.colorMap.comp upper.colorMap)
      computeDerivationKey rh.toolchain "recipe:lift" (rh.ifaceKey upper)
        (baseProj ++ "|" ++ rh.fnKey upper) [rh.drvKey base]
  | _, _, _, _, _, @Recipe.descent _ _ _ _ _ _ _ A _ cover fs patches compat =>
      let ck := rh.compatKey A (fun i => (fs i).colorMap)
      let pk := rh.famKey (fun i => rh.drvKey (patches i))
      computeDerivationKey rh.toolchain "recipe:descent"
        (rh.ifaceKey (cover.descend ⟨fs, compat⟩))
        (rh.ovKey A ++ "|" ++ ck ++ "|" ++ pk) [ck, pk]

/-- Exact Nix dependency DAG edges directly feeding `CaStore.Closed` (zero duplicate AST). -/
def RecipeHash.directDeps.{u, w} (rh : RecipeHash.{u, w}) :
    {c₁ c₂ : ColorTree.{u, w}} →
    {E₁ : ColoredPolycategory.{u, w} c₁} → {E₂ : ColoredPolycategory.{u, w} c₂} →
    {f : BundledColorFunctor E₁ E₂} → Recipe.{u, w} f → List ContentKey
  | _, _, _, _, _, .atom _ => []
  | _, _, _, _, _, .comp r₂ r₁ => [rh.drvKey r₂, rh.drvKey r₁]
  | _, _, _, _, _, .lift _ _ base _ _ => [rh.drvKey base]
  | _, _, _, _, _, @Recipe.descent _ _ _ _ _ _ _ A _ _ fs patches _ =>
      rh.compatKey A (fun i => (fs i).colorMap) :: rh.patchDepList (fun i => rh.drvKey (patches i))

end LojitaSys.Cache.RecipeCache
