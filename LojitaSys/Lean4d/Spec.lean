import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaKernel.Kernel
import LojitaKernel.Recipe
import LojitaKernel.DaemonTransport
import LojitaSys.Cache.Spec
import LojitaSys.Cache.RecipeCache
import LojitaSys.Cache.RecipeCacheProofs
import LojitaSys.Resource.ElementSpec

namespace LojitaSys.Lean4d.Spec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.Recipe LojitaKernel.DaemonTransport
open LojitaSys.Cache.Spec LojitaSys.Cache.RecipeCache LojitaSys.Cache.RecipeCacheProofs
open LojitaSys.Resource.ElementSpec

/-
# `lojita-lean4d` 3-Level Nested `ColorTree` & 4-Regime Descent Blueprint (`LojitaSys.Lean4d.Spec`)

ZERO custom `structure` declarations in this entire module:
- Directly reuses frozen `LojitaCtx.Oracle` ABI (`Lean4dOp := KernelOp`, `Lean4dSig := KernelSig`,
  `Lean4dServer := KernelServer`, zero `stop` instruction);
- Strictly enforces the `lojita-lean4d` engineering boundary: ZERO orchestration, ZERO LLM/Admin,
  ZERO "how AI should program", ZERO hardcoded hardware/cache constants;
- Models multi-component state directly via a 3-level nested `ColorTree` (`BlownTree O F`):
  - Level 1 (`ServicePort`): `ctrl | srv | req | resp` (automatically inherits `ServiceBase` `NoCtrl`);
  - Level 2 (inside `.srv`): shared outer color `L : SealLedger` (no `regimeLedger` / `OverlapPair` shell!);
  - Level 3 (inside each `L`): regime-specific private fiber `F L`;
- All 4 patches (`Lean4dRegime`) are COMPLETE, GENUINE equivalent `lojita-lean4d` coalgebras, each
  accepting ONLY its own minimal parameters (zero god-struct `KerneldEnv`), glued across a 3-order
  `Atlas` overlap where outer `L : SealLedger` coincides.
-/

/- ## 1. Frozen `LojitaCtx.Oracle` ABI Aliases & Unified 3-Level `BlownTree` / `ServiceBase.lift` -/

abbrev Lean4dOp     : Type := KernelOp
abbrev Lean4dSig    : Sig  := KernelSig
abbrev Lean4dServer : Type := KernelServer
abbrev ModCheckDrv  : Type := List ModRef × ModRef

def oracleCheckMod (oracle : PureCompilerOracle) (dm : ModCheckDrv) : Except Bytes ModSeal :=
  oracle.checkMod dm.1 dm.2

/-- 3-level nested `ColorTree` blowing up `.srv` into outer color `O` and inner fiber `F : O → Type`:
    - Concrete regimes & global daemon: `O = SealLedger`, `F = regimeFib`;
    - Base blueprint `coordBaseCat`:    `O = SealLedger`, `F = fun _ => PUnit`;
    - Terminal target `BlownSpecCat`:   `O = PUnit`,      `F = fun _ => Lean4dServer`. -/
def blownSub (O : Type) (F : O → Type) : ServicePort → ColorTree.{0, 0}
  | .ctrl => .point ServicePort.ctrl
  | .srv  => .color O (fun o => ColorTree.mono (F o) _root_.id)
  | .req  => ColorTree.mono Lean4dOp _root_.id
  | .resp => ColorTree.mono (Sigma Lean4dSig.Ret) _root_.id

abbrev BlownTree (O : Type) (F : O → Type) : ColorTree.{0, 0} :=
  .color ServicePort (blownSub O F)

def blownStepIn2 {O : Type} {F : O → Type} (o : O) (q : Lean4dOp) :
    Boundary.{0, 0} (FiberObj (blownSub O F) (Boundary.pair .srv .req)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, o⟩ | ⟨true⟩ => ⟨⟨true⟩, q⟩⟩

def blownStepOut2 {O : Type} {F : O → Type} (r : Sigma Lean4dSig.Ret) (o' : O) :
    Boundary.{0, 0} (FiberObj (blownSub O F) (Boundary.pair .resp .srv)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, r⟩ | ⟨true⟩ => ⟨⟨true⟩, o'⟩⟩

def blownStepIn3 {O : Type} {F : O → Type} {o : O} {q : Lean4dOp} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (blownSub O F) (Boundary.pair .srv .req)) (blownStepIn2 o q)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, PUnit.unit⟩⟩

def blownStepOut3 {O : Type} {F : O → Type} {r : Sigma Lean4dSig.Ret} {o' : O} (x' : F o') :
    Boundary.{0, 0} (FiberObj (fiberColor (blownSub O F) (Boundary.pair .resp .srv)) (blownStepOut2 r o')) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, PUnit.unit⟩ | ⟨true⟩ => ⟨⟨true⟩, x'⟩⟩

def blownForkIn2 {O : Type} {F : O → Type} (o : O) :
    Boundary.{0, 0} (FiberObj (blownSub O F) (Boundary.unit .srv)) :=
  Boundary.unit ⟨PUnit.unit, o⟩

def blownForkOut2 {O : Type} {F : O → Type} (o : O) :
    Boundary.{0, 0} (FiberObj (blownSub O F) (Boundary.pair .srv .srv)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, o⟩ | ⟨true⟩ => ⟨⟨true⟩, o⟩⟩

def blownForkIn3 {O : Type} {F : O → Type} {o : O} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (blownSub O F) (Boundary.unit .srv)) (blownForkIn2 o)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

def blownForkOut3 {O : Type} {F : O → Type} {o : O} (x : F o) :
    Boundary.{0, 0} (FiberObj (fiberColor (blownSub O F) (Boundary.pair .srv .srv)) (blownForkOut2 o)) :=
  ⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, x⟩⟩

/-- Canonical 3-level `ServiceBase.lift` for ANY fibered coalgebra `ServerCoalg Lean4dSig (Sigma F)`. -/
def blownCoalgLiftSpec {O : Type} {F : O → Type} (c : ServerCoalg Lean4dSig (Sigma F)) :
    LiftSpec.{0, 0} ServiceBase where
  subColor := blownSub O F
  objCat := fun
    | .ctrl => .point ServicePort.ctrl
    | .srv  => .color (fun o => ColoredPolycategory.ofType (F o) PEmpty PEmpty.elim) PEmpty PEmpty.elim
    | .req  => ColoredPolycategory.ofType Lean4dOp PEmpty PEmpty.elim
    | .resp => ColoredPolycategory.ofType (Sigma Lean4dSig.Ret) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .step, _ =>
        .mk (Sigma F × Lean4dOp) fun ⟨⟨o, x⟩, q⟩ =>
          let (r, ⟨o', x'⟩) := c.step ⟨o, x⟩ q
          .lifted (blownStepIn2 o q, blownStepOut2 ⟨q, r⟩ o')
            (.mk PUnit fun _ => .base (blownStepIn3 x, blownStepOut3 x'))
    | .forkSrv, _ =>
        .mk (Sigma F) fun ⟨o, x⟩ =>
          .lifted (blownForkIn2 o, blownForkOut2 o)
            (.mk PUnit fun _ => .base (blownForkIn3 x, blownForkOut3 x))
    | .dropSrv, _ =>
        .mk (Sigma F) fun ⟨o, x⟩ =>
          .lifted (blownForkIn2 o, Boundary.empty)
            (.mk PUnit fun _ => .base (blownForkIn3 x, Boundary.empty))

def blownCoalgCat {O : Type} {F : O → Type} (c : ServerCoalg Lean4dSig (Sigma F)) :
    ColoredPolycategory.{0, 0} (BlownTree O F) :=
  ServiceBase.lift (blownCoalgLiftSpec c)

/-- Pure base blueprint coalgebra (`O = SealLedger`, trivial inner fiber `PUnit`). -/
def coordBaseCoalg (oracle : PureCompilerOracle) :
    ServerCoalg Lean4dSig ((_ : SealLedger) × PUnit) where
  step s q :=
    let (rep, next) := coordModelStep oracle { ledger := s.1 } q
    (rep, ⟨next.ledger, PUnit.unit⟩)

abbrev coordBaseCat (oracle : PureCompilerOracle) :
    ColoredPolycategory.{0, 0} (BlownTree SealLedger (fun _ => PUnit)) :=
  blownCoalgCat (coordBaseCoalg oracle)

/-- Terminal specification coalgebra (`O = PUnit`, inner fiber `Lean4dServer`). -/
def blownSpecCoalg : ServerCoalg Lean4dSig ((_ : PUnit) × Lean4dServer) where
  step s q :=
    let (rep, srv') := s.2.call q
    (rep, ⟨PUnit.unit, srv'⟩)

abbrev BlownSpecTree : ColorTree.{0, 0} := BlownTree PUnit (fun _ => Lean4dServer)

abbrev BlownSpecCat : ColoredPolycategory.{0, 0} BlownSpecTree :=
  blownCoalgCat blownSpecCoalg

/-- Strategy-tagged terminal target (`L .step := Bool`) over the EXACT SAME `BlownSpecTree`,
    enabling non-trivial Mechanism-1 `.liftCutoff` inside `.descent`. -/
def taggedSpecLiftSpec : LiftSpec.{0, 0} ServiceBase where
  subColor := blownSub PUnit (fun _ => Lean4dServer)
  objCat   := (blownCoalgLiftSpec blownSpecCoalg).objCat
  L := fun
    | .step    => Bool
    | .forkSrv => PUnit
    | .dropSrv => PUnit
  arrowProf := fun
    | .step,    _ => (blownCoalgLiftSpec blownSpecCoalg).arrowProf .step PUnit.unit
    | .forkSrv, _ => (blownCoalgLiftSpec blownSpecCoalg).arrowProf .forkSrv PUnit.unit
    | .dropSrv, _ => (blownCoalgLiftSpec blownSpecCoalg).arrowProf .dropSrv PUnit.unit

def BlownSpecTagged : ColoredPolycategory.{0, 0} BlownSpecTree :=
  ServiceBase.lift taggedSpecLiftSpec

/- ## 2. The 4 Complete Equivalent Concrete Regimes of `lojita-lean4d` (Zero `*State` Structs) -/

/-- Four concrete operating situations where a complete equivalent `lojita-lean4d` is simple. -/
inductive Lean4dRegime where
  | slimDirect      -- Situation 1: minimal `LojitaCtx`-only direct compiler
  | nixCached       -- Situation 2: two-tier NixOS L1+L2 `SoundStore` (`RecipeCache`) + pluggable `EvictStrategy`
  | dynamicAmbient  -- Situation 3: on-demand `Mathlib.*`/`Batteries.*`/`Std.*` slicing + `EnvExtension` epoch
  | isolatedPool    -- Situation 4: parameterized heterogeneous multi-worker pool + conserved `BudgetVec` + OOM respawn
  deriving Repr, DecidableEq, Inhabited

/-- Regime 1 fiber (`basePreload : List String`) and coalgebra (takes ONLY `oracle`). -/
abbrev SlimFib : SealLedger → Type := fun _ => List String

def slimDirectCoalg (oracle : PureCompilerOracle) : ServerCoalg Lean4dSig (Sigma SlimFib) where
  step s q :=
    let (rep, next) := coordModelStep oracle { ledger := s.1 } q
    (rep, ⟨next.ledger, s.2⟩)

/-- Regime 2 fiber (`L1 × L2` closed `SoundStore`) and coalgebra (reuses `RecipeCacheProofs.nixL1L2EvalStep`
    directly — zero duplicated cache logic, zero `CacheConfig`). -/
abbrev NixFib (oracle : PureCompilerOracle) (modKeyOf : ModCheckDrv → ContentKey) : SealLedger → Type :=
  fun _ => SoundStore (oracleCheckMod oracle) modKeyOf × SoundStore (oracleCheckMod oracle) modKeyOf

def nixCachedCoalg (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal)) :
    ServerCoalg Lean4dSig (Sigma (NixFib oracle modKeyOf)) where
  step s q :=
    match q with
    | .checkModule deps mod =>
      let (l1Mid, l2', rep) := nixL1L2EvalStep hModKey modSlotOf modDepsOf s.2.1 s.2.2 (deps, mod)
      let l1' := evictSound evictL1 l1Mid
      let ledger' := match rep with
        | .ok ms   => { s.1 with mintedMods := ms :: s.1.mintedMods }
        | .error _ => s.1
      (rep, ⟨ledger', (l1', l2')⟩)
    | .buildExe deps entry =>
      let (rep, next) := coordModelStep oracle { ledger := s.1 } (.buildExe deps entry)
      (rep, ⟨next.ledger, s.2⟩)
    | .verifyExeSeal cand =>
      (.ok (s.1.mintedExes.contains cand), s)
    | .evalFast deps mod decl =>
      (oracle.evalFast deps mod decl, s)

/-- Regime 3 fiber `(preloaded, loadedAmbients, extEpoch, ambientSlices)` and coalgebra
    (models `DriverNext.syncResidentExtensions` epoch-based ambient slice flushing). -/
abbrev AmbFib : SealLedger → Type :=
  fun _ => List String × List String × Nat × List (List String × Nat)

def dynAmbientCoalg (oracle : PureCompilerOracle)
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool) :
    ServerCoalg Lean4dSig (Sigma AmbFib) where
  step s q :=
    let (preloaded, loaded, epoch, slices) := s.2
    let reqAmb := ambientOf q
    let missing := reqAmb.filter (fun m => !loaded.contains m)
    let (loaded', epoch', slices') :=
      if missing.isEmpty then
        let slicesNext := if slices.contains (reqAmb, epoch) then slices else (reqAmb, epoch) :: slices
        (loaded, epoch, slicesNext)
      else
        let loadedNext := loaded ++ missing
        if bumpsExt loaded missing then
          (loadedNext, epoch + 1, [(reqAmb, epoch + 1)])
        else
          (loadedNext, epoch, (reqAmb, epoch) :: slices)
    let (rep, next) := coordModelStep oracle { ledger := s.1 } q
    (rep, ⟨next.ledger, (preloaded, loaded', epoch', slices')⟩)

/-- Regime 4 fiber `(workers, rrCursor, conserved slotBudgets)` and coalgebra
    (reuses `DaemonTransport.poolStep` + per-slot `BudgetVec` cgroup OOM respawn). -/
abbrev PoolFib (n : Nat) (poolCap : BudgetVec) : SealLedger → Type :=
  fun _ =>
    (Fin n → WorkerSlotState Bytes) × Nat ×
    { bs : Fin n → BudgetVec // (BudgetVec.sum (List.ofFn bs)).le poolCap }

def isolatedPoolCoalg {n : Nat} (oracle : PureCompilerOracle)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    ServerCoalg Lean4dSig (Sigma (PoolFib n poolCap)) where
  step s q :=
    let (workers, cursor, budgets) := s.2
    let ps : PoolState n Bytes := { ledger := s.1, workers := workers, rrCursor := cursor }
    let (rep, ps1) := poolStep poolPolicy ps q
    let workers' :=
      match q with
      | .verifyExeSeal _ => ps1.workers
      | _ =>
          let idx := poolPolicy.pickWorker cursor q
          if rssEstimate q > (budgets.1 idx).memBytes then
            fun j =>
              if j = idx then
                { cache := poolPolicy.emptyCache, rssKB := 0, oomRespawn := (ps1.workers j).oomRespawn + 1 }
              else
                ps1.workers j
          else
            ps1.workers
    (rep, ⟨ps1.ledger, (workers', ps1.rrCursor, budgets)⟩)

/- ## 3. Heterogeneous 3-Order `Atlas` (Overlap = Shared Outer `SealLedger`, Zero `OverlapPair`!) -/

/-- Family of inner fibers indexed by concrete operating regime. -/
def regimeFib {n : Nat} (oracle : PureCompilerOracle) (modKeyOf : ModCheckDrv → ContentKey)
    (poolCap : BudgetVec) : Lean4dRegime → SealLedger → Type
  | .slimDirect     => SlimFib
  | .nixCached      => NixFib oracle modKeyOf
  | .dynamicAmbient => AmbFib
  | .isolatedPool   => PoolFib n poolCap

def regimeCoalg {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (regimeFib (n := n) oracle modKeyOf poolCap i))
  | .slimDirect     => slimDirectCoalg oracle
  | .nixCached      => nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
  | .dynamicAmbient => dynAmbientCoalg oracle ambientOf bumpsExt
  | .isolatedPool   => isolatedPoolCoalg oracle poolPolicy poolCap rssEstimate

/-- **3-Order Overlap Profunctor**: ties EVERY pair of hidden states `(x₁ : F i₁ L, x₂ : F i₂ L)`
    lying in the fibers over the SAME outer `L : SealLedger` color (zero `OverlapPair` shell!). -/
def lean4dOverlapProf {F : Lean4dRegime → SealLedger → Type} (i₁ i₂ : Lean4dRegime) :
    PolyProfunctor
      (fiberColor (fun i => BlownTree SealLedger (F i)) (Boundary.unit i₁))
      (fiberColor (fun i => BlownTree SealLedger (F i)) (Boundary.unit i₂)) :=
  .mk PUnit fun _ =>
    .lifted (Hyperedge.unary ⟨PUnit.unit, ServicePort.srv⟩ ⟨PUnit.unit, ServicePort.srv⟩)
      (.mk SealLedger fun L =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, L⟩ ⟨PUnit.unit, L⟩)
          (.mk (F i₁ L × F i₂ L) fun ⟨x₁, x₂⟩ =>
            .base (Hyperedge.unary ⟨PUnit.unit, x₁⟩ ⟨PUnit.unit, x₂⟩)))

/-- **4-Regime Heterogeneous 3-Order `Atlas` for `lojita-lean4d`**:
    each patch is a complete 3-level `BlownTree` compiler service; overlaps tie identical `SealLedger`s. -/
def lean4dAtlas {F : Lean4dRegime → SealLedger → Type}
    (coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i))) :
    Atlas.{0, 0} Lean4dRegime where
  sub     := fun i => BlownTree SealLedger (F i)
  patch   := fun i => blownCoalgCat (coalg i)
  Overlap := Lean4dRegime × Lean4dRegime
  overlap := fun (i₁, i₂) => .lifted (Hyperedge.unary i₁ i₂) (lean4dOverlapProf (F := F) i₁ i₂)

/-- Strategy-fibered `ServiceBase.lift` for `.nixCached` (`L .step := Bool` hosting two distinct
    AI-authored `EvictStrategy`s inside one polycategory over the exact same `BlownTree`). -/
def multiNixLiftSpec (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal)) : LiftSpec.{0, 0} ServiceBase where
  subColor := blownSub SealLedger (NixFib oracle modKeyOf)
  objCat   := (blownCoalgLiftSpec (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false))).objCat
  L := fun
    | .step    => Bool
    | .forkSrv => PUnit
    | .dropSrv => PUnit
  arrowProf := fun
    | .step, tag =>
        (blownCoalgLiftSpec (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag))).arrowProf .step PUnit.unit
    | .forkSrv, _ =>
        (blownCoalgLiftSpec (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false))).arrowProf .forkSrv PUnit.unit
    | .dropSrv, _ =>
        (blownCoalgLiftSpec (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false))).arrowProf .dropSrv PUnit.unit

def multiNixCat (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal)) :
    ColoredPolycategory.{0, 0} (BlownTree SealLedger (NixFib oracle modKeyOf)) :=
  ServiceBase.lift (multiNixLiftSpec oracle modKeyOf hModKey modSlotOf modDepsOf evicts)

def multiNixAtlas {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) : Atlas.{0, 0} Lean4dRegime where
  sub := fun i => BlownTree SealLedger (regimeFib (n := n) oracle modKeyOf poolCap i)
  patch := fun
    | .nixCached => multiNixCat oracle modKeyOf hModKey modSlotOf modDepsOf evicts
    | i => blownCoalgCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)
             ambientOf bumpsExt poolPolicy poolCap rssEstimate i)
  Overlap := Lean4dRegime × Lean4dRegime
  overlap := fun (i₁, i₂) =>
    .lifted (Hyperedge.unary i₁ i₂)
      (lean4dOverlapProf (F := regimeFib (n := n) oracle modKeyOf poolCap) i₁ i₂)

/- ## 4. Unified Runtime Regime-Switching Global `lojita-lean4d` (Zero `RegimeRouter` Struct!) -/

/-- Coproduct fiber over each shared `L : SealLedger`: `(i : Lean4dRegime) × F i L`. -/
abbrev GlobalFib (F : Lean4dRegime → SealLedger → Type) : SealLedger → Type :=
  fun L => (i : Lean4dRegime) × F i L

/-- **Type-Safe Ledger-Preserving Regime Switch**: `L : SealLedger` is held FIXED in the type
    signature itself — violating ledger conservation across switches is physically unexpressible! -/
abbrev RegimeSwitch (F : Lean4dRegime → SealLedger → Type) : Type :=
  (L : SealLedger) → GlobalFib F L → Lean4dOp → GlobalFib F L

def globalSwitchingCoalg {F : Lean4dRegime → SealLedger → Type}
    (coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i)))
    (switch : RegimeSwitch F) :
    ServerCoalg Lean4dSig (Sigma (GlobalFib F)) where
  step s q :=
    let ⟨j, y⟩ := switch s.1 s.2 q
    let (rep, ⟨L', y'⟩) := (coalg j).step ⟨s.1, y⟩ q
    (rep, ⟨L', ⟨j, y'⟩⟩)

abbrev globalSwitchingCat {F : Lean4dRegime → SealLedger → Type}
    (coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i)))
    (switch : RegimeSwitch F) :
    ColoredPolycategory.{0, 0} (BlownTree SealLedger (GlobalFib F)) :=
  blownCoalgCat (globalSwitchingCoalg coalg switch)

end LojitaSys.Lean4d.Spec
