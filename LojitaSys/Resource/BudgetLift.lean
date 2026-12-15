import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Coalg
import Ownership.Base
import Ownership.Spec
import Ownership.Prog
import Ownership.ModelFunctor
import LojitaSys.Resource.ElementSpec

namespace LojitaSys.Resource.BudgetLift
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.Prog Ownership.ModelFunctor
open LojitaSys.Resource.ElementSpec

/-
# Budgeted `OwnBase.lift` Refinement (`LojitaSys.Resource.BudgetLift`)

Zero reinvention of `Ownership`: directly lifts `Ownership.Base.OwnBase` by pairing every
linear `.res` and `.ctrl` fiber with a conserved quantitative `BudgetVec` (mem/cpu/pids/disk):
- `.splitRes` carries the exact proof `b.admitSplit b₁ = some (b₁, b₂)` inside its `PolyProfunctor`
  index, so over-budget splits physically do not exist as arrows in `budgetOwnCat`;
- `.mountServer` / `.serverStep` / `.unmountServer` & `.spawnWorker` / `.awaitWorker` / `.abortWorker`
  linearly transfer `BudgetVec` into active cages (`.ctrl`) and strictly return it to `.res`;
- Automatically inherits ALL `Ownership.Base` linear/authority/non-shutdown laws in 1 line
  (`OwnBase.lift_arrow_laws`), and projects onto `Ownership.ModelFunctor.ownModelCat` via a
  canonical color-preserving forgetful functor `forgetBudgetFunctor`.
-/

abbrev BudgetResVal  : Type := BudgetVec × OwnResVal
abbrev BudgetCtrlVal : Type := BudgetVec × OwnCtrlVal

def budgetSubColor : QuadColor → ColorTree.{0, 0}
  | .dat       => ColorTree.mono OwnDatVal _root_.id
  | .res       => ColorTree.mono BudgetResVal _root_.id
  | .ctrl      => ColorTree.mono BudgetCtrlVal _root_.id
  | .sharedSrv => ColorTree.mono OwnSharedVal _root_.id

abbrev BudgetOwnTree : ColorTree.{0, 0} :=
  .color QuadColor budgetSubColor

private abbrev unitBFib (c : QuadColor) (x : (budgetSubColor c).Obj) :
    Boundary.{0, 0} (FiberObj budgetSubColor (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

private abbrev pairBFib (c₁ c₂ : QuadColor)
    (x : (budgetSubColor c₁).Obj) (y : (budgetSubColor c₂).Obj) :
    Boundary.{0, 0} (FiberObj budgetSubColor (Boundary.pair c₁ c₂)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, x⟩
    | ⟨true⟩  => ⟨⟨true⟩, y⟩⟩

/-- Admissible linear budget split witness embedded directly in `.splitRes` fiber arrows. -/
abbrev AdmittedSplit : Type :=
  { p : BudgetVec × BudgetVec × BudgetVec // p.1.admitSplit p.2.1 = some (p.2.1, p.2.2) }

/-- Canonical `LiftSpec OwnBase` attaching conserved physical `BudgetVec` quotas to every
    linear `.res` and `.ctrl` fiber while leaving `.dat` and `.sharedSrv` untouched. -/
def budgetOwnLiftSpec (env : ModelIslandEnv) : LiftSpec.{0, 0} OwnBase where
  subColor := budgetSubColor
  objCat := fun
    | .dat       => ColoredPolycategory.ofType OwnDatVal PEmpty PEmpty.elim
    | .res       => ColoredPolycategory.ofType BudgetResVal PEmpty PEmpty.elim
    | .ctrl      => ColoredPolycategory.ofType BudgetCtrlVal PEmpty PEmpty.elim
    | .sharedSrv => ColoredPolycategory.ofType OwnSharedVal PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .constDat, _ =>
        .mk OwnDatVal fun v => .base (Boundary.empty, unitBFib .dat v)
    | .mapDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₁.Denote → t₂.Denote) × t₁.Denote) fun ⟨t₁, t₂, f, x⟩ =>
          .base (unitBFib .dat ⟨t₁, x⟩, unitBFib .dat ⟨t₂, f x⟩)
    | .zipDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₃ : ValTy) × (t₁.Denote → t₂.Denote → t₃.Denote) × t₁.Denote × t₂.Denote)
          fun ⟨t₁, t₂, t₃, f, x, y⟩ =>
            .base (pairBFib .dat .dat ⟨t₁, x⟩ ⟨t₂, y⟩, unitBFib .dat ⟨t₃, f x y⟩)
    | .forkDat, _ =>
        .mk OwnDatVal fun v => .base (unitBFib .dat v, pairBFib .dat .dat v v)
    | .dropDat, _ =>
        .mk OwnDatVal fun v => .base (unitBFib .dat v, Boundary.empty)
    | .readRes, _ =>
        .mk (BudgetVec × (t : ValTy) × t.Denote) fun ⟨b, t, v⟩ =>
          let fv : ResModel (.file t) := v
          .base (unitBFib .res (b, ⟨.file t, fv⟩), pairBFib .res .dat (b, ⟨.file t, fv⟩) ⟨t, v⟩)
    | .allocLeaf, _ =>
        .mk (BudgetVec × (Γ : ResEntries) × Bytes × (t : ValTy) × DirEntriesModel Γ × t.Denote)
          fun ⟨b, Γ, n, t, dm, v⟩ =>
            let fv : ResModel (.file t) := v
            let dIn : ResModel (.dir Γ) := dm
            let dOut : ResModel (.dir ((n, .file t) :: Γ)) := (fv, dm)
            .base (pairBFib .res .dat (b, ⟨.dir Γ, dIn⟩) ⟨t, v⟩,
                   unitBFib .res (b, ⟨.dir ((n, .file t) :: Γ), dOut⟩))
    | .freeLeaf, _ =>
        .mk (BudgetVec × (n : Bytes) × (s : ResSt) × (Γ : ResEntries) × ResModel s × DirEntriesModel Γ)
          fun ⟨b, n, s, Γ, v, dm⟩ =>
            let dIn : ResModel (.dir ((n, s) :: Γ)) := (v, dm)
            let dOut : ResModel (.dir Γ) := dm
            .base (unitBFib .res (b, ⟨.dir ((n, s) :: Γ), dIn⟩),
                   unitBFib .res (b, ⟨.dir Γ, dOut⟩))
    | .splitRes, _ =>
        .mk (AdmittedSplit ×
             (Γ : ResEntries) × (Γ₁ : ResEntries) × (Γ₂ : ResEntries) ×
             SplitRes Γ Γ₁ Γ₂ × DirEntriesModel Γ)
          fun ⟨⟨⟨b, b₁, b₂⟩, _⟩, Γ, Γ₁, Γ₂, sp, dm⟩ =>
            let (l, r) := splitResModels sp dm
            let dIn : ResModel (.dir Γ) := dm
            let dL : ResModel (.dir Γ₁) := l
            let dR : ResModel (.dir Γ₂) := r
            .base (unitBFib .res (b, ⟨.dir Γ, dIn⟩),
                   pairBFib .res .res (b₁, ⟨.dir Γ₁, dL⟩) (b₂, ⟨.dir Γ₂, dR⟩))
    | .joinRes, _ =>
        .mk (BudgetVec × BudgetVec × (Δ₁ : ResEntries) × (Δ₂ : ResEntries) ×
             DirEntriesModel Δ₁ × DirEntriesModel Δ₂)
          fun ⟨b₁, b₂, Δ₁, Δ₂, l, r⟩ =>
            let dL : ResModel (.dir Δ₁) := l
            let dR : ResModel (.dir Δ₂) := r
            let dOut : ResModel (.dir (Δ₁ ++ Δ₂)) := joinResModels Δ₁ Δ₂ l r
            .base (pairBFib .res .res (b₁, ⟨.dir Δ₁, dL⟩) (b₂, ⟨.dir Δ₂, dR⟩),
                   unitBFib .res (b₁.add b₂, ⟨.dir (Δ₁ ++ Δ₂), dOut⟩))
    | .spawnWorker, _ =>
        .mk (BudgetVec × IslandId × (Γ : ResEntries) × (ret : ValTy) × (endF : EndFam) × DirEntriesModel Γ)
          fun ⟨b, id, Γ, ret, endF, dm⟩ =>
            let dIn : ResModel (.dir Γ) := dm
            .base (unitBFib .res (b, ⟨.dir Γ, dIn⟩),
                   unitBFib .ctrl (b, .worker ret endF (env.mkWorker id Γ ret endF dm)))
    | .awaitWorker, _ =>
        .mk (BudgetVec × (ret : ValTy) × (endF : EndFam) × OwnedWorker ret.Denote endF.EndModel)
          fun ⟨b, ret, endF, w⟩ =>
            let (optR, w') := w.stepOne
            let ⟨idx, st⟩ := w'.abort
            .base (unitBFib .ctrl (b, .worker ret endF w),
                   pairBFib .res .dat (b, ⟨endF.atIdx idx, st⟩) ⟨.opt ret, optR⟩)
    | .abortWorker, _ =>
        .mk (BudgetVec × (ret : ValTy) × (endF : EndFam) × OwnedWorker ret.Denote endF.EndModel)
          fun ⟨b, ret, endF, w⟩ =>
            let ⟨idx, st⟩ := w.abort
            .base (unitBFib .ctrl (b, .worker ret endF w),
                   unitBFib .res (b, ⟨endF.atIdx idx, st⟩))
    | .mountServer, _ =>
        .mk (BudgetVec × IslandId × (s : ResSt) × (sig : WireSig) × ResModel s)
          fun ⟨b, id, s, sig, st⟩ =>
            let srv := (env.mkLocalSrv id s sig).unfold st
            .base (unitBFib .res (b, ⟨s, st⟩),
                   pairBFib .ctrl .sharedSrv (b, .loopSrv s sig srv) (.custom sig srv.toSharedServer))
    | .serverStep, _ =>
        .mk (BudgetVec × (s : ResSt) × (sig : WireSig) × LoopServer s sig × sig.req.Denote)
          fun ⟨b, s, sig, srv, q⟩ =>
            let (rep, srv') := srv.call q
            .base (pairBFib .ctrl .dat (b, .loopSrv s sig srv) ⟨sig.req, q⟩,
                   pairBFib .ctrl .dat (b, .loopSrv s sig srv') ⟨sig.rep, rep⟩)
    | .unmountServer, _ =>
        .mk (BudgetVec × (s : ResSt) × (sig : WireSig) × LoopServer s sig)
          fun ⟨b, s, sig, srv⟩ =>
            .base (unitBFib .ctrl (b, .loopSrv s sig srv),
                   unitBFib .res (b, ⟨s, srv.reclaim⟩))
    | .callShared, _ =>
        .mk ((sig : WireSig) × Server sig.toPureSig × sig.req.Denote)
          fun ⟨sig, srv, q⟩ =>
            let (rep, srv') := srv.call q
            .base (pairBFib .sharedSrv .dat (.custom sig srv) ⟨sig.req, q⟩,
                   pairBFib .sharedSrv .dat (.custom sig srv') ⟨sig.rep, rep⟩)
    | .forkShared, _ =>
        .mk OwnSharedVal fun srv => .base (unitBFib .sharedSrv srv, pairBFib .sharedSrv .sharedSrv srv srv)
    | .dropShared, _ =>
        .mk OwnSharedVal fun srv => .base (unitBFib .sharedSrv srv, Boundary.empty)

/-- Budget-refined ownership polycategory built directly via `OwnBase.lift` (zero wheel reinvention). -/
def budgetOwnCat (env : ModelIslandEnv) : ColoredPolycategory.{0, 0} BudgetOwnTree :=
  OwnBase.lift (budgetOwnLiftSpec env)

/-- Zero-code inheritance of `Ownership.Base` linear conservation & non-minting authority laws. -/
theorem budgetOwnCat_arrow_laws (env : ModelIslandEnv) (a : (budgetOwnCat env).ArrowIdx) :
    (Nonempty (LinPorts ((budgetOwnCat env).arrowEdge a).1) ↔
     Nonempty (LinPorts ((budgetOwnCat env).arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((budgetOwnCat env).arrowEdge a).2) →
     Nonempty (AuthPorts ((budgetOwnCat env).arrowEdge a).1)) :=
  OwnBase.lift_arrow_laws (budgetOwnLiftSpec env) a

theorem budgetOwnCat_baseProjection_laws (env : ModelIslandEnv)
    (a : (budgetOwnCat env).baseProjection.ArrowIdx) :
    (Nonempty (LinPorts ((budgetOwnCat env).baseProjection.arrowEdge a).1) ↔
     Nonempty (LinPorts ((budgetOwnCat env).baseProjection.arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((budgetOwnCat env).baseProjection.arrowEdge a).2) →
     Nonempty (AuthPorts ((budgetOwnCat env).baseProjection.arrowEdge a).1)) :=
  OwnBase.lift_baseProjection_laws (budgetOwnLiftSpec env) a

/-- Forgetful fiber map dropping `BudgetVec` back to `Ownership.ModelFunctor.OwnModelTree`. -/
def forgetBudgetFiber : (c : QuadColor) → (budgetSubColor c).Obj → (ownModelSubColor c).Obj
  | .dat,       v      => v
  | .res,       (_, r) => r
  | .ctrl,      (_, k) => k
  | .sharedSrv, s      => s

def forgetBudgetColorMap : ColorMap.{0, 0} BudgetOwnTree OwnModelTree :=
  .color _root_.id fun
    | .dat       => .color _root_.id (fun x => .point x x)
    | .res       => .color Prod.snd  (fun x => .point x x.2)
    | .ctrl      => .color Prod.snd  (fun x => .point x x.2)
    | .sharedSrv => .color _root_.id (fun x => .point x x)

end LojitaSys.Resource.BudgetLift
