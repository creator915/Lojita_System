import LojitaCtx.ColoredPolycategory
import Ownership.Base
import Ownership.Spec
import Ownership.Prog

namespace Ownership.ModelFunctor
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open Ownership.Base Ownership.Spec Ownership.Prog

/-
# 纯指称升维有色复范畴与零 `fuel` 惰性/常驻等价定理（`Ownership.ModelFunctor`）

## 本文件用到的规范范畴原语（零自造 `TypePolyCat` / `OwnPolyCat`）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`PolyProfunctor`、
  `ColoredPolycategory.ofType`、`LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`。
- **底世界与规约层**：`OwnBase.lift`、`OwnBase.lift_arrow_laws`、`LoopServerCoalg`、`LazySlot`、
  `lazy_alwaysOn_equiv`、`lazy_reclaim_after_history`。

## 结构总览
1. **标准 `OwnBase.lift` 纯指称有色复范畴 `ownModelCat`**：
   - 将 `OwnBase` 4 象限端口升维为真实语义纤维（`OwnDatVal` / `OwnResVal` / `OwnCtrlVal` / `OwnSharedVal`）；
   - 全部 19 条 `OwnBaseOp` 携带真实多端口 `PolyProfunctor` 转移超边（`mountServer` / `serverStep` /
     `unmountServer` 严格保持自循环 $s \longrightarrow s$）；
   - 自动继承 `OwnBase` 的线性守恒与不可凭空铸造权限定律（`ownModelCat_arrow_laws`）。
2. **`Prog` 零 `fuel` 纯指称求值器 `evalProg`（参数化于外置激活模式 `BackendMode`）**：
   - 完整解释 `Cmd` / `focus` / `par` / `withLocalServer` / `spawnWorker` / `awaitWorker` / `awaitAnyP` / `abortManyP`；
   - 证明主定理 **`evalProg_lazy_eq_eager`**：对任意 `Prog`，外置激活策略无论选 `alwaysOn` 还是
     `lazySocket`（任意次休眠-落盘-冷启），返回值与最终目录状态严格相等！
3. **零 `fuel` 具体求值与切消门禁（全 `rfl`）**：
   - `parLocalServerProg_eval_eager` 与 `parLocalServerProg_eval_lazy` 均一步归约为 `(.inr 22, .inr 42, 42)`；
   - `batchPreemptProg_eval` 一步归约为 `77`。
-/

/- ## 1. 语义纤维载体与标准 `OwnBase.lift` 构造 `ownModelCat` -/

abbrev OwnDatVal : Type := (t : ValTy) × t.Denote
abbrev OwnResVal : Type := (s : ResSt) × ResModel s

inductive OwnCtrlVal : Type where
  | loopSrv (s : ResSt) (sig : WireSig) (srv : LoopServer s sig)
  | worker  (ret : ValTy) (endF : EndFam) (w : OwnedWorker ret.Denote endF.EndModel)

inductive OwnSharedVal : Type where
  | oracle (srv : KernelServer)
  | custom (sig : WireSig) (srv : Server sig.toPureSig)

/-- 纯指称模型环境：为局部自循环服务（$s \longrightarrow s$）与有限 Worker 提供余代数实现。 -/
structure ModelIslandEnv where
  mkLocalSrv : (id : IslandId) → (s : ResSt) → (sig : WireSig) → LoopServerCoalg s sig
  mkWorker   : (id : IslandId) → (Γ : ResEntries) → (ret : ValTy) → (endF : EndFam) →
               DirEntriesModel Γ → OwnedWorker ret.Denote endF.EndModel

def ownModelSubColor : QuadColor → ColorTree.{0, 0}
  | .dat       => ColorTree.mono OwnDatVal _root_.id
  | .res       => ColorTree.mono OwnResVal _root_.id
  | .ctrl      => ColorTree.mono OwnCtrlVal _root_.id
  | .sharedSrv => ColorTree.mono OwnSharedVal _root_.id

abbrev OwnModelTree : ColorTree.{0, 0} :=
  .color QuadColor ownModelSubColor

private abbrev unitFib (c : QuadColor) (x : (ownModelSubColor c).Obj) :
    Boundary.{0, 0} (FiberObj ownModelSubColor (Boundary.unit c)) :=
  Boundary.unit ⟨PUnit.unit, x⟩

private abbrev pairFib (c₁ c₂ : QuadColor)
    (x : (ownModelSubColor c₁).Obj) (y : (ownModelSubColor c₂).Obj) :
    Boundary.{0, 0} (FiberObj ownModelSubColor (Boundary.pair c₁ c₂)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, x⟩
    | ⟨true⟩  => ⟨⟨true⟩, y⟩⟩

def splitResModels : {Γ Γ₁ Γ₂ : ResEntries} →
    SplitRes Γ Γ₁ Γ₂ → DirEntriesModel Γ → DirEntriesModel Γ₁ × DirEntriesModel Γ₂
  | _, _, _, .nil,            PUnit.unit => (PUnit.unit, PUnit.unit)
  | _, _, _, .left _ _ tail,  (v, ms)    =>
    let (l, r) := splitResModels tail ms
    ((v, l), r)
  | _, _, _, .right _ _ tail, (v, ms)    =>
    let (l, r) := splitResModels tail ms
    (l, (v, r))

def joinResModels : (Δ₁ Δ₂ : ResEntries) →
    DirEntriesModel Δ₁ → DirEntriesModel Δ₂ → DirEntriesModel (Δ₁ ++ Δ₂)
  | [],          _,  PUnit.unit, r => r
  | (_, _) :: t, Δ₂, (v, l),     r => (v, joinResModels t Δ₂ l r)

theorem splitResModels_swap {Γ Γ₁ Γ₂ : ResEntries}
    (sp : SplitRes Γ Γ₁ Γ₂) (ms : DirEntriesModel Γ) :
    splitResModels sp.swap ms = (splitResModels sp ms).swap := by
  induction sp with
  | nil => cases ms; rfl
  | left _ _ tail ih =>
    rcases ms with ⟨v, rest⟩
    dsimp only [SplitEntries.swap, splitResModels]
    rw [ih rest]
    rfl
  | right _ _ tail ih =>
    rcases ms with ⟨v, rest⟩
    dsimp only [SplitEntries.swap, splitResModels]
    rw [ih rest]
    rfl

/-- `OwnBase` 的纯指称 `LiftSpec`：19 条底多箭头全部携带真实多端口 `PolyProfunctor`。 -/
def ownModelLiftSpec (env : ModelIslandEnv) : LiftSpec.{0, 0} OwnBase where
  subColor := ownModelSubColor
  objCat := fun
    | .dat       => ColoredPolycategory.ofType OwnDatVal PEmpty PEmpty.elim
    | .res       => ColoredPolycategory.ofType OwnResVal PEmpty PEmpty.elim
    | .ctrl      => ColoredPolycategory.ofType OwnCtrlVal PEmpty PEmpty.elim
    | .sharedSrv => ColoredPolycategory.ofType OwnSharedVal PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .constDat, _ =>
        .mk OwnDatVal fun v => .base (Boundary.empty, unitFib .dat v)
    | .mapDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₁.Denote → t₂.Denote) × t₁.Denote) fun ⟨t₁, t₂, f, x⟩ =>
          .base (unitFib .dat ⟨t₁, x⟩, unitFib .dat ⟨t₂, f x⟩)
    | .zipDat, _ =>
        .mk ((t₁ : ValTy) × (t₂ : ValTy) × (t₃ : ValTy) × (t₁.Denote → t₂.Denote → t₃.Denote) × t₁.Denote × t₂.Denote)
          fun ⟨t₁, t₂, t₃, f, x, y⟩ =>
            .base (pairFib .dat .dat ⟨t₁, x⟩ ⟨t₂, y⟩, unitFib .dat ⟨t₃, f x y⟩)
    | .forkDat, _ =>
        .mk OwnDatVal fun v => .base (unitFib .dat v, pairFib .dat .dat v v)
    | .dropDat, _ =>
        .mk OwnDatVal fun v => .base (unitFib .dat v, Boundary.empty)
    | .readRes, _ =>
        .mk ((t : ValTy) × t.Denote) fun ⟨t, v⟩ =>
          let fv : ResModel (.file t) := v
          .base (unitFib .res ⟨.file t, fv⟩, pairFib .res .dat ⟨.file t, fv⟩ ⟨t, v⟩)
    | .allocLeaf, _ =>
        .mk ((Γ : ResEntries) × Bytes × (t : ValTy) × DirEntriesModel Γ × t.Denote)
          fun ⟨Γ, n, t, dm, v⟩ =>
            let fv : ResModel (.file t) := v
            let dIn : ResModel (.dir Γ) := dm
            let dOut : ResModel (.dir ((n, .file t) :: Γ)) := (fv, dm)
            .base (pairFib .res .dat ⟨.dir Γ, dIn⟩ ⟨t, v⟩, unitFib .res ⟨.dir ((n, .file t) :: Γ), dOut⟩)
    | .freeLeaf, _ =>
        .mk ((n : Bytes) × (s : ResSt) × (Γ : ResEntries) × ResModel s × DirEntriesModel Γ)
          fun ⟨n, s, Γ, v, dm⟩ =>
            let dIn : ResModel (.dir ((n, s) :: Γ)) := (v, dm)
            let dOut : ResModel (.dir Γ) := dm
            .base (unitFib .res ⟨.dir ((n, s) :: Γ), dIn⟩, unitFib .res ⟨.dir Γ, dOut⟩)
    | .splitRes, _ =>
        .mk ((Γ : ResEntries) × (Γ₁ : ResEntries) × (Γ₂ : ResEntries) × SplitRes Γ Γ₁ Γ₂ × DirEntriesModel Γ)
          fun ⟨Γ, Γ₁, Γ₂, sp, dm⟩ =>
            let (l, r) := splitResModels sp dm
            let dIn : ResModel (.dir Γ) := dm
            let dL : ResModel (.dir Γ₁) := l
            let dR : ResModel (.dir Γ₂) := r
            .base (unitFib .res ⟨.dir Γ, dIn⟩, pairFib .res .res ⟨.dir Γ₁, dL⟩ ⟨.dir Γ₂, dR⟩)
    | .joinRes, _ =>
        .mk ((Δ₁ : ResEntries) × (Δ₂ : ResEntries) × DirEntriesModel Δ₁ × DirEntriesModel Δ₂)
          fun ⟨Δ₁, Δ₂, l, r⟩ =>
            let dL : ResModel (.dir Δ₁) := l
            let dR : ResModel (.dir Δ₂) := r
            let dOut : ResModel (.dir (Δ₁ ++ Δ₂)) := joinResModels Δ₁ Δ₂ l r
            .base (pairFib .res .res ⟨.dir Δ₁, dL⟩ ⟨.dir Δ₂, dR⟩, unitFib .res ⟨.dir (Δ₁ ++ Δ₂), dOut⟩)
    | .spawnWorker, _ =>
        .mk (IslandId × (Γ : ResEntries) × (ret : ValTy) × (endF : EndFam) × DirEntriesModel Γ)
          fun ⟨id, Γ, ret, endF, dm⟩ =>
            let dIn : ResModel (.dir Γ) := dm
            .base (unitFib .res ⟨.dir Γ, dIn⟩,
                   unitFib .ctrl (.worker ret endF (env.mkWorker id Γ ret endF dm)))
    | .awaitWorker, _ =>
        .mk ((ret : ValTy) × (endF : EndFam) × OwnedWorker ret.Denote endF.EndModel)
          fun ⟨ret, endF, w⟩ =>
            let (optR, w') := w.stepOne
            let ⟨idx, st⟩ := w'.abort
            .base (unitFib .ctrl (.worker ret endF w),
                   pairFib .res .dat ⟨endF.atIdx idx, st⟩ ⟨.opt ret, optR⟩)
    | .abortWorker, _ =>
        .mk ((ret : ValTy) × (endF : EndFam) × OwnedWorker ret.Denote endF.EndModel)
          fun ⟨ret, endF, w⟩ =>
            let ⟨idx, st⟩ := w.abort
            .base (unitFib .ctrl (.worker ret endF w), unitFib .res ⟨endF.atIdx idx, st⟩)
    | .mountServer, _ =>
        .mk (IslandId × (s : ResSt) × (sig : WireSig) × ResModel s)
          fun ⟨id, s, sig, st⟩ =>
            let srv := (env.mkLocalSrv id s sig).unfold st
            .base (unitFib .res ⟨s, st⟩,
                   pairFib .ctrl .sharedSrv (.loopSrv s sig srv) (.custom sig srv.toSharedServer))
    | .serverStep, _ =>
        .mk ((s : ResSt) × (sig : WireSig) × LoopServer s sig × sig.req.Denote)
          fun ⟨s, sig, srv, q⟩ =>
            let (rep, srv') := srv.call q
            .base (pairFib .ctrl .dat (.loopSrv s sig srv) ⟨sig.req, q⟩,
                   pairFib .ctrl .dat (.loopSrv s sig srv') ⟨sig.rep, rep⟩)
    | .unmountServer, _ =>
        .mk ((s : ResSt) × (sig : WireSig) × LoopServer s sig)
          fun ⟨s, sig, srv⟩ =>
            .base (unitFib .ctrl (.loopSrv s sig srv), unitFib .res ⟨s, srv.reclaim⟩)
    | .callShared, _ =>
        .mk ((sig : WireSig) × Server sig.toPureSig × sig.req.Denote)
          fun ⟨sig, srv, q⟩ =>
            let (rep, srv') := srv.call q
            .base (pairFib .sharedSrv .dat (.custom sig srv) ⟨sig.req, q⟩,
                   pairFib .sharedSrv .dat (.custom sig srv') ⟨sig.rep, rep⟩)
    | .forkShared, _ =>
        .mk OwnSharedVal fun srv => .base (unitFib .sharedSrv srv, pairFib .sharedSrv .sharedSrv srv srv)
    | .dropShared, _ =>
        .mk OwnSharedVal fun srv => .base (unitFib .sharedSrv srv, Boundary.empty)

/-- **标准 `OwnBase.lift` 纯指称有色复范畴 `ownModelCat`**（零自造范畴结构）。 -/
def ownModelCat (env : ModelIslandEnv) : ColoredPolycategory.{0, 0} OwnModelTree :=
  OwnBase.lift (ownModelLiftSpec env)

/-- 自动继承 `OwnBase` 两重底守恒律（线性守恒 + 不可凭空铸造权限）。 -/
theorem ownModelCat_arrow_laws (env : ModelIslandEnv) (a : (ownModelCat env).ArrowIdx) :
    (Nonempty (LinPorts ((ownModelCat env).arrowEdge a).1) ↔
     Nonempty (LinPorts ((ownModelCat env).arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((ownModelCat env).arrowEdge a).2) →
     Nonempty (AuthPorts ((ownModelCat env).arrowEdge a).1)) :=
  OwnBase.lift_arrow_laws (ownModelLiftSpec env) a

theorem ownModelCat_baseProjection_laws (env : ModelIslandEnv)
    (a : (ownModelCat env).baseProjection.ArrowIdx) :
    (Nonempty (LinPorts ((ownModelCat env).baseProjection.arrowEdge a).1) ↔
     Nonempty (LinPorts ((ownModelCat env).baseProjection.arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((ownModelCat env).baseProjection.arrowEdge a).2) →
     Nonempty (AuthPorts ((ownModelCat env).baseProjection.arrowEdge a).1)) :=
  OwnBase.lift_baseProjection_laws (ownModelLiftSpec env) a

/- ## 2. `Prog` 零 `fuel` 纯指称求值器与外置策略（常驻 vs 惰性）等价主定理 -/

mutual
  def SlotModel : SlotSt → Type
    | .file t          => t.Denote
    | .dir es          => DirModel es
    | .workerI r endF  => OwnedWorker r.Denote endF.EndModel
  termination_by structural s => s

  def DirModel : DirCtx → Type
    | []          => PUnit
    | (_, s) :: r => SlotModel s × DirModel r
  termination_by structural es => es
end

mutual
  def slotModelOfRes : (s : ResSt) → ResModel s → SlotModel (SlotSt.ofRes s)
    | .file _, v => v
    | .dir es, d => dirModelOfRes es d
  termination_by structural s => s

  def dirModelOfRes : (es : ResEntries) → DirEntriesModel es → DirModel (DirCtx.ofResEntries es)
    | [],           PUnit.unit => PUnit.unit
    | (_, s) :: r,  (v, rest)  => (slotModelOfRes s v, dirModelOfRes r rest)
  termination_by structural es => es
end

mutual
  def resModelOfSlot : (s : ResSt) → SlotModel (SlotSt.ofRes s) → ResModel s
    | .file _, v => v
    | .dir es, d => resEntriesOfDir es d
  termination_by structural s => s

  def resEntriesOfDir : (es : ResEntries) → DirModel (DirCtx.ofResEntries es) → DirEntriesModel es
    | [],           PUnit.unit => PUnit.unit
    | (_, s) :: r,  (v, rest)  => (resModelOfSlot s v, resEntriesOfDir r rest)
  termination_by structural es => es
end

def getDirSlot (n : Bytes) {s : SlotSt} :
    {Γ : DirCtx} → lookupKey n Γ = some s → DirModel Γ → SlotModel s
  | [],            h, _       => by cases h
  | (k, s₀) :: xs, h, (v, vs) => by
    dsimp only [lookupKey] at h
    cases hk : (k == n) with
    | true =>
      rw [hk] at h
      cases h
      exact v
    | false =>
      rw [hk] at h
      exact getDirSlot n h vs

def setDirSlot (n : Bytes) {t : SlotSt} (val : SlotModel t) :
    {Γ : DirCtx} → DirModel Γ → DirModel (setKey n t Γ)
  | [],            PUnit.unit => PUnit.unit
  | (k, s₀) :: xs, (v, vs)    => by
    dsimp only [setKey]
    cases hk : (k == n) with
    | true => exact (val, vs)
    | false => exact (v, setDirSlot n val vs)

def delDirSlot (n : Bytes) : {Γ : DirCtx} → DirModel Γ → DirModel (delKey n Γ)
  | [],            PUnit.unit => PUnit.unit
  | (k, s₀) :: xs, (v, vs)    => by
    dsimp only [delKey]
    cases hk : (k == n) with
    | true => exact vs
    | false => exact (v, delDirSlot n vs)

def reorderDirModel : {Γ Δ : DirCtx} → Reorder Γ Δ → DirModel Γ → DirModel Δ
  | _, _, .refl,            m           => m
  | _, _, .cons _ r,        (v, vs)     => (v, reorderDirModel r vs)
  | _, _, .swap _ _,        (a, b, vs)  => (b, a, vs)
  | _, _, .trans r₁ r₂,     m           => reorderDirModel r₂ (reorderDirModel r₁ m)

def splitDirModel : {Γ Γ₁ Γ₂ : DirCtx} →
    SplitCtx Γ Γ₁ Γ₂ → DirModel Γ → DirModel Γ₁ × DirModel Γ₂
  | _, _, _, .nil,            PUnit.unit => (PUnit.unit, PUnit.unit)
  | _, _, _, .left _ _ tail,  (v, vs)    =>
    let (l, r) := splitDirModel tail vs
    ((v, l), r)
  | _, _, _, .right _ _ tail, (v, vs)    =>
    let (l, r) := splitDirModel tail vs
    (l, (v, r))

def joinDirModel : (Δ₁ Δ₂ : DirCtx) → DirModel Δ₁ → DirModel Δ₂ → DirModel (Δ₁ ++ Δ₂)
  | [],          _,  PUnit.unit, r => r
  | (_, _) :: t, Δ₂, (v, l),     r => (v, joinDirModel t Δ₂ l r)

/-- 运行期服务语境载体：每个 `.custom sig` 同时携带零 `fuel` 终余代数 `Server` 与调用历史（供 `withLocalServer` 退出收回）。 -/
def LiveSrvEntry : SharedKind → Type
  | .oracle     => KernelServer
  | .custom sig => Server sig.toPureSig × List sig.req.Denote

def SrvEnv : SharedCtx → Type
  | []           => PUnit
  | (_, sk) :: r => LiveSrvEntry sk × SrvEnv r

def callCustomInEnv (ep : Bytes) {sig : WireSig} (req : sig.req.Denote) :
    {Θ : SharedCtx} → lookupKey ep Θ = some (.custom sig) → SrvEnv Θ → sig.rep.Denote × SrvEnv Θ
  | [],            h, _         => by cases h
  | (k, sk) :: xs, h, (e, rest) => by
    dsimp only [lookupKey] at h
    cases hk : (k == ep) with
    | true =>
      rw [hk] at h
      cases h
      let (srv, log) := e
      let (rep, srv') := srv.call req
      exact (rep, ((srv', log ++ [req]), rest))
    | false =>
      rw [hk] at h
      let (rep, rest') := callCustomInEnv ep req h rest
      exact (rep, (e, rest'))

def callOracleInEnv (ep : Bytes) (op : KernelOp) :
    {Θ : SharedCtx} → lookupKey ep Θ = some .oracle → SrvEnv Θ → KernelReply op.retKind × SrvEnv Θ
  | [],            h, _         => by cases h
  | (k, sk) :: xs, h, (e, rest) => by
    dsimp only [lookupKey] at h
    cases hk : (k == ep) with
    | true =>
      rw [hk] at h
      cases h
      let (rep, srv') := e.call op
      exact (rep, (srv', rest))
    | false =>
      rw [hk] at h
      let (rep, rest') := callOracleInEnv ep op h rest
      exact (rep, (e, rest'))

private theorem lookupKey_setKey_ne {α : Type} (n m : Bytes) (v : α) (xs : List (Bytes × α))
    (hNe : m ≠ n) : lookupKey m (setKey n v xs) = lookupKey m xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨k, val⟩
    simp only [setKey]
    cases hk : (k == n) with
    | true =>
      have hkn : k = n := beq_iff_eq.mp hk
      subst hkn
      have hNeB : (k == m) = false := beq_eq_false_iff_ne.mpr hNe.symm
      simp [lookupKey, hNeB]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lookupKey]
      cases hkm : (k == m) with
      | true => simp
      | false => simp [ih]

private theorem allWorkersIn_setKey_of_not_mem (ret : ValTy) (endF : EndFam)
    (n : Bytes) (sNew : SlotSt) (ns : List Bytes) (Γ : DirCtx)
    (hNotMem : ns.contains n = false)
    (hAll : allWorkersIn ret endF ns Γ = true) :
    allWorkersIn ret endF ns (setKey n sNew Γ) = true := by
  induction ns with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.contains, List.elem] at hNotMem
    cases hEq : (n == m) with
    | true => rw [hEq] at hNotMem; cases hNotMem
    | false =>
      rw [hEq] at hNotMem
      have hNe : m ≠ n := fun h => (beq_eq_false_iff_ne.mp hEq) h.symm
      simp only [allWorkersIn, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hAll ⊢
      constructor
      · rw [lookupKey_setKey_ne n m sNew Γ hNe]
        exact hAll.1
      · exact ih hNotMem hAll.2

def abortManyWorkers (ret : ValTy) (endF : EndFam) :
    (victims : List Bytes) → {Γ : DirCtx} →
    distinctNames victims = true →
    allWorkersIn ret endF victims Γ = true →
    DirModel Γ → (idxs : IdxVec endF victims.length) × DirModel (recoverManySlots endF victims idxs Γ)
  | [],      _, _, _, dm => ⟨PUnit.unit, dm⟩
  | n :: ns, Γ, hDist, hAll, dm =>
    let hDistParts : (!ns.contains n) = true ∧ distinctNames ns = true := by
      simp only [distinctNames, Bool.and_eq_true] at hDist
      exact hDist
    let hNotMem : ns.contains n = false := by
      have h := hDistParts.1
      cases hc : ns.contains n with
      | false => rfl
      | true => rw [hc] at h; cases h
    let hAllParts : lookupKey n Γ = some (.workerI ret endF) ∧ allWorkersIn ret endF ns Γ = true := by
      simp only [allWorkersIn, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hAll
      exact hAll
    let w : OwnedWorker ret.Denote endF.EndModel := getDirSlot n hAllParts.1 dm
    let ab := w.abort
    let idx := ab.1
    let st := ab.2
    let dm₁ : DirModel (setKey n (SlotSt.ofRes (endF.atIdx idx)) Γ) :=
      setDirSlot n (slotModelOfRes (endF.atIdx idx) st) dm
    let hRest' := allWorkersIn_setKey_of_not_mem ret endF n (SlotSt.ofRes (endF.atIdx idx)) ns Γ
      hNotMem hAllParts.2
    let tail := abortManyWorkers ret endF ns hDistParts.2 hRest' dm₁
    ⟨(idx, tail.1), tail.2⟩

/-- 外置后端激活模式（仅作用于运行期求值器，**完全不侵入 `Prog` 或 `LoopServer` 契约**）：
    - `eager`：模拟外置配置 `ActivationPolicy.alwaysOn`；
    - `lazy sleepAfter`：模拟外置配置 `ActivationPolicy.lazySocket`（休眠 `dormant` 启动，每次调用冷启，可选请求后落盘休眠）。 -/
inductive BackendMode where
  | eager
  | lazy (sleepAfter : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- 单步命令 `Cmd` 的零 `fuel` 纯指称求值。 -/
def evalCmd {Θ : SharedCtx} {s t : SlotSt} {A : Type}
    (c : Cmd Θ s t A) (srvEnv : SrvEnv Θ) (st : SlotModel s) :
    A × SlotModel t × SrvEnv Θ :=
  match c with
  | .read => (st, st, srvEnv)
  | .reorder p => ((), reorderDirModel p st, srvEnv)
  | .create _ _ _ v => ((), (v, st), srvEnv)
  | .unlink n _ => ((), delDirSlot n st, srvEnv)
  | .mkdir _ _ => ((), (PUnit.unit, st), srvEnv)
  | .rmdir n _ => ((), delDirSlot n st, srvEnv)
  | .callShared ep hs req =>
    let (rep, srvEnv') := callCustomInEnv ep req hs srvEnv
    (rep, st, srvEnv')
  | .callOracleCheck ep ho deps mod =>
    let (rep, srvEnv') := callOracleInEnv ep (.checkModule deps mod) ho srvEnv
    (rep, st, srvEnv')
  | .callOracleVerify ep ho cand =>
    let (rep, srvEnv') := callOracleInEnv ep (.verifyExeSeal cand) ho srvEnv
    (rep, st, srvEnv')

/-- 辅助步：按外置策略运行单个局部自循环服务体并收回更新后的静态对象 `ResModel srvSt`。 -/
def runLocalServerBody (env : ModelIslandEnv) (policyOf : IslandId → BackendMode)
    {Ψ : SpecCtx} {Θ : SharedCtx} {Γ Δ : DirCtx} {A : Type}
    {srvSt : ResSt} {sig : WireSig}
    (epId : Bytes) (specKey : Bytes)
    (initRes : ResModel srvSt)
    (body : Prog Ψ ((epId, .custom sig) :: Θ) (.dir Γ) (.dir Δ) A)
    (srvEnv : SrvEnv Θ) (sibSt : DirModel Γ)
    (evalBody : (initSrv : Server sig.toPureSig) →
      A × DirModel Δ × ((Server sig.toPureSig × List sig.req.Denote) × SrvEnv Θ)) :
    A × ResModel srvSt × DirModel Δ × SrvEnv Θ :=
  let coalg : LoopServerCoalg srvSt sig := env.mkLocalSrv specKey srvSt sig
  match policyOf specKey with
  | .eager =>
    let (a, sibOut, ((_, reqLog), srvEnvOuter)) := evalBody (coalg.toServerCoalg.unfold initRes)
    (a, coalg.toServerCoalg.runHistory initRes reqLog, sibOut, srvEnvOuter)
  | .lazy sleepAfter =>
    let (a, sibOut, ((_, reqLog), srvEnvOuter)) :=
      evalBody ((coalg.toLazyCoalg sleepAfter).unfold (.dormant initRes))
    (a, ((coalg.toLazyCoalg sleepAfter).runHistory (.dormant initRes) reqLog).diskView, sibOut, srvEnvOuter)

theorem runLocalServerBody_eq_eager (env : ModelIslandEnv) (policyOf : IslandId → BackendMode)
    {Ψ : SpecCtx} {Θ : SharedCtx} {Γ Δ : DirCtx} {A : Type}
    {srvSt : ResSt} {sig : WireSig}
    (epId : Bytes) (specKey : Bytes)
    (initRes : ResModel srvSt)
    (body : Prog Ψ ((epId, .custom sig) :: Θ) (.dir Γ) (.dir Δ) A)
    (srvEnv : SrvEnv Θ) (sibSt : DirModel Γ)
    (evalBody : (initSrv : Server sig.toPureSig) →
      A × DirModel Δ × ((Server sig.toPureSig × List sig.req.Denote) × SrvEnv Θ)) :
    runLocalServerBody env policyOf epId specKey initRes body srvEnv sibSt evalBody =
    let coalg : LoopServerCoalg srvSt sig := env.mkLocalSrv specKey srvSt sig
    let (a, sibOut, ((_, reqLog), srvEnvOuter)) := evalBody (coalg.toServerCoalg.unfold initRes)
    (a, coalg.toServerCoalg.runHistory initRes reqLog, sibOut, srvEnvOuter) := by
  unfold runLocalServerBody
  cases policyOf specKey with
  | eager => rfl
  | lazy sleepAfter =>
    dsimp only
    let coalg := env.mkLocalSrv specKey srvSt sig
    have hU : (coalg.toLazyCoalg sleepAfter).unfold (.dormant initRes) =
              coalg.toServerCoalg.unfold initRes :=
      lazy_alwaysOn_equiv coalg sleepAfter (.dormant initRes)
    rw [hU]
    cases evalBody (coalg.toServerCoalg.unfold initRes) with
    | mk a rest =>
      rcases rest with ⟨sibOut, ⟨_, reqLog⟩, srvEnvOuter⟩
      have hR := lazy_reclaim_after_history coalg sleepAfter (.dormant initRes) reqLog
      exact congrArg (fun r => (a, r, sibOut, srvEnvOuter)) hR

theorem runLocalServerBody_congr (env : ModelIslandEnv)
    (policy₁ policy₂ : IslandId → BackendMode)
    {Ψ : SpecCtx} {Θ : SharedCtx} {Γ Δ : DirCtx} {A : Type}
    {srvSt : ResSt} {sig : WireSig}
    (epId : Bytes) (specKey : Bytes)
    (initRes : ResModel srvSt)
    (body : Prog Ψ ((epId, .custom sig) :: Θ) (.dir Γ) (.dir Δ) A)
    (srvEnv : SrvEnv Θ) (sibSt : DirModel Γ)
    (evalBody₁ evalBody₂ : (initSrv : Server sig.toPureSig) →
      A × DirModel Δ × ((Server sig.toPureSig × List sig.req.Denote) × SrvEnv Θ))
    (hEval : ∀ initSrv, evalBody₁ initSrv = evalBody₂ initSrv) :
    runLocalServerBody env policy₁ epId specKey initRes body srvEnv sibSt evalBody₁ =
    runLocalServerBody env policy₂ epId specKey initRes body srvEnv sibSt evalBody₂ := by
  rw [runLocalServerBody_eq_eager env policy₁, runLocalServerBody_eq_eager env policy₂]
  dsimp only
  rw [hEval]

/-- `Prog` 零 `fuel` 纯指称求值器（按外置策略表 `policyOf : IslandId → BackendMode` 驱动每个局部服务）。 -/
def evalProg (env : ModelIslandEnv) (policyOf : IslandId → BackendMode)
    {Ψ : SpecCtx} {Θ : SharedCtx} {s t : SlotSt} {A : Type}
    (p : Prog Ψ Θ s t A) (srvEnv : SrvEnv Θ) (st : SlotModel s) :
    A × SlotModel t × SrvEnv Θ :=
  match p with
  | .done a => (a, st, srvEnv)
  | .step c k =>
    let (a, st₁, srvEnv₁) := evalCmd c srvEnv st
    evalProg env policyOf (k a) srvEnv₁ st₁
  | .focus n hAt child k =>
    let subSt := getDirSlot n hAt st
    let (a, subSt', srvEnv₁) := evalProg env policyOf child srvEnv subSt
    evalProg env policyOf (k a) srvEnv₁ (setDirSlot n subSt' st)
  | .par sp _ p₁ p₂ k =>
    let (st₁, st₂) := splitDirModel sp st
    let (a, st₁', srvEnv₁) := evalProg env policyOf p₁ srvEnv st₁
    let (b, st₂', srvEnv₂) := evalProg env policyOf p₂ srvEnv₁ st₂
    evalProg env policyOf (k a b) srvEnv₂ (joinDirModel _ _ st₁' st₂')
  | .withLocalServer (srvSt := srvSt) epId slotName specKey _ hSlot _ body k =>
    let initRes : ResModel srvSt := resModelOfSlot srvSt (getDirSlot slotName hSlot st)
    let sibSt := delDirSlot slotName st
    let (a, finalRes, sibOut, srvEnvOuter) :=
      runLocalServerBody env policyOf epId specKey initRes body srvEnv sibSt
        (fun initSrv => evalProg env policyOf body ((initSrv, []), srvEnv) sibSt)
    evalProg env policyOf (k a) srvEnvOuter (slotModelOfRes srvSt finalRes, sibOut)
  | .spawnWorker (reqDir := reqDir) (ret := ret) (endF := endF) slotName specKey _ hDir k =>
    let initDir : DirEntriesModel reqDir := resEntriesOfDir reqDir (getDirSlot slotName hDir st)
    let w : SlotModel (.workerI ret endF) := env.mkWorker specKey reqDir ret endF initDir
    evalProg env policyOf k srvEnv (setDirSlot slotName (t := .workerI ret endF) w st)
  | .awaitWorker slotName hW k =>
    let w := getDirSlot slotName hW st
    let (optR, w') := w.stepOne
    let ⟨idx, endRes⟩ := w'.abort
    evalProg env policyOf (k optR idx) srvEnv (setDirSlot slotName (slotModelOfRes _ endRes) st)
  | .awaitAnyP _ _ _ _ onPending =>
    evalProg env policyOf onPending srvEnv st
  | .abortManyP (ret := ret) (endF := endF) victims hDist hAll k =>
    let ⟨idxs, st'⟩ := abortManyWorkers ret endF victims hDist hAll st
    evalProg env policyOf (k idxs) srvEnv st'

/-- **外置激活策略透明性主定理（`evalProg_policy_invariant`）**：
    对任意完整并发脚本 `p : Prog Ψ Θ s t A`，无论外置配置表 `policy₁` / `policy₂` 为各个局部服务
    选择常驻 `eager`（`alwaysOn`）还是任意惰性休眠-冷启 `lazy sleepAfter`（`lazySocket`），
    `evalProg` 所得返回值、最终目录树状态与外层服务语境**严格相等**！ -/
theorem evalProg_policy_invariant (env : ModelIslandEnv)
    (policy₁ policy₂ : IslandId → BackendMode)
    {Ψ : SpecCtx} {Θ : SharedCtx} {s t : SlotSt} {A : Type}
    (p : Prog Ψ Θ s t A) (srvEnv : SrvEnv Θ) (st : SlotModel s) :
    evalProg env policy₁ p srvEnv st = evalProg env policy₂ p srvEnv st := by
  induction p with
  | done _ => rfl
  | step c k ih =>
    dsimp only [evalProg]
    exact ih _ _ _
  | focus n hAt child k ihChild ihK =>
    dsimp only [evalProg]
    rw [ihChild srvEnv (getDirSlot n hAt st)]
    exact ihK _ _ _
  | par sp _ p₁ p₂ k ih₁ ih₂ ihK =>
    dsimp only [evalProg]
    rw [ih₁ srvEnv (splitDirModel sp st).1]
    rw [ih₂ _ (splitDirModel sp st).2]
    exact ihK _ _ _ _
  | @withLocalServer Θ Γ Δ u A B srvSt sig epId slotName specKey hSpec hSlot hFreshOut body k ihBody ihK =>
    dsimp only [evalProg]
    let dm : DirModel Γ := st
    let r1 := runLocalServerBody env policy₁ epId specKey
      (resModelOfSlot srvSt (getDirSlot slotName hSlot dm)) body srvEnv (delDirSlot slotName dm)
      (fun initSrv => evalProg env policy₁ body ((initSrv, []), srvEnv) (delDirSlot slotName dm))
    let r2 := runLocalServerBody env policy₂ epId specKey
      (resModelOfSlot srvSt (getDirSlot slotName hSlot dm)) body srvEnv (delDirSlot slotName dm)
      (fun initSrv => evalProg env policy₂ body ((initSrv, []), srvEnv) (delDirSlot slotName dm))
    have hR : r1 = r2 :=
      runLocalServerBody_congr env policy₁ policy₂ epId specKey
        (resModelOfSlot srvSt (getDirSlot slotName hSlot dm)) body srvEnv (delDirSlot slotName dm)
        _ _ (fun initSrv => ihBody ((initSrv, []), srvEnv) (delDirSlot slotName dm))
    change evalProg env policy₁ (k r1.1) r1.2.2.2 (slotModelOfRes srvSt r1.2.1, r1.2.2.1) =
           evalProg env policy₂ (k r2.1) r2.2.2.2 (slotModelOfRes srvSt r2.2.1, r2.2.2.1)
    rw [hR]
    exact ihK _ _ _
  | spawnWorker _ _ _ _ k ih =>
    dsimp only [evalProg]
    exact ih _ _
  | awaitWorker _ _ k ih =>
    dsimp only [evalProg]
    exact ih _ _ _ _
  | awaitAnyP _ _ _ _ onPending _ ihP =>
    dsimp only [evalProg]
    exact ihP _ _
  | abortManyP _ _ _ k ih =>
    dsimp only [evalProg]
    exact ih _ _ _

/- ## 3. 零 `fuel` 具体求值与切消门禁 -/

/-- 测试用环境：`credDbResSt` / `credDbSig` 绑定到凭证自循环服务 `credDbCoalg secret`。 -/
def demoModelEnv (secret : Bytes) : ModelIslandEnv where
  mkLocalSrv _ s sig :=
    if h : s = credDbResSt ∧ sig = credDbSig then
      h.1 ▸ h.2 ▸ credDbCoalg secret
    else
      { onCall := fun st _ => (sig.rep.defaultVal, st) }
  mkWorker _ _ ret endF _ :=
    { stepAt := fun _ => some ret.defaultVal
      abortAt := fun _ => endF.defaultEndModel }

private def dummyOracle : KernelServer :=
  Server.ofPure fun _ => Except.error [78, 79]

private theorem demoModelEnv_credDb (secret : Bytes) :
    (demoModelEnv secret).mkLocalSrv [100] credDbResSt credDbSig = credDbCoalg secret := by
  dsimp only [demoModelEnv]
  rw [dif_pos ⟨rfl, rfl⟩]

/-- **正向切消门禁 1（常驻策略 `eager`）**：
    `parLocalServerProg` 挂载局部自循环服务、并发两次授权调用（`+12`、`+20`）、自动收回原目录并读取终值，
    在零 `fuel` 下严格归约为 `(.inr 22, .inr 42, 42)`！ -/
theorem parLocalServerProg_eval_eager :
    let secret : Bytes := [75, 69, 89]
    (evalProg (demoModelEnv secret) (fun _ => .eager)
      (parLocalServerProg secret) (dummyOracle, PUnit.unit) PUnit.unit).1 =
    ((.inr 22 : Bytes ⊕ UInt32), (.inr 42 : Bytes ⊕ UInt32), (42 : UInt32)) := by
  dsimp only [parLocalServerProg, dbCallSubProg, Prog.weaken, Cmd.weaken,
    evalProg, evalCmd, runLocalServerBody]
  rw [demoModelEnv_credDb]
  rfl

/-- **正向切消门禁 2（惰性休眠-冷启策略 `lazy true`）**：
    同一份 `parLocalServerProg`（代码零改动！）在外置策略切为 `lazy true`（休眠启动、每次请求冷启后落盘休眠）时，
    由外置策略透明性主定理直接推出完全相同的 `(.inr 22, .inr 42, 42)`！ -/
theorem parLocalServerProg_eval_lazy :
    let secret : Bytes := [75, 69, 89]
    (evalProg (demoModelEnv secret) (fun _ => .lazy true)
      (parLocalServerProg secret) (dummyOracle, PUnit.unit) PUnit.unit).1 =
    ((.inr 22 : Bytes ⊕ UInt32), (.inr 42 : Bytes ⊕ UInt32), (42 : UInt32)) :=
  (congrArg Prod.fst
    (evalProg_policy_invariant (demoModelEnv [75, 69, 89])
      (fun _ => .lazy true) (fun _ => .eager)
      (parLocalServerProg [75, 69, 89]) (dummyOracle, PUnit.unit) PUnit.unit)).trans
    parLocalServerProg_eval_eager

/-- **正向切消门禁 3（多 Worker 批量抢占回收 `batchPreemptProg`）**：
    批量抢占回收 `[1]`、`[2]` 同时保护文件 `[9]`（值为 `77`），零 `fuel` 归约为 `77`！ -/
theorem batchPreemptProg_eval :
    (evalProg (demoModelEnv []) (fun _ => .eager)
      batchPreemptProg PUnit.unit PUnit.unit).1 = (77 : UInt32) := by
  dsimp only [batchPreemptProg, evalProg, evalCmd, abortManyWorkers, demoModelEnv,
    getDirSlot, setDirSlot, delDirSlot, slotModelOfRes, resModelOfSlot,
    OwnedWorker.abort, EndFam.defaultEndModel, EndFam.atIdx, emptyWorkerEnd, EndFam.singleton,
    ResSt.defaultModel, DirEntries.defaultModel]
  rfl

end Ownership.ModelFunctor
