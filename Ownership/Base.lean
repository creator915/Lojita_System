import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base

namespace Ownership.Base
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle

/-
# 所有权与进程调度底世界 `T0` 蓝图（`Ownership.Base`）

## 本文件用到的规范范畴原语（全部来自 `LojitaCtx.ColoredPolycategory`，零自造范畴结构）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`PolyProfunctor`、
  `ColoredPolycategory.ofType`、`LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`。
- **函子层（`Functor`）**：`ColorMap` / `ColorMap.id`、`PolyArrowMap`、`PolyProfunctorMap`、`Proarrow`。
- **虚装备层（`Equipment`）**：`companion`、`vcompProf`、`composeArrow`、`ProChain`、`evalChain`、
  `evalChainAux`、`VirtualCell`。

## 结构总览
1. **四象限底世界 `OwnBase`**（1 层纯单点 `ColoredPolycategory.ofType`）：
   - 四色端口 `QuadColor := { dat, res, ctrl, sharedSrv }`：
     - `.dat`：笛卡尔纯数据（凭证、命令、应答、哈希、印章），与所有权无关，可自由复制/丢弃；
     - `.res`：静态目录/文件树所有权对象，严格线性（反仿射：不可静默丢弃、不可复制）；
     - `.ctrl`：活跃进程生命周期控制权（有限 Worker 或循环自态射 `Server`），严格线性，必须回收归还 `.res`；
     - `.sharedSrv`：活跃服务语境 `Ψ` 中的调用接口句柄（可复制/丢弃并发起 `.dat` 交互，无所有权、无关停权）。
   - **提升与底投影继承**：证明任意 `OwnBase.lift spec` 及其 `baseProjection` 自动继承全部底守恒律。
2. **合法调度生成链 `OwnValidChain`**（直接建在标准 `ProChain` 上，端口同构复用 Mathlib `Equiv`）。
3. **两重虚装备抽象解释可靠性（`VirtualCell`）与 Dialectica 正反门禁**：
   - 线性守恒抽象解释 `validChain_linear_sound : VirtualCell projLinear projLinear ch _`；
   - 权限不凭空铸造抽象解释 `validChain_auth_sound : VirtualCell projAuth projAuth ch _`；
   - 三条正式负向反驳门禁（`: False`）：
     1. `gate_cannot_drop_ctrl` / `no_linear_leakage`：不可静默丢弃 `.ctrl` 或 `.res`；
     2. `gate_caller_cannot_stop` / `caller_cannot_mint_linear`：纯 `.sharedSrv`+`.dat` 调用方不可关停或伪造 `.res`/`.ctrl`；
     3. `gate_cannot_forge_unmounted_service`：纯 `.dat` 上下文（无已挂载 `.sharedSrv`、无 `.res`/`.ctrl`）不可凭空造出或调用未挂载服务。
   - 两条正向可达 `ProChain` 切消见证：`localServerLifecycleChain` 与 `workerPreemptChain`。
-/

/- ## 1. 四象限底世界 `OwnBase` 与 `lift` 继承 -/

/-- 四象限底端口颜色（所有权对象 `.res` / 活跃控制 `.ctrl` 与纯数据 `.dat` / 服务接口 `.sharedSrv` 严格分离）。 -/
inductive QuadColor where
  | dat
  | res
  | ctrl
  | sharedSrv
  deriving Repr, DecidableEq, Inhabited

/-- 四象限底世界 `T0` 的原子生成多箭头。 -/
inductive OwnBaseOp where
  -- 笛卡尔纯数据（与所有权无关）
  | constDat      -- ()           → (.dat)
  | mapDat        -- (.dat)       → (.dat)
  | zipDat        -- (.dat, .dat) → (.dat)
  | forkDat       -- (.dat)       → (.dat, .dat)
  | dropDat       -- (.dat)       → ()
  -- 静态所有权对象操作（反仿射严格线性）
  | readRes       -- (.res)       → (.res, .dat)
  | allocLeaf     -- (.res, .dat) → (.res)
  | freeLeaf      -- (.res)       → (.res)
  | splitRes      -- (.res)       → (.res, .res)
  | joinRes       -- (.res, .res) → (.res)
  -- 有限 Worker 态射与循环自态射 Server 生命周期
  | spawnWorker   -- (.res)       → (.ctrl)
  | awaitWorker   -- (.ctrl)      → (.res, .dat)
  | abortWorker   -- (.ctrl)      → (.res)
  | mountServer   -- (.res)       → (.ctrl, .sharedSrv)
  | serverStep    -- (.ctrl, .dat) → (.ctrl, .dat)
  | unmountServer -- (.ctrl)      → (.res)
  -- 服务接口调用（纯 `.dat` 收发，零所有权、零关停权）
  | callShared    -- (.sharedSrv, .dat) → (.sharedSrv, .dat)
  | forkShared    -- (.sharedSrv)       → (.sharedSrv, .sharedSrv)
  | dropShared    -- (.sharedSrv)       → ()
  deriving Repr, DecidableEq, Inhabited

/-- 原生 `n → m` 多端口超边边界（零 `List`、零自造电路类型）。 -/
def OwnBaseOp.edge : OwnBaseOp → Hyperedge.{0, 0, 0} QuadColor QuadColor
  | .constDat      => (Boundary.empty,               Boundary.unit .dat)
  | .mapDat        => (Boundary.unit .dat,           Boundary.unit .dat)
  | .zipDat        => (Boundary.pair .dat .dat,      Boundary.unit .dat)
  | .forkDat       => (Boundary.unit .dat,           Boundary.pair .dat .dat)
  | .dropDat       => (Boundary.unit .dat,           Boundary.empty)
  | .readRes       => (Boundary.unit .res,           Boundary.pair .res .dat)
  | .allocLeaf     => (Boundary.pair .res .dat,      Boundary.unit .res)
  | .freeLeaf      => (Boundary.unit .res,           Boundary.unit .res)
  | .splitRes      => (Boundary.unit .res,           Boundary.pair .res .res)
  | .joinRes       => (Boundary.pair .res .res,      Boundary.unit .res)
  | .spawnWorker   => (Boundary.unit .res,           Boundary.unit .ctrl)
  | .awaitWorker   => (Boundary.unit .ctrl,          Boundary.pair .res .dat)
  | .abortWorker   => (Boundary.unit .ctrl,          Boundary.unit .res)
  | .mountServer   => (Boundary.unit .res,           Boundary.pair .ctrl .sharedSrv)
  | .serverStep    => (Boundary.pair .ctrl .dat,     Boundary.pair .ctrl .dat)
  | .unmountServer => (Boundary.unit .ctrl,          Boundary.unit .res)
  | .callShared    => (Boundary.pair .sharedSrv .dat, Boundary.pair .sharedSrv .dat)
  | .forkShared    => (Boundary.unit .sharedSrv,     Boundary.pair .sharedSrv .sharedSrv)
  | .dropShared    => (Boundary.unit .sharedSrv,     Boundary.empty)

/-- 标准 1 层单点颜色树与有色复范畴 `OwnBase`。 -/
abbrev OwnBaseTree : ColorTree.{0, 0} := ColorTree.mono QuadColor _root_.id

def OwnBase : ColoredPolycategory.{0, 0} OwnBaseTree :=
  ColoredPolycategory.ofType QuadColor OwnBaseOp OwnBaseOp.edge

/-- 由 `OwnBase` 抽出的虚装备端虚箭头 `Proarrow OwnBaseTree OwnBaseTree`。 -/
def ownBasePro : Proarrow.{0, 0} OwnBaseTree OwnBaseTree :=
  .mk OwnBase.ArrowIdx (fun a => .base (OwnBase.arrowEdge a))

/- ## 2. 端口分类与两重底世界守恒律（线性守恒 + 权限不凭空铸造） -/

/-- 严格线性所有权端口判别（`.res` / `.ctrl`）。 -/
def isLinear : QuadColor → Bool
  | .res       => true
  | .ctrl      => true
  | .dat       => false
  | .sharedSrv => false

/-- 非纯数据权限端口判别（`.res` / `.ctrl` / `.sharedSrv`）。 -/
def hasAuthority : QuadColor → Bool
  | .res       => true
  | .ctrl      => true
  | .sharedSrv => true
  | .dat       => false

abbrev LinPorts (b : Boundary.{0, 0} QuadColor) : Type :=
  { i : b.1 // isLinear (b.2 i) = true }

abbrev AuthPorts (b : Boundary.{0, 0} QuadColor) : Type :=
  { i : b.1 // hasAuthority (b.2 i) = true }

/-- 边界仅含指数端口（`.dat` / `.sharedSrv`，不含任何 `.res` / `.ctrl`）。 -/
def AllExponential (b : Boundary.{0, 0} QuadColor) : Prop :=
  ∀ i : b.1, isLinear (b.2 i) = false

/-- 边界仅含纯数据 `.dat`（不含任何所有权或已挂载服务接口）。 -/
def AllPureDat (b : Boundary.{0, 0} QuadColor) : Prop :=
  ∀ i : b.1, hasAuthority (b.2 i) = false

/-- 单条多箭头守恒线性所有权存在性：`Nonempty (LinPorts in) ↔ Nonempty (LinPorts out)`。 -/
def ArrowConservesLinear (a : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor) : Prop :=
  Nonempty (LinPorts a.edge.1) ↔ Nonempty (LinPorts a.edge.2)

/-- 单条多箭头不可从纯 `.dat` 凭空铸造权限：`Nonempty (AuthPorts out) → Nonempty (AuthPorts in)`。 -/
def ArrowNoAuthMint (a : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor) : Prop :=
  Nonempty (AuthPorts a.edge.2) → Nonempty (AuthPorts a.edge.1)

theorem OwnBaseOp.edge_conservesLinear (op : OwnBaseOp) :
    Nonempty (LinPorts op.edge.1) ↔ Nonempty (LinPorts op.edge.2) := by
  cases op with
  | constDat =>
    constructor
    · rintro ⟨⟨i, _⟩⟩; exact PEmpty.elim i
    · rintro ⟨⟨_, hi⟩⟩; cases hi
  | mapDat =>
    constructor <;> rintro ⟨⟨_, hi⟩⟩ <;> cases hi
  | zipDat =>
    constructor
    · rintro ⟨⟨⟨b⟩, hi⟩⟩; cases b <;> cases hi
    · rintro ⟨⟨_, hi⟩⟩; cases hi
  | forkDat =>
    constructor
    · rintro ⟨⟨_, hi⟩⟩; cases hi
    · rintro ⟨⟨⟨b⟩, hi⟩⟩; cases b <;> cases hi
  | dropDat =>
    constructor
    · rintro ⟨⟨_, hi⟩⟩; cases hi
    · rintro ⟨⟨i, _⟩⟩; exact PEmpty.elim i
  | readRes =>
    exact ⟨fun _ => ⟨⟨⟨false⟩, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | allocLeaf =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨⟨false⟩, rfl⟩⟩⟩
  | freeLeaf =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | splitRes =>
    exact ⟨fun _ => ⟨⟨⟨false⟩, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | joinRes =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨⟨false⟩, rfl⟩⟩⟩
  | spawnWorker =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | awaitWorker =>
    exact ⟨fun _ => ⟨⟨⟨false⟩, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | abortWorker =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | mountServer =>
    exact ⟨fun _ => ⟨⟨⟨false⟩, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | serverStep =>
    exact ⟨fun _ => ⟨⟨⟨false⟩, rfl⟩⟩, fun _ => ⟨⟨⟨false⟩, rfl⟩⟩⟩
  | unmountServer =>
    exact ⟨fun _ => ⟨⟨PUnit.unit, rfl⟩⟩, fun _ => ⟨⟨PUnit.unit, rfl⟩⟩⟩
  | callShared =>
    constructor <;> rintro ⟨⟨⟨b⟩, hi⟩⟩ <;> cases b <;> cases hi
  | forkShared =>
    constructor
    · rintro ⟨⟨_, hi⟩⟩; cases hi
    · rintro ⟨⟨⟨b⟩, hi⟩⟩; cases b <;> cases hi
  | dropShared =>
    constructor
    · rintro ⟨⟨_, hi⟩⟩; cases hi
    · rintro ⟨⟨i, _⟩⟩; exact PEmpty.elim i

theorem OwnBaseOp.edge_noAuthMint (op : OwnBaseOp) :
    Nonempty (AuthPorts op.edge.2) → Nonempty (AuthPorts op.edge.1) := by
  cases op with
  | constDat => rintro ⟨⟨_, hi⟩⟩; cases hi
  | mapDat => rintro ⟨⟨_, hi⟩⟩; cases hi
  | zipDat => rintro ⟨⟨_, hi⟩⟩; cases hi
  | forkDat => rintro ⟨⟨⟨b⟩, hi⟩⟩; cases b <;> cases hi
  | dropDat => rintro ⟨⟨i, _⟩⟩; exact PEmpty.elim i
  | dropShared => rintro ⟨⟨i, _⟩⟩; exact PEmpty.elim i
  | readRes => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | allocLeaf => intro _; exact ⟨⟨⟨false⟩, rfl⟩⟩
  | freeLeaf => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | splitRes => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | joinRes => intro _; exact ⟨⟨⟨false⟩, rfl⟩⟩
  | spawnWorker => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | awaitWorker => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | abortWorker => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | mountServer => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | serverStep => intro _; exact ⟨⟨⟨false⟩, rfl⟩⟩
  | unmountServer => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | callShared => intro _; exact ⟨⟨⟨false⟩, rfl⟩⟩
  | forkShared => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩

/-- **提升继承定理**：对任意 `LiftSpec OwnBase`，升维后的全空间每条多箭头自动继承两重底守恒律。 -/
theorem OwnBase.lift_arrow_laws (spec : LiftSpec.{0, 0} OwnBase)
    (a : (OwnBase.lift spec).ArrowIdx) :
    (Nonempty (LinPorts ((OwnBase.lift spec).arrowEdge a).1) ↔
     Nonempty (LinPorts ((OwnBase.lift spec).arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((OwnBase.lift spec).arrowEdge a).2) →
     Nonempty (AuthPorts ((OwnBase.lift spec).arrowEdge a).1)) :=
  ⟨OwnBaseOp.edge_conservesLinear a.1, OwnBaseOp.edge_noAuthMint a.1⟩

/-- **底投影继承定理**：任意 `OwnBase.lift spec` 经 `baseProjection` 投回底空间仍满足两重守恒律。 -/
theorem OwnBase.lift_baseProjection_laws (spec : LiftSpec.{0, 0} OwnBase)
    (a : (OwnBase.lift spec).baseProjection.ArrowIdx) :
    (Nonempty (LinPorts ((OwnBase.lift spec).baseProjection.arrowEdge a).1) ↔
     Nonempty (LinPorts ((OwnBase.lift spec).baseProjection.arrowEdge a).2)) ∧
    (Nonempty (AuthPorts ((OwnBase.lift spec).baseProjection.arrowEdge a).2) →
     Nonempty (AuthPorts ((OwnBase.lift spec).baseProjection.arrowEdge a).1)) :=
  ⟨OwnBaseOp.edge_conservesLinear a.1, OwnBaseOp.edge_noAuthMint a.1⟩

/- ## 3. 旁路张量、端口同构套件（Mathlib `Equiv`）与合法生成链 `OwnValidChain` -/

/-- 1 层单点虚箭头的左侧旁路张量（Tambara / Lens 透传上下文 `ctx`）。 -/
def ownFramePro (ctx : Boundary.{0, 0} QuadColor) :
    Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Proarrow.{0, 0} OwnBaseTree OwnBaseTree
  | .mk K het =>
      .mk K (fun k => .base (parallelBoundary ctx (het k).edge.1, parallelBoundary ctx (het k).edge.2))

/-- 端口重索引虚箭头。 -/
def ownReindexPro (b₁ b₂ : Boundary.{0, 0} QuadColor) : Proarrow.{0, 0} OwnBaseTree OwnBaseTree :=
  .mk PUnit (fun _ => .base (b₁, b₂))

/-- 保持端口颜色的边界同构证书（零 Mathlib 依赖，复用 `LojitaCtx.Oracle.Bij`）。 -/
structure OwnPortIso (b₁ b₂ : Boundary.{0, 0} QuadColor) where
  bij   : Bij b₁.1 b₂.1
  ports : ∀ i, b₁.2 i = b₂.2 (bij i)

def OwnPortIso.refl (b : Boundary.{0, 0} QuadColor) : OwnPortIso b b where
  bij   := Bij.refl b.1
  ports := fun _ => rfl

def OwnPortIso.symm {b₁ b₂ : Boundary.{0, 0} QuadColor} (iso : OwnPortIso b₁ b₂) : OwnPortIso b₂ b₁ where
  bij   := iso.bij.symm
  ports := fun j =>
    ((congrArg b₂.2 (iso.bij.apply_symm_apply j)).symm).trans (iso.ports (iso.bij.symm j)).symm

def OwnPortIso.trans {b₁ b₂ b₃ : Boundary.{0, 0} QuadColor}
    (iso₁ : OwnPortIso b₁ b₂) (iso₂ : OwnPortIso b₂ b₃) : OwnPortIso b₁ b₃ where
  bij   := iso₁.bij.trans iso₂.bij
  ports := fun i => (iso₁.ports i).trans (iso₂.ports (iso₁.bij i))

def OwnPortIso.parCongr {b₁ b₁' b₂ b₂' : Boundary.{0, 0} QuadColor}
    (iso₁ : OwnPortIso b₁ b₁') (iso₂ : OwnPortIso b₂ b₂') :
    OwnPortIso (parallelBoundary b₁ b₂) (parallelBoundary b₁' b₂') where
  bij   := Bij.sumCongr iso₁.bij iso₂.bij
  ports
    | .inl i => iso₁.ports i
    | .inr j => iso₂.ports j

def OwnPortIso.pairToPar (x y : QuadColor) :
    OwnPortIso (Boundary.pair x y) (parallelBoundary (Boundary.unit x) (Boundary.unit y)) where
  bij :=
    { toFun     := fun | ⟨false⟩ => .inl .unit | ⟨true⟩ => .inr .unit
      invFun    := fun | .inl _  => ⟨false⟩    | .inr _ => ⟨true⟩
      left_inv  := fun | ⟨false⟩ => rfl        | ⟨true⟩ => rfl
      right_inv := fun | .inl _  => rfl        | .inr _ => rfl }
  ports := fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl

def OwnPortIso.parUnitRight (b : Boundary.{0, 0} QuadColor) :
    OwnPortIso (parallelBoundary b Boundary.empty) b where
  bij :=
    { toFun     := fun | .inl i => i | .inr e => PEmpty.elim e
      invFun    := Sum.inl
      left_inv  := fun | .inl _ => rfl | .inr e => PEmpty.elim e
      right_inv := fun _ => rfl }
  ports := fun | .inl _ => rfl | .inr e => PEmpty.elim e

def OwnPortIso.parUnitLeft (b : Boundary.{0, 0} QuadColor) :
    OwnPortIso (parallelBoundary Boundary.empty b) b where
  bij :=
    { toFun     := fun | .inl e => PEmpty.elim e | .inr j => j
      invFun    := Sum.inr
      left_inv  := fun | .inl e => PEmpty.elim e | .inr _ => rfl
      right_inv := fun _ => rfl }
  ports := fun | .inl e => PEmpty.elim e | .inr _ => rfl

def OwnPortIso.parSwap (b₁ b₂ : Boundary.{0, 0} QuadColor) :
    OwnPortIso (parallelBoundary b₁ b₂) (parallelBoundary b₂ b₁) where
  bij :=
    { toFun     := fun | .inl i => .inr i | .inr j => .inl j
      invFun    := fun | .inl j => .inr j | .inr i => .inl i
      left_inv  := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  ports := fun | .inl _ => rfl | .inr _ => rfl

def OwnPortIso.parAssoc (b₁ b₂ b₃ : Boundary.{0, 0} QuadColor) :
    OwnPortIso (parallelBoundary (parallelBoundary b₁ b₂) b₃)
               (parallelBoundary b₁ (parallelBoundary b₂ b₃)) where
  bij :=
    { toFun     := fun | .inl (.inl i) => .inl i | .inl (.inr j) => .inr (.inl j) | .inr k => .inr (.inr k)
      invFun    := fun | .inl i => .inl (.inl i) | .inr (.inl j) => .inl (.inr j) | .inr (.inr k) => .inr k
      left_inv  := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
  ports := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

/-- 由 `OwnBase` 原语、恒等、端口同构与旁路张量合法生成的单步虚箭头。 -/
inductive OwnValidStep : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Prop where
  | base    : OwnValidStep ownBasePro
  | id      : OwnValidStep (companion (ColorMap.id OwnBaseTree))
  | reindex {b₁ b₂ : Boundary.{0, 0} QuadColor} (iso : OwnPortIso b₁ b₂) :
      OwnValidStep (ownReindexPro b₁ b₂)
  | frame   (ctx : Boundary.{0, 0} QuadColor) {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree} :
      OwnValidStep P → OwnValidStep (ownFramePro ctx P)

/-- 仅由 `OwnValidStep` 串联而成的合法 `ProChain`。 -/
inductive OwnValidChain : ProChain.{0, 0} OwnBaseTree OwnBaseTree → Prop where
  | nil  : OwnValidChain (.nil OwnBaseTree)
  | cons {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
         {rest : ProChain.{0, 0} OwnBaseTree OwnBaseTree} :
         OwnValidStep P → OwnValidChain rest → OwnValidChain (.cons P rest)

theorem OwnValidChain.single {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree} (h : OwnValidStep P) :
    OwnValidChain (.single P) :=
  .cons h .nil

/- ## 4. 虚装备抽象解释可靠性（`VirtualCell`）与两重不变量 -/

/-- 保色抽象映射 1：四色端口 → 2 色线性域（`res/ctrl ↦ true`，`dat/sharedSrv ↦ false`）。 -/
def projLinear : ColorMap.{0, 0} OwnBaseTree BoolTree :=
  .color isLinear (fun p => .point p (isLinear p))

/-- 保色抽象映射 2：四色端口 → 2 色权限域（`res/ctrl/sharedSrv ↦ true`，`dat ↦ false`）。 -/
def projAuth : ColorMap.{0, 0} OwnBaseTree BoolTree :=
  .color hasAuthority (fun p => .point p (hasAuthority p))

def ProConservesLinear : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Prop
  | .mk _ het => ∀ k, ArrowConservesLinear (het k)

def ProNoAuthMint : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Prop
  | .mk _ het => ∀ k, ArrowNoAuthMint (het k)

def OwnProIsBase : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Prop
  | .mk _ het => ∀ k, (het k).isLifted = false

/-- 抽象线性域上仅保留守恒线性所有权箭头的规约虚箭头。 -/
def linearConservingImage : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowConservesLinear (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map isLinear isLinear (het k).edge))

/-- 抽象权限域上仅保留不可凭空铸造权限箭头的规约虚箭头。 -/
def authMonotoneImage : Proarrow.{0, 0} OwnBaseTree OwnBaseTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowNoAuthMint (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map hasAuthority hasAuthority (het k).edge))

private theorem nonempty_lin_parallel {b₁ b₂ : Boundary.{0, 0} QuadColor} :
    Nonempty (LinPorts (parallelBoundary b₁ b₂)) ↔
      Nonempty (LinPorts b₁) ∨ Nonempty (LinPorts b₂) := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    cases x with
    | inl i => exact .inl ⟨⟨i, hx⟩⟩
    | inr j => exact .inr ⟨⟨j, hx⟩⟩
  · rintro (⟨⟨i, hi⟩⟩ | ⟨⟨j, hj⟩⟩)
    · exact ⟨⟨.inl i, hi⟩⟩
    · exact ⟨⟨.inr j, hj⟩⟩

private theorem nonempty_auth_parallel {b₁ b₂ : Boundary.{0, 0} QuadColor} :
    Nonempty (AuthPorts (parallelBoundary b₁ b₂)) ↔
      Nonempty (AuthPorts b₁) ∨ Nonempty (AuthPorts b₂) := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    cases x with
    | inl i => exact .inl ⟨⟨i, hx⟩⟩
    | inr j => exact .inr ⟨⟨j, hx⟩⟩
  · rintro (⟨⟨i, hi⟩⟩ | ⟨⟨j, hj⟩⟩)
    · exact ⟨⟨.inl i, hi⟩⟩
    · exact ⟨⟨.inr j, hj⟩⟩

private theorem ownValidStep_conservesLinear {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h : OwnValidStep P) : ProConservesLinear P := by
  induction h with
  | base => intro op; exact op.edge_conservesLinear
  | id => intro _; exact Iff.rfl
  | @reindex b₁ b₂ iso =>
    intro _
    constructor
    · rintro ⟨⟨i, hi⟩⟩
      exact ⟨⟨iso.bij i, (congrArg isLinear (iso.ports i)).symm.trans hi⟩⟩
    · rintro ⟨⟨j, hj⟩⟩
      have hEq := iso.ports (iso.bij.symm j)
      have hBack := congrArg (fun x => isLinear (b₂.2 x)) (iso.bij.apply_symm_apply j)
      exact ⟨⟨iso.bij.symm j, (congrArg isLinear hEq).trans (hBack.trans hj)⟩⟩
  | @frame ctx Q _ ih =>
    cases Q with
    | mk _ het =>
      intro k
      let e1 : Boundary.{0, 0} QuadColor := (het k).edge.1
      let e2 : Boundary.{0, 0} QuadColor := (het k).edge.2
      exact (nonempty_lin_parallel (b₁ := ctx) (b₂ := e1)).trans
        ((or_congr_right (ih k)).trans (nonempty_lin_parallel (b₁ := ctx) (b₂ := e2)).symm)

private theorem ownValidStep_noAuthMint {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h : OwnValidStep P) : ProNoAuthMint P := by
  induction h with
  | base => intro op; exact op.edge_noAuthMint
  | id => intro _ hx; exact hx
  | @reindex b₁ b₂ iso =>
    intro _
    rintro ⟨⟨j, hj⟩⟩
    have hEq := iso.ports (iso.bij.symm j)
    have hBack := congrArg (fun x => hasAuthority (b₂.2 x)) (iso.bij.apply_symm_apply j)
    exact ⟨⟨iso.bij.symm j, (congrArg hasAuthority hEq).trans (hBack.trans hj)⟩⟩
  | @frame ctx Q _ ih =>
    cases Q with
    | mk _ het =>
      intro k hOut
      let e1 : Boundary.{0, 0} QuadColor := (het k).edge.1
      let e2 : Boundary.{0, 0} QuadColor := (het k).edge.2
      have hOr := (nonempty_auth_parallel (b₁ := ctx) (b₂ := e2)).mp hOut
      apply (nonempty_auth_parallel (b₁ := ctx) (b₂ := e1)).mpr
      rcases hOr with hCtx | hQ
      · exact .inl hCtx
      · exact .inr (ih k hQ)

private theorem composeArrow_conservesLinear
    (a₁ a₂ : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (comp : Composable a₁ a₂)
    (h₁ : ArrowConservesLinear a₁) (h₂ : ArrowConservesLinear a₂) :
    ArrowConservesLinear (composeArrow a₁ a₂ comp) := by
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid h₁ h₂
      cases hMid
      exact h₁.trans h₂
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted _ _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      dsimp only [ArrowConservesLinear, composeArrow, PolyArrow.edge] at hMid h₁ h₂ ⊢
      rw [hMid] at h₁
      exact h₁.trans h₂

private theorem composeArrow_noAuthMint
    (a₁ a₂ : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (comp : Composable a₁ a₂)
    (h₁ : ArrowNoAuthMint a₁) (h₂ : ArrowNoAuthMint a₂) :
    ArrowNoAuthMint (composeArrow a₁ a₂ comp) := by
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid h₁ h₂
      cases hMid
      exact fun hOut => h₁ (h₂ hOut)
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted _ _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      dsimp only [ArrowNoAuthMint, composeArrow, PolyArrow.edge] at hMid h₁ h₂ ⊢
      rw [hMid] at h₁
      exact fun hOut => h₁ (h₂ hOut)

private theorem vcompProf_conservesLinear {P₁ P₂ : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h₁ : ProConservesLinear P₁) (h₂ : ProConservesLinear P₂) :
    ProConservesLinear (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk _ het₁ =>
    cases P₂ with
    | mk _ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact composeArrow_conservesLinear (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem vcompProf_noAuthMint {P₁ P₂ : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h₁ : ProNoAuthMint P₁) (h₂ : ProNoAuthMint P₂) :
    ProNoAuthMint (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk _ het₁ =>
    cases P₂ with
    | mk _ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact composeArrow_noAuthMint (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem evalAux_conservesLinear {rest : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hRest : OwnValidChain rest) :
    ∀ {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree},
      ProConservesLinear P → ProConservesLinear (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_conservesLinear hP (ih (ownValidStep_conservesLinear hQ))

private theorem evalAux_noAuthMint {rest : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hRest : OwnValidChain rest) :
    ∀ {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree},
      ProNoAuthMint P → ProNoAuthMint (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_noAuthMint hP (ih (ownValidStep_noAuthMint hQ))

/-- **基本守恒定理 1（线性所有权存在性严格守恒）**。 -/
theorem ownValidChain_conservesLinear {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) : ProConservesLinear (evalChain ch) := by
  cases hCh with
  | nil => intro _; exact Iff.rfl
  | cons hP hRest => exact evalAux_conservesLinear hRest (ownValidStep_conservesLinear hP)

/-- **基本守恒定理 2（不可从纯 `.dat` 凭空铸造权限或未挂载服务）**。 -/
theorem ownValidChain_noAuthMint {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) : ProNoAuthMint (evalChain ch) := by
  cases hCh with
  | nil => intro _ hx; exact hx
  | cons hP hRest => exact evalAux_noAuthMint hRest (ownValidStep_noAuthMint hP)

private theorem ownValidStep_isBase {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h : OwnValidStep P) : OwnProIsBase P := by
  induction h with
  | base => intro _; rfl
  | id => intro _; rfl
  | reindex _ => intro _; rfl
  | @frame _ Q _ _ => cases Q with | mk _ _ => intro _; rfl

private theorem composeArrow_isBase
    (a₁ a₂ : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (comp : Composable a₁ a₂)
    (h₁ : a₁.isLifted = false) (h₂ : a₂.isLifted = false) :
    (composeArrow a₁ a₂ comp).isLifted = false := by
  cases a₁ with
  | base _ =>
    cases a₂ with
    | base _ => rfl
    | lifted _ _ => exact Bool.noConfusion h₂
  | lifted _ _ => exact Bool.noConfusion h₁

private theorem vcompProf_isBase {P₁ P₂ : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (h₁ : OwnProIsBase P₁) (h₂ : OwnProIsBase P₂) :
    OwnProIsBase (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk _ het₁ =>
    cases P₂ with
    | mk _ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact composeArrow_isBase (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem evalAux_isBase {rest : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hRest : OwnValidChain rest) :
    ∀ {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree},
      OwnProIsBase P → OwnProIsBase (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_isBase hP (ih (ownValidStep_isBase hQ))

private theorem ownValidChain_isBase {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) : OwnProIsBase (evalChain ch) := by
  cases hCh with
  | nil => intro _; rfl
  | cons hP hRest => exact evalAux_isBase hRest (ownValidStep_isBase hP)

private def arrowBaseMapLinear (a : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (h : a.isLifted = false) :
    PolyArrowMap projLinear.sub projLinear.sub a
      (.base (Hyperedge.map isLinear isLinear a.edge)) := by
  cases a with
  | base edge => exact .base projLinear.sub projLinear.sub edge
  | lifted _ _ => exact Bool.noConfusion h

private def arrowBaseMapAuth (a : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (h : a.isLifted = false) :
    PolyArrowMap projAuth.sub projAuth.sub a
      (.base (Hyperedge.map hasAuthority hasAuthority a.edge)) := by
  cases a with
  | base edge => exact .base projAuth.sub projAuth.sub edge
  | lifted _ _ => exact Bool.noConfusion h

private def pro_linear_sound (P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree)
    (hCons : ProConservesLinear P) (hBase : OwnProIsBase P) :
    PolyProfunctorMap projLinear.sub projLinear.sub P (linearConservingImage P) := by
  cases P with
  | mk K het =>
    exact .mk (fun k => ⟨k, hCons k⟩) (fun k => arrowBaseMapLinear (het k) (hBase k))

private def pro_auth_sound (P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree)
    (hAuth : ProNoAuthMint P) (hBase : OwnProIsBase P) :
    PolyProfunctorMap projAuth.sub projAuth.sub P (authMonotoneImage P) := by
  cases P with
  | mk K het =>
    exact .mk (fun k => ⟨k, hAuth k⟩) (fun k => arrowBaseMapAuth (het k) (hBase k))

/-- **虚装备抽象解释可靠性 1（`VirtualCell`）**：任意合法调度链沿 `projLinear` 落入 `linearConservingImage`。 -/
def validChain_linear_sound {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) :
    VirtualCell projLinear projLinear ch (linearConservingImage (evalChain ch)) :=
  pro_linear_sound (evalChain ch) (ownValidChain_conservesLinear hCh) (ownValidChain_isBase hCh)

/-- **虚装备抽象解释可靠性 2（`VirtualCell`）**：任意合法调度链沿 `projAuth` 落入 `authMonotoneImage`。 -/
def validChain_auth_sound {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) :
    VirtualCell projAuth projAuth ch (authMonotoneImage (evalChain ch)) :=
  pro_auth_sound (evalChain ch) (ownValidChain_noAuthMint hCh) (ownValidChain_isBase hCh)

/- ## 5. Dialectica 负向反驳门禁（`: False`，全部经由 `VirtualCell` 抽象解释导出） -/

/-- 判定虚箭头 `P` 包含一条实现指定超边 `(src, tgt)` 的具体成员箭头。 -/
def RealizesEdge (P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree)
    (src tgt : Boundary.{0, 0} QuadColor) : Prop :=
  match P with
  | .mk K het => ∃ k : K, (het k).edge = (src, tgt)

private theorem linPorts_nonempty_of_bool_eq {b₁ b₂ : Boundary.{0, 0} QuadColor}
    (h : Boundary.map isLinear b₁ = Boundary.map isLinear b₂) :
    Nonempty (LinPorts b₁) ↔ Nonempty (LinPorts b₂) := by
  cases b₁ with | mk I₁ f₁ =>
  cases b₂ with | mk I₂ f₂ =>
  dsimp only [Boundary.map] at h
  injection h with hI hf
  subst hI
  have hf' : (fun i => isLinear (f₁ i)) = (fun i => isLinear (f₂ i)) := eq_of_heq hf
  constructor <;> rintro ⟨⟨i, hi⟩⟩
  · exact ⟨⟨i, (congrFun hf' i).symm.trans hi⟩⟩
  · exact ⟨⟨i, (congrFun hf' i).trans hi⟩⟩

private theorem authPorts_nonempty_of_bool_eq {b₁ b₂ : Boundary.{0, 0} QuadColor}
    (h : Boundary.map hasAuthority b₁ = Boundary.map hasAuthority b₂) :
    Nonempty (AuthPorts b₁) ↔ Nonempty (AuthPorts b₂) := by
  cases b₁ with | mk I₁ f₁ =>
  cases b₂ with | mk I₂ f₂ =>
  dsimp only [Boundary.map] at h
  injection h with hI hf
  subst hI
  have hf' : (fun i => hasAuthority (f₁ i)) = (fun i => hasAuthority (f₂ i)) := eq_of_heq hf
  constructor <;> rintro ⟨⟨i, hi⟩⟩
  · exact ⟨⟨i, (congrFun hf' i).symm.trans hi⟩⟩
  · exact ⟨⟨i, (congrFun hf' i).trans hi⟩⟩

private theorem lin_iff_of_cell {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (cell : PolyProfunctorMap projLinear.sub projLinear.sub P (linearConservingImage P))
    {src tgt : Boundary.{0, 0} QuadColor}
    (hReal : RealizesEdge P src tgt) :
    Nonempty (LinPorts src) ↔ Nonempty (LinPorts tgt) := by
  cases P with
  | mk K het =>
    rcases hReal with ⟨k, hk⟩
    cases cell with
    | mk mapIdx mapArr =>
      have hEdge := (mapArr k).edge_eq
      rcases hm : mapIdx k with ⟨k', hCons⟩
      rw [hm] at hEdge
      have hEdge' : Hyperedge.map isLinear isLinear (het k).edge =
                    Hyperedge.map isLinear isLinear (het k').edge := hEdge
      rw [hk] at hEdge'
      have hIn : Boundary.map isLinear src = Boundary.map isLinear (het k').edge.1 := congrArg Prod.fst hEdge'
      have hOut : Boundary.map isLinear tgt = Boundary.map isLinear (het k').edge.2 := congrArg Prod.snd hEdge'
      exact ((linPorts_nonempty_of_bool_eq hIn).trans hCons).trans
        (linPorts_nonempty_of_bool_eq hOut).symm

private theorem auth_mono_of_cell {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    (cell : PolyProfunctorMap projAuth.sub projAuth.sub P (authMonotoneImage P))
    {src tgt : Boundary.{0, 0} QuadColor}
    (hReal : RealizesEdge P src tgt) :
    Nonempty (AuthPorts tgt) → Nonempty (AuthPorts src) := by
  cases P with
  | mk K het =>
    rcases hReal with ⟨k, hk⟩
    cases cell with
    | mk mapIdx mapArr =>
      have hEdge := (mapArr k).edge_eq
      rcases hm : mapIdx k with ⟨k', hAuth⟩
      rw [hm] at hEdge
      have hEdge' : Hyperedge.map hasAuthority hasAuthority (het k).edge =
                    Hyperedge.map hasAuthority hasAuthority (het k').edge := hEdge
      rw [hk] at hEdge'
      have hIn : Boundary.map hasAuthority src = Boundary.map hasAuthority (het k').edge.1 := congrArg Prod.fst hEdge'
      have hOut : Boundary.map hasAuthority tgt = Boundary.map hasAuthority (het k').edge.2 := congrArg Prod.snd hEdge'
      intro hTgt
      exact (authPorts_nonempty_of_bool_eq hIn).mpr (hAuth ((authPorts_nonempty_of_bool_eq hOut).mp hTgt))

private theorem lin_iff_of_realizes {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) {src tgt : Boundary.{0, 0} QuadColor}
    (hReal : RealizesEdge (evalChain ch) src tgt) :
    Nonempty (LinPorts src) ↔ Nonempty (LinPorts tgt) :=
  lin_iff_of_cell (validChain_linear_sound hCh) hReal

private theorem auth_mono_of_realizes {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) {src tgt : Boundary.{0, 0} QuadColor}
    (hReal : RealizesEdge (evalChain ch) src tgt) :
    Nonempty (AuthPorts tgt) → Nonempty (AuthPorts src) :=
  auth_mono_of_cell (validChain_auth_sound hCh) hReal

/-- **反仿射不泄露主定理（`no_linear_leakage`）**：
    任何合法调度链都不能消费含 `.res` 或 `.ctrl` 的输入边界，并产生纯指数输出边界。 -/
theorem no_linear_leakage {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) {src tgt : Boundary.{0, 0} QuadColor}
    (hLinIn : Nonempty (LinPorts src)) (hExpOut : AllExponential tgt)
    (hReal : RealizesEdge (evalChain ch) src tgt) : False := by
  rcases (lin_iff_of_realizes hCh hReal).mp hLinIn with ⟨⟨j, hj⟩⟩
  have hFalse := hExpOut j
  rw [hj] at hFalse
  cases hFalse

/-- **调用方无所有权主定理（`caller_cannot_mint_linear`）**：
    仅持有指数端口（`.sharedSrv` / `.dat`）的客户端，绝不可能合成或剥离出任何 `.res` / `.ctrl`。 -/
theorem caller_cannot_mint_linear {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) {src tgt : Boundary.{0, 0} QuadColor}
    (hExpIn : AllExponential src) (hLinOut : Nonempty (LinPorts tgt))
    (hReal : RealizesEdge (evalChain ch) src tgt) : False := by
  rcases (lin_iff_of_realizes hCh hReal).mpr hLinOut with ⟨⟨i, hi⟩⟩
  have hFalse := hExpIn i
  rw [hi] at hFalse
  cases hFalse

/-- **无未挂载服务凭空调用定理（`cannot_forge_unmounted_service`）**：
    在仅含纯数据 `.dat` 的上下文中（既未在 `Ψ` 中挂载 `.sharedSrv`，也无 `.res`/`.ctrl`），
    任何合法调度链都无法构造出包含 `.sharedSrv` 的输出边界。 -/
theorem cannot_forge_unmounted_service {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) {src tgt : Boundary.{0, 0} QuadColor}
    (hDatIn : AllPureDat src) (hAuthOut : Nonempty (AuthPorts tgt))
    (hReal : RealizesEdge (evalChain ch) src tgt) : False := by
  rcases auth_mono_of_realizes hCh hReal hAuthOut with ⟨⟨i, hi⟩⟩
  have hFalse := hDatIn i
  rw [hi] at hFalse
  cases hFalse

/-- **负向门禁 1**：静默丢弃活跃 `.ctrl` 句柄（`(.ctrl) → ()`）不可实现。 -/
theorem gate_cannot_drop_ctrl {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) :
    RealizesEdge (evalChain ch) (Boundary.unit .ctrl) Boundary.empty → False :=
  no_linear_leakage hCh ⟨⟨PUnit.unit, rfl⟩⟩ (fun i => PEmpty.elim i)

/-- **负向门禁 2**：客户端仅凭 `(.sharedSrv, .dat)` 关停服务夺取 `.res` 不可实现。 -/
theorem gate_caller_cannot_stop {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) :
    RealizesEdge (evalChain ch) (Boundary.pair .sharedSrv .dat) (Boundary.unit .res) → False :=
  caller_cannot_mint_linear hCh (fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl) ⟨⟨PUnit.unit, rfl⟩⟩

/-- **负向门禁 3**：纯 `.dat` 上下文凭空调用或伪造未挂载服务 `.sharedSrv` 不可实现。 -/
theorem gate_cannot_forge_unmounted_service {ch : ProChain.{0, 0} OwnBaseTree OwnBaseTree}
    (hCh : OwnValidChain ch) :
    RealizesEdge (evalChain ch) (Boundary.unit .dat) (Boundary.pair .sharedSrv .dat) → False :=
  cannot_forge_unmounted_service hCh (fun _ => rfl) ⟨⟨⟨false⟩, rfl⟩⟩

/- ## 6. 正向可达 `ProChain` 切消见证 -/

private theorem realizes_base_step (op : OwnBaseOp) :
    RealizesEdge ownBasePro op.edge.1 op.edge.2 :=
  ⟨op, rfl⟩

private theorem realizes_reindex {b₁ b₂ : Boundary.{0, 0} QuadColor} :
    RealizesEdge (ownReindexPro b₁ b₂) b₁ b₂ :=
  ⟨PUnit.unit, rfl⟩

private theorem realizes_frame (ctx : Boundary.{0, 0} QuadColor)
    {P : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    {src tgt : Boundary.{0, 0} QuadColor}
    (h : RealizesEdge P src tgt) :
    RealizesEdge (ownFramePro ctx P) (parallelBoundary ctx src) (parallelBoundary ctx tgt) := by
  cases P with
  | mk K het =>
    rcases h with ⟨k, hk⟩
    exact ⟨k, Prod.ext
      (congrArg (parallelBoundary ctx) (congrArg Prod.fst hk))
      (congrArg (parallelBoundary ctx) (congrArg Prod.snd hk))⟩

private theorem composeArrow_edge_of_base
    (a₁ a₂ : PolyArrow OwnBaseTree.subColor OwnBaseTree.subColor)
    (s m t : Boundary.{0, 0} OwnBaseTree.Obj)
    (h₁ : a₁ = .base (s, m)) (h₂ : a₂ = .base (m, t))
    (c : Composable a₁ a₂) :
    (composeArrow a₁ a₂ c).edge = (s, t) := by
  subst h₁; subst h₂; rfl

private theorem realizes_vcomp {P₁ P₂ : Proarrow.{0, 0} OwnBaseTree OwnBaseTree}
    {b₁ b₂ b₃ : Boundary.{0, 0} QuadColor}
    (hB₁ : OwnProIsBase P₁) (hB₂ : OwnProIsBase P₂)
    (h₁ : RealizesEdge P₁ b₁ b₂) (h₂ : RealizesEdge P₂ b₂ b₃) :
    RealizesEdge (vcompProf P₁ P₂) b₁ b₃ := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      rcases h₁ with ⟨k₁, hk₁⟩
      rcases h₂ with ⟨k₂, hk₂⟩
      have hb₁ : (het₁ k₁).isLifted = false := hB₁ k₁
      have hb₂ : (het₂ k₂).isLifted = false := hB₂ k₂
      cases ha₁ : het₁ k₁ with
      | lifted _ _ => rw [ha₁] at hb₁; exact Bool.noConfusion hb₁
      | base e₁ =>
        cases ha₂ : het₂ k₂ with
        | lifted _ _ => rw [ha₂] at hb₂; exact Bool.noConfusion hb₂
        | base e₂ =>
          cases e₁ with | mk s₁ m₁ =>
          cases e₂ with | mk m₂ t₂ =>
          rw [ha₁] at hk₁; rw [ha₂] at hk₂
          dsimp only [PolyArrow.edge] at hk₁ hk₂
          have hS : s₁ = b₁ := congrArg Prod.fst hk₁
          have hM₁ : m₁ = b₂ := congrArg Prod.snd hk₁
          have hM₂ : m₂ = b₂ := congrArg Prod.fst hk₂
          have hT : t₂ = b₃ := congrArg Prod.snd hk₂
          subst hS; subst hM₁; subst hM₂; subst hT
          have comp : Composable (het₁ k₁) (het₂ k₂) := by
            rw [ha₁, ha₂]
            exact ⟨⟨⟨rfl, rfl⟩⟩⟩
          exact ⟨⟨k₁, k₂, comp⟩, composeArrow_edge_of_base (het₁ k₁) (het₂ k₂) s₁ m₂ t₂ ha₁ ha₂ comp⟩

/-- **正向见证 1（有限 Worker 抢占回收链 `workerPreemptChain`）**：
    `.res → spawnWorker → .ctrl → abortWorker → .res`。 -/
def workerPreemptChain : ProChain.{0, 0} OwnBaseTree OwnBaseTree :=
  .cons ownBasePro (.single ownBasePro)

theorem workerPreemptChain_valid : OwnValidChain workerPreemptChain :=
  .cons .base (.single .base)

theorem workerPreemptChain_realizes :
    RealizesEdge (evalChain workerPreemptChain) (Boundary.unit .res) (Boundary.unit .res) :=
  realizes_vcomp (ownValidStep_isBase .base) (ownValidStep_isBase .base)
    (realizes_base_step .spawnWorker) (realizes_base_step .abortWorker)

private def isoDatCS_to_CtrlSD :
    OwnPortIso
      (parallelBoundary (Boundary.unit .dat) (Boundary.pair .ctrl .sharedSrv))
      (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .sharedSrv .dat)) :=
  (OwnPortIso.parCongr (OwnPortIso.refl _) (OwnPortIso.pairToPar .ctrl .sharedSrv))
  |>.trans (OwnPortIso.parAssoc _ _ _).symm
  |>.trans (OwnPortIso.parCongr (OwnPortIso.parSwap _ _) (OwnPortIso.refl _))
  |>.trans (OwnPortIso.parAssoc _ _ _)
  |>.trans (OwnPortIso.parCongr (OwnPortIso.refl _) (OwnPortIso.parSwap _ _))
  |>.trans (OwnPortIso.parCongr (OwnPortIso.refl _) (OwnPortIso.pairToPar .sharedSrv .dat).symm)

private def isoCtrlSD_to_CtrlDatS :
    OwnPortIso
      (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .sharedSrv .dat))
      (parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) (Boundary.unit .sharedSrv)) :=
  (OwnPortIso.parCongr (OwnPortIso.refl _) (OwnPortIso.pairToPar .sharedSrv .dat))
  |>.trans (OwnPortIso.parCongr (OwnPortIso.refl _) (OwnPortIso.parSwap _ _))
  |>.trans (OwnPortIso.parAssoc _ _ _).symm

private def isoCtrlDatE_to_DatCtrl :
    OwnPortIso
      (parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) Boundary.empty)
      (parallelBoundary (Boundary.unit .dat) (Boundary.unit .ctrl)) :=
  (OwnPortIso.parUnitRight _).trans (OwnPortIso.parSwap _ _)

/-- **正向见证 2（局部循环自态射 `Server` 全生命周期链 `localServerLifecycleChain`）**：
    挂载 `.res`（`mountServer` → `(.ctrl, .sharedSrv)`），客户端调用 `.sharedSrv`（`callShared`），
    断连释放 `.sharedSrv`（`dropShared`），终结收回 `.res`（`unmountServer`），
    经 `evalChain` 干净切消为 `(.res, .dat) → (.res, .dat)`！ -/
def localServerLifecycleChain : ProChain.{0, 0} OwnBaseTree OwnBaseTree :=
  let bDatRes    := parallelBoundary (Boundary.unit .dat) (Boundary.unit .res)
  let bDatCS     := parallelBoundary (Boundary.unit .dat) (Boundary.pair .ctrl .sharedSrv)
  let bCtrlSD    := parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .sharedSrv .dat)
  let bCtrlDatS  := parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) (Boundary.unit .sharedSrv)
  let bCtrlDatE  := parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) Boundary.empty
  let bDatCtrl   := parallelBoundary (Boundary.unit .dat) (Boundary.unit .ctrl)
  .cons (ownReindexPro (Boundary.pair .res .dat) bDatRes)
    (.cons (ownFramePro (Boundary.unit .dat) ownBasePro)
      (.cons (ownReindexPro bDatCS bCtrlSD)
        (.cons (ownFramePro (Boundary.unit .ctrl) ownBasePro)
          (.cons (ownReindexPro bCtrlSD bCtrlDatS)
            (.cons (ownFramePro (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) ownBasePro)
              (.cons (ownReindexPro bCtrlDatE bDatCtrl)
                (.cons (ownFramePro (Boundary.unit .dat) ownBasePro)
                  (.single (ownReindexPro bDatRes (Boundary.pair .res .dat))))))))))

theorem localServerLifecycleChain_valid : OwnValidChain localServerLifecycleChain := by
  unfold localServerLifecycleChain
  exact
    .cons (.reindex ((OwnPortIso.pairToPar .res .dat).trans (OwnPortIso.parSwap _ _)))
      (.cons (.frame _ .base)
        (.cons (.reindex isoDatCS_to_CtrlSD)
          (.cons (.frame _ .base)
            (.cons (.reindex isoCtrlSD_to_CtrlDatS)
              (.cons (.frame _ .base)
                (.cons (.reindex isoCtrlDatE_to_DatCtrl)
                  (.cons (.frame _ .base)
                    (.single (.reindex ((OwnPortIso.parSwap _ _).trans (OwnPortIso.pairToPar .res .dat).symm))))))))))

theorem localServerLifecycleChain_realizes :
    RealizesEdge (evalChain localServerLifecycleChain)
      (Boundary.pair .res .dat) (Boundary.pair .res .dat) := by
  unfold localServerLifecycleChain
  have h1 := realizes_reindex (b₁ := Boundary.pair .res .dat)
               (b₂ := parallelBoundary (Boundary.unit .dat) (Boundary.unit .res))
  have h2 := realizes_frame (Boundary.unit .dat) (realizes_base_step .mountServer)
  have h3 := realizes_reindex (b₁ := parallelBoundary (Boundary.unit .dat) (Boundary.pair .ctrl .sharedSrv))
               (b₂ := parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .sharedSrv .dat))
  have h4 := realizes_frame (Boundary.unit .ctrl) (realizes_base_step .callShared)
  have h5 := realizes_reindex (b₁ := parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .sharedSrv .dat))
               (b₂ := parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) (Boundary.unit .sharedSrv))
  have h6 := realizes_frame (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat))
               (realizes_base_step .dropShared)
  have h7 := realizes_reindex (b₁ := parallelBoundary (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .dat)) Boundary.empty)
               (b₂ := parallelBoundary (Boundary.unit .dat) (Boundary.unit .ctrl))
  have h8 := realizes_frame (Boundary.unit .dat) (realizes_base_step .unmountServer)
  have h9 := realizes_reindex (b₁ := parallelBoundary (Boundary.unit .dat) (Boundary.unit .res))
               (b₂ := Boundary.pair .res .dat)
  have hbRe : ∀ a b, OwnProIsBase (ownReindexPro a b) := fun _ _ _ => rfl
  have hbFr : ∀ ctx, OwnProIsBase (ownFramePro ctx ownBasePro) := fun _ _ => rfl
  dsimp only [evalChain, evalChainAux]
  exact realizes_vcomp (hbRe _ _) (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
          (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
            (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
              (vcompProf_isBase (hbFr _) (hbRe _ _)))))))) h1 <|
        realizes_vcomp (hbFr _) (vcompProf_isBase (hbRe _ _)
          (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
            (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
              (vcompProf_isBase (hbFr _) (hbRe _ _))))))) h2 <|
        realizes_vcomp (hbRe _ _) (vcompProf_isBase (hbFr _)
          (vcompProf_isBase (hbRe _ _) (vcompProf_isBase (hbFr _)
            (vcompProf_isBase (hbRe _ _) (vcompProf_isBase (hbFr _) (hbRe _ _)))))) h3 <|
        realizes_vcomp (hbFr _) (vcompProf_isBase (hbRe _ _)
          (vcompProf_isBase (hbFr _) (vcompProf_isBase (hbRe _ _)
            (vcompProf_isBase (hbFr _) (hbRe _ _))))) h4 <|
        realizes_vcomp (hbRe _ _) (vcompProf_isBase (hbFr _)
          (vcompProf_isBase (hbRe _ _) (vcompProf_isBase (hbFr _) (hbRe _ _)))) h5 <|
        realizes_vcomp (hbFr _) (vcompProf_isBase (hbRe _ _)
          (vcompProf_isBase (hbFr _) (hbRe _ _))) h6 <|
        realizes_vcomp (hbRe _ _) (vcompProf_isBase (hbFr _) (hbRe _ _)) h7 <|
        realizes_vcomp (hbFr _) (hbRe _ _) h8 h9

end Ownership.Base
