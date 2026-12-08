import LojitaCtx.ColoredPolycategory

/-!
# 常驻交互服务底世界 `T0` 蓝图（`LojitaCtx.Oracle.Base`）

## 本文件用到的范畴式编程核心原语（来自 `LojitaCtx.ColoredPolycategory`）
- **核心层（`Core`）**：`Boundary`（索引多态端口族）、`Hyperedge`（`n → m` 多端口有向超边）、
  `ColorTree` / `ColorTree.mono`（颜色树骨架）、`PolyArrow` / `PolyProfunctor`（单点与跨块多箭头族）、
  `ColoredPolycategory` / `ColoredPolycategory.ofType`（唯一标准有色复范畴）、
  `LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`（保色升维与底空间投影）。
- **函子层（`Functor`）**：`ColorMap` / `ColorMap.id`（保色映射）、`PolyArrowMap` / `PolyArrowMap.edge_eq`、
  `PolyProfunctorMap`（虚箭头态射）、`Proarrow`（保色跨块虚箭头）。
- **虚装备层（`Equipment`）**：`companion`（函子正向嵌入为虚箭头）、`vcompProf` / `composeArrow`（虚箭头虚拟复合）、
  `ProChain` / `evalChain` / `evalChainAux`（多步虚箭头链及其切消求值）、
  `VirtualCell`（虚装备有向 2-胞腔 / 抽象解释精化见证）。

## 结构总览（零 Mathlib / 零 `Lean.*` 依赖，内置极简双射 `Bij`）
1. **四端口交互底世界 `ServiceBase`**（1 层纯单点 `ColoredPolycategory.ofType`）：
   - 底颜色 `ServicePort := { ctrl, srv, req, resp }`；
   - 原子多箭头 `ServiceOp`：`step : (srv, req) → (resp, srv)`（`2 → 2` 交互步）、
     `forkSrv : (srv) → (srv, srv)`（`1 → 2` 共享复制）、`dropSrv : (srv) → ()`（`1 → 0` 断连释放）；
   - 形式化证明任意 `ServiceBase.lift spec` 及其 `baseProjection` 自动继承 `NoCtrl`。
2. **Tambara 旁路、通用端口同构套件与合法生成链 `ValidChain`**：
   - `frameMonoPro` 在 1 层单点虚箭头左侧并置透传上下文 `ctx`（例如外部持有的 `.ctrl`）；
   - `PortIso` 提供可复用的端口重索引同构（`pairToPar`、`parUnitRight`、`parSwap`、`parAssoc` 等）；
   - `ValidStep` / `ValidChain` 严格刻画仅由 `ServiceBase`、恒等、端口同构与旁路生成的合法程序链。
3. **抽象解释可靠性（`VirtualCell`）与 Dialectica 正反门禁**：
   - 通过保色投影 `projCtrl : ColorMap ServiceTree BoolTree` 与目标虚箭头 `ctrlConservingImage`，
     证明任意 `ValidChain` 均诱导虚装备 2-胞腔 `validChain_sound : VirtualCell projCtrl projCtrl ch _`；
   - 负向反驳定理（`: False`，量化于真正的 `ValidChain`）：`client_cannot_stop`、`cannot_drop_ctrl`、`cannot_duplicate_ctrl`；
   - 正向可达链路（经 `evalChain` 干净切消）：`clientCallAndCloseChain`（`step ∘ dropSrv`）与
     `sharedClientsWithExternalCtrlChain`（外部 `.ctrl` 旁路 + 客户端 `forkSrv` / `dropSrv`）。
-/

namespace LojitaCtx.Oracle
open LojitaCtx.ColoredPolycategory

/-! ## 1. 底世界 `T0` 交互服务签名 `ServiceBase` 与 `lift` 继承 -/

/-- 常驻交互服务底世界 `T0` 的 4 类端口对象。 -/
inductive ServicePort where
  | ctrl  -- 生命周期控制权（反仿射严格线性，留于系统外部）
  | srv   -- 共享服务调用句柄（客户端可调用、复制、断连，绝无关停权）
  | req   -- 单次请求输入端口
  | resp  -- 单次应答输出端口
  deriving Repr, Inhabited

def ServicePort.ctorIdx : ServicePort → Nat
  | .ctrl => 0 | .srv => 1 | .req => 2 | .resp => 3
deriving instance DecidableEq, BEq for ServicePort

/-- 底世界 `T0` 的 3 条原子交互生成子（`.ctrl` 不参与任何内部操作）。 -/
inductive ServiceOp where
  | step    -- (srv, req) → (resp, srv)  [2 → 2 交互步]
  | forkSrv -- (srv)      → (srv, srv)   [1 → 2 共享/新建客户端句柄]
  | dropSrv -- (srv)      → ()           [1 → 0 关闭自身客户端句柄]
  deriving Repr, Inhabited

def ServiceOp.ctorIdx : ServiceOp → Nat
  | .step => 0 | .forkSrv => 1 | .dropSrv => 2
deriving instance DecidableEq, BEq for ServiceOp

/-- 原生多端口超边边界（零 `List`、零 `PortTuple`）。 -/
def ServiceOp.edge : ServiceOp → Hyperedge.{0, 0, 0} ServicePort ServicePort
  | .step    => (Boundary.pair .srv .req, Boundary.pair .resp .srv)
  | .forkSrv => (Boundary.unit .srv,      Boundary.pair .srv .srv)
  | .dropSrv => (Boundary.unit .srv,      Boundary.empty)

/-- 底世界颜色树与标准有色复范畴 `ServiceBase`（1 层纯单点特例）。 -/
abbrev ServiceTree : ColorTree.{0, 0} := ColorTree.mono ServicePort _root_.id

def ServiceBase : ColoredPolycategory.{0, 0} ServiceTree :=
  ColoredPolycategory.ofType ServicePort ServiceOp ServiceOp.edge

/-- 直接由 `ServiceBase` 抽出的虚装备端虚箭头 `Proarrow ServiceTree ServiceTree`。 -/
def serviceBasePro : Proarrow.{0, 0} ServiceTree ServiceTree :=
  .mk ServiceBase.ArrowIdx (fun a => .base (ServiceBase.arrowEdge a))

/-- 边界 `b` 上全部 `.ctrl` 控制权端口的子类型。 -/
abbrev CtrlPorts (b : Boundary.{0, 0} ServicePort) : Type :=
  { i : b.1 // b.2 i = .ctrl }

/-- 边界 `b` 不含任何 `.ctrl`（纯客户端可见边界）。 -/
def NoCtrl (b : Boundary.{0, 0} ServicePort) : Prop :=
  ∀ i : b.1, b.2 i ≠ .ctrl

theorem ServiceOp.edge_noCtrl (op : ServiceOp) :
    NoCtrl op.edge.1 ∧ NoCtrl op.edge.2 := by
  cases op <;> constructor <;> intro i
  · cases i with | up b => cases b <;> decide
  · cases i with | up b => cases b <;> decide
  · cases i; decide
  · cases i with | up b => cases b <;> decide
  · cases i; decide
  · exact PEmpty.elim i

/-- `ServiceBase` 任意底多箭头均不含 `.ctrl`。 -/
theorem ServiceBase.arrow_noCtrl (a : ServiceBase.ArrowIdx) :
    NoCtrl (ServiceBase.arrowEdge a).1 ∧ NoCtrl (ServiceBase.arrowEdge a).2 :=
  ServiceOp.edge_noCtrl a

/-- **提升继承定理**：对任意 `LiftSpec ServiceBase`，提升后的全空间每条多箭头自动继承 `NoCtrl`。 -/
theorem ServiceBase.lift_arrow_noCtrl (spec : LiftSpec.{0, 0} ServiceBase)
    (a : (ServiceBase.lift spec).ArrowIdx) :
    NoCtrl ((ServiceBase.lift spec).arrowEdge a).1 ∧ NoCtrl ((ServiceBase.lift spec).arrowEdge a).2 :=
  ServiceOp.edge_noCtrl a.1

/-- **底投影继承定理**：任意 `ServiceBase.lift spec` 经 `baseProjection` 投回底空间后仍满足 `NoCtrl`。 -/
theorem ServiceBase.lift_baseProjection_noCtrl (spec : LiftSpec.{0, 0} ServiceBase)
    (a : (ServiceBase.lift spec).baseProjection.ArrowIdx) :
    NoCtrl ((ServiceBase.lift spec).baseProjection.arrowEdge a).1 ∧
    NoCtrl ((ServiceBase.lift spec).baseProjection.arrowEdge a).2 :=
  ServiceOp.edge_noCtrl a.1

/-! ## 2. 旁路张量 `frameMonoPro`、通用端口同构套件 `PortIso` 与合法生成链 `ValidChain` -/

/-- 两个原生 `Boundary` 的并置（零 `List`）。 -/
def parallelBoundary {X : Type} (b₁ b₂ : Boundary.{0, 0} X) : Boundary.{0, 0} X :=
  ⟨b₁.1 ⊕ b₂.1, Sum.elim b₁.2 b₂.2⟩

/-- 1 层单点虚箭头的左侧旁路张量（Tambara / Lens 透传上下文 `ctx`）。 -/
def frameMonoPro (ctx : Boundary.{0, 0} ServicePort) :
    Proarrow.{0, 0} ServiceTree ServiceTree → Proarrow.{0, 0} ServiceTree ServiceTree
  | .mk K het =>
      .mk K (fun k => .base (parallelBoundary ctx (het k).edge.1, parallelBoundary ctx (het k).edge.2))

/-- 端口重索引虚箭头（将边界 `b₁` 重排为同构边界 `b₂`）。 -/
def reindexPro (b₁ b₂ : Boundary.{0, 0} ServicePort) : Proarrow.{0, 0} ServiceTree ServiceTree :=
  .mk PUnit (fun _ => .base (b₁, b₂))

/-- 极简零依赖双射（替代 `Mathlib.Logic.Equiv.Sum`，避免运行期底座污染 `Lean.*` / `Mathlib.*`，
    同时命名 `Bij` 以避免与用户显式导入的 Mathlib `Equiv` 冲突）。 -/
structure Bij.{u, v} (α : Sort u) (β : Sort v) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

instance Bij.instCoeFun.{u, v} {α : Sort u} {β : Sort v} : CoeFun (Bij.{u, v} α β) (fun _ => α → β) where
  coe e := e.toFun

namespace Bij

def refl.{u} (α : Sort u) : Bij.{u, u} α α where
  toFun     := id
  invFun    := id
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl

def symm.{u, v} {α : Sort u} {β : Sort v} (e : Bij.{u, v} α β) : Bij.{v, u} β α where
  toFun     := e.invFun
  invFun    := e.toFun
  left_inv  := e.right_inv
  right_inv := e.left_inv

def trans.{u, v, w} {α : Sort u} {β : Sort v} {γ : Sort w}
    (e₁ : Bij.{u, v} α β) (e₂ : Bij.{v, w} β γ) : Bij.{u, w} α γ where
  toFun     := fun a => e₂.toFun (e₁.toFun a)
  invFun    := fun c => e₁.invFun (e₂.invFun c)
  left_inv  := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

theorem apply_symm_apply.{u, v} {α : Sort u} {β : Sort v} (e : Bij.{u, v} α β) (b : β) :
    e (e.symm b) = b :=
  e.right_inv b

theorem symm_apply_apply.{u, v} {α : Sort u} {β : Sort v} (e : Bij.{u, v} α β) (a : α) :
    e.symm (e a) = a :=
  e.left_inv a

theorem injective.{u, v} {α : Sort u} {β : Sort v} (e : Bij.{u, v} α β)
    {a₁ a₂ : α} (h : e a₁ = e a₂) : a₁ = a₂ := by
  have h' := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h'
  exact h'

def sumCongr.{u₁, u₂, v₁, v₂} {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
    (e₁ : Bij α₁ β₁) (e₂ : Bij α₂ β₂) :
    Bij (α₁ ⊕ α₂) (β₁ ⊕ β₂) where
  toFun
    | .inl a => .inl (e₁.toFun a)
    | .inr a => .inr (e₂.toFun a)
  invFun
    | .inl b => .inl (e₁.invFun b)
    | .inr b => .inr (e₂.invFun b)
  left_inv
    | .inl a => congrArg Sum.inl (e₁.left_inv a)
    | .inr a => congrArg Sum.inr (e₂.left_inv a)
  right_inv
    | .inl b => congrArg Sum.inl (e₁.right_inv b)
    | .inr b => congrArg Sum.inr (e₂.right_inv b)

end Bij

/-- 保持端口颜色的边界同构证书（零 Mathlib 依赖，使用 `Bij`）。 -/
structure PortIso (b₁ b₂ : Boundary.{0, 0} ServicePort) where
  bij   : Bij b₁.1 b₂.1
  ports : ∀ i, b₁.2 i = b₂.2 (bij i)

namespace PortIso

def refl (b : Boundary.{0, 0} ServicePort) : PortIso b b where
  bij   := Bij.refl b.1
  ports := fun _ => rfl

def symm {b₁ b₂ : Boundary.{0, 0} ServicePort} (iso : PortIso b₁ b₂) : PortIso b₂ b₁ where
  bij   := iso.bij.symm
  ports := fun j =>
    ((congrArg b₂.2 (iso.bij.apply_symm_apply j)).symm).trans (iso.ports (iso.bij.symm j)).symm

def trans {b₁ b₂ b₃ : Boundary.{0, 0} ServicePort}
    (iso₁ : PortIso b₁ b₂) (iso₂ : PortIso b₂ b₃) : PortIso b₁ b₃ where
  bij   := iso₁.bij.trans iso₂.bij
  ports := fun i => (iso₁.ports i).trans (iso₂.ports (iso₁.bij i))

def parCongr {b₁ b₁' b₂ b₂' : Boundary.{0, 0} ServicePort}
    (iso₁ : PortIso b₁ b₁') (iso₂ : PortIso b₂ b₂') :
    PortIso (parallelBoundary b₁ b₂) (parallelBoundary b₁' b₂') where
  bij   := Bij.sumCongr iso₁.bij iso₂.bij
  ports
    | .inl i => iso₁.ports i
    | .inr j => iso₂.ports j

def pairToPar (x y : ServicePort) :
    PortIso (Boundary.pair x y) (parallelBoundary (Boundary.unit x) (Boundary.unit y)) where
  bij :=
    { toFun     := fun | ⟨false⟩ => .inl .unit | ⟨true⟩ => .inr .unit
      invFun    := fun | .inl _  => ⟨false⟩    | .inr _ => ⟨true⟩
      left_inv  := fun | ⟨false⟩ => rfl        | ⟨true⟩ => rfl
      right_inv := fun | .inl _  => rfl        | .inr _ => rfl }
  ports := fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl

def parUnitRight (b : Boundary.{0, 0} ServicePort) :
    PortIso (parallelBoundary b Boundary.empty) b where
  bij :=
    { toFun     := fun | .inl i => i | .inr e => PEmpty.elim e
      invFun    := Sum.inl
      left_inv  := fun | .inl _ => rfl | .inr e => PEmpty.elim e
      right_inv := fun _ => rfl }
  ports := fun | .inl _ => rfl | .inr e => PEmpty.elim e

def parUnitLeft (b : Boundary.{0, 0} ServicePort) :
    PortIso (parallelBoundary Boundary.empty b) b where
  bij :=
    { toFun     := fun | .inl e => PEmpty.elim e | .inr j => j
      invFun    := Sum.inr
      left_inv  := fun | .inl e => PEmpty.elim e | .inr _ => rfl
      right_inv := fun _ => rfl }
  ports := fun | .inl e => PEmpty.elim e | .inr _ => rfl

def parSwap (b₁ b₂ : Boundary.{0, 0} ServicePort) :
    PortIso (parallelBoundary b₁ b₂) (parallelBoundary b₂ b₁) where
  bij :=
    { toFun     := fun | .inl i => .inr i | .inr j => .inl j
      invFun    := fun | .inl j => .inr j | .inr i => .inl i
      left_inv  := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  ports := fun | .inl _ => rfl | .inr _ => rfl

def parAssoc (b₁ b₂ b₃ : Boundary.{0, 0} ServicePort) :
    PortIso (parallelBoundary (parallelBoundary b₁ b₂) b₃)
            (parallelBoundary b₁ (parallelBoundary b₂ b₃)) where
  bij :=
    { toFun     := fun | .inl (.inl i) => .inl i | .inl (.inr j) => .inr (.inl j) | .inr k => .inr (.inr k)
      invFun    := fun | .inl i => .inl (.inl i) | .inr (.inl j) => .inl (.inr j) | .inr (.inr k) => .inr k
      left_inv  := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
  ports := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

end PortIso

/-- 由 `ServiceBase` 原语、恒等、端口同构与旁路张量合法生成的单步虚箭头。 -/
inductive ValidStep : Proarrow.{0, 0} ServiceTree ServiceTree → Prop where
  | base    : ValidStep serviceBasePro
  | id      : ValidStep (companion (ColorMap.id ServiceTree))
  | reindex {b₁ b₂ : Boundary.{0, 0} ServicePort} (iso : PortIso b₁ b₂) :
      ValidStep (reindexPro b₁ b₂)
  | frame   (ctx : Boundary.{0, 0} ServicePort) {P : Proarrow.{0, 0} ServiceTree ServiceTree} :
      ValidStep P → ValidStep (frameMonoPro ctx P)

/-- 仅由 `ValidStep` 串联而成的合法 `ProChain`（无需中间色块相等 cast）。 -/
inductive ValidChain : ProChain.{0, 0} ServiceTree ServiceTree → Prop where
  | nil  : ValidChain (.nil ServiceTree)
  | cons {P : Proarrow.{0, 0} ServiceTree ServiceTree}
         {rest : ProChain.{0, 0} ServiceTree ServiceTree} :
         ValidStep P → ValidChain rest → ValidChain (.cons P rest)

theorem ValidChain.single {P : Proarrow.{0, 0} ServiceTree ServiceTree} (h : ValidStep P) :
    ValidChain (.single P) :=
  .cons h .nil

/-! ## 3. 抽象解释 `projCtrl`、虚装备可靠性 `VirtualCell` 与 `.ctrl` 双射守恒 -/

/-- 将 4 类端口抽象投影到 2 色布尔安全域（`ctrl ↦ true`，其余客户端端口 `↦ false`）。 -/
def isCtrl : ServicePort → Bool
  | .ctrl => true
  | .srv  => false
  | .req  => false
  | .resp => false

theorem isCtrl_eq_true_iff (p : ServicePort) : isCtrl p = true ↔ p = .ctrl := by
  cases p <;> simp [isCtrl]

abbrev BoolTree : ColorTree.{0, 0} := ColorTree.mono Bool _root_.id

/-- 保色抽象解释映射：`ServiceTree → BoolTree`。 -/
def projCtrl : ColorMap.{0, 0} ServiceTree BoolTree :=
  .color isCtrl (fun p => .point p (isCtrl p))

/-- 单条多箭头守恒 `.ctrl`：输入与输出的 `.ctrl` 端口间存在双射。 -/
def ArrowConservesCtrl (a : PolyArrow ServiceTree.subColor ServiceTree.subColor) : Prop :=
  Nonempty (Bij (CtrlPorts a.edge.1) (CtrlPorts a.edge.2))

/-- 虚箭头整体守恒 `.ctrl`。 -/
def ProConservesCtrl : Proarrow.{0, 0} ServiceTree ServiceTree → Prop
  | .mk _ het => ∀ k, ArrowConservesCtrl (het k)

/-- 虚箭头内每条多箭头均为单点 `.base` 箭头。 -/
def ProIsBase : Proarrow.{0, 0} ServiceTree ServiceTree → Prop
  | .mk _ het => ∀ k, (het k).isLifted = false

/-- `P` 在抽象域 `BoolTree` 上仅保留守恒 `.ctrl` 箭头的目标规约虚箭头（严格留在 `Type 0`）。 -/
def ctrlConservingImage : Proarrow.{0, 0} ServiceTree ServiceTree → Proarrow.{0, 0} BoolTree BoolTree
  | .mk K het =>
      .mk { k : K // ArrowConservesCtrl (het k) }
          (fun ⟨k, _⟩ => .base (Hyperedge.map isCtrl isCtrl (het k).edge))

private def ctrlParallelEquiv (b₁ b₂ : Boundary.{0, 0} ServicePort) :
    Bij (CtrlPorts (parallelBoundary b₁ b₂)) (CtrlPorts b₁ ⊕ CtrlPorts b₂) where
  toFun     | ⟨.inl i, h⟩ => .inl ⟨i, h⟩ | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
  invFun    | .inl ⟨i, h⟩ => ⟨.inl i, h⟩ | .inr ⟨j, h⟩ => ⟨.inr j, h⟩
  left_inv  | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

private theorem serviceBasePro_conservesCtrl : ProConservesCtrl serviceBasePro := by
  intro op
  let ⟨hIn, hOut⟩ := op.edge_noCtrl
  exact ⟨{ toFun     := fun ⟨i, hi⟩ => False.elim (hIn i hi)
           invFun    := fun ⟨j, hj⟩ => False.elim (hOut j hj)
           left_inv  := fun ⟨i, hi⟩ => False.elim (hIn i hi)
           right_inv := fun ⟨j, hj⟩ => False.elim (hOut j hj) }⟩

private theorem companion_id_conservesCtrl :
    ProConservesCtrl (companion (ColorMap.id ServiceTree)) :=
  fun _ => ⟨Bij.refl _⟩

private theorem frameMonoPro_conservesCtrl (ctx : Boundary.{0, 0} ServicePort)
    {P : Proarrow.{0, 0} ServiceTree ServiceTree} (hP : ProConservesCtrl P) :
    ProConservesCtrl (frameMonoPro ctx P) := by
  cases P with
  | mk K het =>
      intro k
      rcases hP k with ⟨e⟩
      exact ⟨(ctrlParallelEquiv ctx (het k).edge.1)
        |>.trans (Bij.sumCongr (Bij.refl _) e)
        |>.trans (ctrlParallelEquiv ctx (het k).edge.2).symm⟩

private theorem reindexPro_conservesCtrl {b₁ b₂ : Boundary.{0, 0} ServicePort}
    (iso : PortIso b₁ b₂) :
    ProConservesCtrl (reindexPro b₁ b₂) := fun _ =>
  ⟨{ toFun     := fun ⟨i, hi⟩ => ⟨iso.bij i, (iso.ports i).symm.trans hi⟩
     invFun    := fun ⟨j, hj⟩ =>
       ⟨iso.bij.symm j, (iso.ports (iso.bij.symm j)).trans
         ((congrArg b₂.2 (iso.bij.apply_symm_apply j)).trans hj)⟩
     left_inv  := fun ⟨i, _⟩ => Subtype.ext (iso.bij.left_inv i)
     right_inv := fun ⟨j, _⟩ => Subtype.ext (iso.bij.right_inv j) }⟩

private theorem validStep_conservesCtrl {P : Proarrow.{0, 0} ServiceTree ServiceTree}
    (h : ValidStep P) : ProConservesCtrl P := by
  induction h with
  | base => exact serviceBasePro_conservesCtrl
  | id => exact companion_id_conservesCtrl
  | reindex iso => exact reindexPro_conservesCtrl iso
  | frame ctx _ ih => exact frameMonoPro_conservesCtrl ctx ih

private theorem composeArrow_conservesCtrl
    (a₁ a₂ : PolyArrow ServiceTree.subColor ServiceTree.subColor)
    (comp : Composable a₁ a₂)
    (h₁ : ArrowConservesCtrl a₁) (h₂ : ArrowConservesCtrl a₂) :
    ArrowConservesCtrl (composeArrow a₁ a₂ comp) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA with | mk inA midA =>
      cases eB with | mk midB outB =>
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid
      exact ⟨e₁.trans e₂⟩
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted eA _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted eB _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA with | mk inA midA =>
      cases eB with | mk midB outB =>
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid
      exact ⟨e₁.trans e₂⟩

theorem vcompProf_conservesCtrl {P₁ P₂ : Proarrow.{0, 0} ServiceTree ServiceTree}
    (h₁ : ProConservesCtrl P₁) (h₂ : ProConservesCtrl P₂) :
    ProConservesCtrl (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact composeArrow_conservesCtrl (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem validChain_evalAux_conservesCtrl {rest : ProChain.{0, 0} ServiceTree ServiceTree}
    (hRest : ValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ServiceTree ServiceTree},
      ProConservesCtrl P → ProConservesCtrl (evalChainAux P rest) := by
  induction hRest with
  | nil => intro P hP; exact hP
  | cons hQ _ ih =>
      intro P hP
      exact vcompProf_conservesCtrl hP (ih (validStep_conservesCtrl hQ))

/-- **基本守恒定理（直接建在 `ValidChain` + `evalChain` 上）**。 -/
theorem validChain_conservesCtrl {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) : ProConservesCtrl (evalChain ch) := by
  cases hCh with
  | nil => exact companion_id_conservesCtrl
  | cons hP hRest => exact validChain_evalAux_conservesCtrl hRest (validStep_conservesCtrl hP)

private theorem validStep_isBase {P : Proarrow.{0, 0} ServiceTree ServiceTree} (h : ValidStep P) :
    ProIsBase P := by
  induction h with
  | base => intro _; rfl
  | id => intro _; rfl
  | reindex _ => intro _; rfl
  | @frame ctx Q _ _ =>
      cases Q with
      | mk _ _ => intro _; rfl

private theorem composeArrow_isBase
    (a₁ a₂ : PolyArrow ServiceTree.subColor ServiceTree.subColor)
    (comp : Composable a₁ a₂)
    (h₁ : a₁.isLifted = false) (h₂ : a₂.isLifted = false) :
    (composeArrow a₁ a₂ comp).isLifted = false := by
  cases a₁ with
  | base _ =>
    cases a₂ with
    | base _ => rfl
    | lifted _ _ => exact Bool.noConfusion h₂
  | lifted _ _ => exact Bool.noConfusion h₁

private theorem vcompProf_isBase {P₁ P₂ : Proarrow.{0, 0} ServiceTree ServiceTree}
    (h₁ : ProIsBase P₁) (h₂ : ProIsBase P₂) :
    ProIsBase (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact composeArrow_isBase (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem validChain_evalAux_isBase {rest : ProChain.{0, 0} ServiceTree ServiceTree}
    (hRest : ValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ServiceTree ServiceTree},
      ProIsBase P → ProIsBase (evalChainAux P rest) := by
  induction hRest with
  | nil => intro P hP; exact hP
  | cons hQ _ ih => intro P hP; exact vcompProf_isBase hP (ih (validStep_isBase hQ))

private theorem validChain_isBase {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) : ProIsBase (evalChain ch) := by
  cases hCh with
  | nil => intro _; rfl
  | cons hP hRest => exact validChain_evalAux_isBase hRest (validStep_isBase hP)

private def arrowBaseMap (a : PolyArrow ServiceTree.subColor ServiceTree.subColor)
    (h : a.isLifted = false) :
    PolyArrowMap projCtrl.sub projCtrl.sub a
      (.base (Hyperedge.map isCtrl isCtrl a.edge)) := by
  cases a with
  | base edge => exact .base projCtrl.sub projCtrl.sub edge
  | lifted _ _ => exact Bool.noConfusion h

private def pro_sound (P : Proarrow.{0, 0} ServiceTree ServiceTree)
    (hCons : ProConservesCtrl P) (hBase : ProIsBase P) :
    PolyProfunctorMap projCtrl.sub projCtrl.sub P (ctrlConservingImage P) := by
  cases P with
  | mk K het =>
      exact .mk (fun k => ⟨k, hCons k⟩) (fun k => arrowBaseMap (het k) (hBase k))

/-- **抽象解释可靠性定理（虚装备有向 2-胞腔 `VirtualCell`）**：
    任意由 `ServiceBase` 合法搭出的 `ProChain`，沿 `projCtrl` 必然存在落入
    `ctrlConservingImage` 的 `VirtualCell` 精化见证。 -/
def validChain_sound {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) :
    VirtualCell projCtrl projCtrl ch (ctrlConservingImage (evalChain ch)) :=
  pro_sound (evalChain ch) (validChain_conservesCtrl hCh) (validChain_isBase hCh)

private def ctrlPortsOfBoolEq {b₁ b₂ : Boundary.{0, 0} ServicePort}
    (h : Boundary.map isCtrl b₁ = Boundary.map isCtrl b₂) :
    Bij (CtrlPorts b₁) (CtrlPorts b₂) := by
  cases b₁ with | mk I₁ f₁ =>
  cases b₂ with | mk I₂ f₂ =>
  dsimp only [Boundary.map] at h
  injection h with hI hf
  subst hI
  have hf' : (fun i => isCtrl (f₁ i)) = (fun i => isCtrl (f₂ i)) := eq_of_heq hf
  exact
    { toFun     := fun ⟨i, hi⟩ =>
        ⟨i, (isCtrl_eq_true_iff _).mp ((congrFun hf' i).symm.trans ((isCtrl_eq_true_iff _).mpr hi))⟩
      invFun    := fun ⟨i, hi⟩ =>
        ⟨i, (isCtrl_eq_true_iff _).mp ((congrFun hf' i).trans ((isCtrl_eq_true_iff _).mpr hi))⟩
      left_inv  := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private theorem pro_conservesCtrl_of_sound (P : Proarrow.{0, 0} ServiceTree ServiceTree)
    (cell : PolyProfunctorMap projCtrl.sub projCtrl.sub P (ctrlConservingImage P)) :
    ProConservesCtrl P := by
  cases P with
  | mk K het =>
      cases cell with
      | mk mapK hetM =>
          intro k
          rcases hMap : mapK k with ⟨k', ⟨e'⟩⟩
          have hEdge := PolyArrowMap.edge_eq (hetM k)
          rw [hMap] at hEdge
          dsimp only [projCtrl, ColorMap.mapObj, PolyArrow.edge, Hyperedge.map] at hEdge
          have hIn  := ctrlPortsOfBoolEq (congrArg Prod.fst hEdge)
          have hOut := ctrlPortsOfBoolEq (congrArg Prod.snd hEdge)
          exact ⟨hIn.trans (e'.trans hOut.symm)⟩

/-- **由虚装备 `VirtualCell` 反向提取 `.ctrl` 双射守恒**（证明 `VirtualCell` 精化绝非空洞）。 -/
theorem conservesCtrl_of_sound {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (cell : VirtualCell projCtrl projCtrl ch (ctrlConservingImage (evalChain ch))) :
    ProConservesCtrl (evalChain ch) :=
  pro_conservesCtrl_of_sound (evalChain ch) cell

/-! ## 4. Dialectica 正反门禁（建立在真正的 `ValidChain` + `VirtualCell` 上） -/

/-- **Dialectica 负向门禁 1（客户端绝不可关停根服务）**：
    任意由 `ServiceBase` 合法构成的 `ProChain` 经 `evalChain` 后，纯客户端输入（`NoCtrl`）
    绝不可能输出任何 `.ctrl`。 -/
theorem client_cannot_stop {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) :
    match evalChain ch with
    | .mk _ het => ∀ k (j : (het k).edge.2.1),
        NoCtrl (het k).edge.1 → (het k).edge.2.2 j = .ctrl → False := by
  have hEv := conservesCtrl_of_sound (validChain_sound hCh)
  cases h : evalChain ch with
  | mk K het =>
    rw [h] at hEv
    intro k j hIn hj
    rcases hEv k with ⟨e⟩
    let ⟨i, hi⟩ := e.symm ⟨j, hj⟩
    exact hIn i hi

/-- **Dialectica 负向门禁 2（系统内部绝不可丢弃外部持有的 `.ctrl`）**。 -/
theorem cannot_drop_ctrl {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) :
    match evalChain ch with
    | .mk _ het => ∀ k (i : (het k).edge.1.1),
        (het k).edge.1.2 i = .ctrl → NoCtrl (het k).edge.2 → False := by
  have hEv := conservesCtrl_of_sound (validChain_sound hCh)
  cases h : evalChain ch with
  | mk K het =>
    rw [h] at hEv
    intro k i hi hOut
    rcases hEv k with ⟨e⟩
    let ⟨j, hj⟩ := e ⟨i, hi⟩
    exact hOut j hj

/-- **Dialectica 负向门禁 3（系统内部绝不可复制 `.ctrl` 产生双重所有权）**。 -/
theorem cannot_duplicate_ctrl {ch : ProChain.{0, 0} ServiceTree ServiceTree}
    (hCh : ValidChain ch) :
    match evalChain ch with
    | .mk _ het => ∀ k, Subsingleton (CtrlPorts (het k).edge.1) →
        ∀ {j₁ j₂ : (het k).edge.2.1}, j₁ ≠ j₂ →
        (het k).edge.2.2 j₁ = .ctrl → (het k).edge.2.2 j₂ = .ctrl → False := by
  have hEv := conservesCtrl_of_sound (validChain_sound hCh)
  cases h : evalChain ch with
  | mk K het =>
    rw [h] at hEv
    intro k hSub j₁ j₂ hne hj₁ hj₂
    rcases hEv k with ⟨e⟩
    have hEq : e.symm ⟨j₁, hj₁⟩ = e.symm ⟨j₂, hj₂⟩ := hSub.elim _ _
    exact hne (congrArg Subtype.val (e.symm.injective hEq))

/-- 虚箭头 `P` 包含一条从 `b₁` 到 `b₂` 的单点 `.base` 超边。 -/
private def HasBaseArrow :
    Proarrow.{0, 0} ServiceTree ServiceTree → Boundary.{0, 0} ServicePort → Boundary.{0, 0} ServicePort → Prop
  | .mk _ het, b₁, b₂ => ∃ k, het k = .base (b₁, b₂)

/-- 单步可达组合引理：将两段 `.base` 可达超边经 `vcompProf` 一步切消（零 WHNF 膨胀）。 -/
private theorem vcompProf_reachable {P₁ P₂ : Proarrow.{0, 0} ServiceTree ServiceTree}
    {b₁ b₂ b₃ : Boundary.{0, 0} ServicePort}
    (h₁ : HasBaseArrow P₁ b₁ b₂) (h₂ : HasBaseArrow P₂ b₂ b₃) :
    HasBaseArrow (vcompProf P₁ P₂) b₁ b₃ := by
  cases P₁ with | mk K₁ het₁ =>
  cases P₂ with | mk K₂ het₂ =>
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  have hComp : Composable (het₁ k₁) (het₂ k₂) :=
    ⟨⟨⟨by rw [hk₁, hk₂]; rfl, by rw [hk₁, hk₂]; rfl⟩⟩⟩
  refine ⟨⟨k₁, k₂, hComp⟩, ?_⟩
  dsimp only [vcompProf]
  revert hComp
  rw [hk₁, hk₂]
  intro _
  rfl

/-- **Dialectica 正向可达链路 1（客户端调用并断连，干净切消至 `Boundary.unit .resp`）**：
    `step : (srv, req) → (resp, srv)` → `pairToPar` → `id(resp) ⊗ dropSrv` → `parUnitRight`。 -/
def clientCallAndCloseChain : ProChain.{0, 0} ServiceTree ServiceTree :=
  .cons serviceBasePro
    (.cons (reindexPro (Boundary.pair .resp .srv) (parallelBoundary (Boundary.unit .resp) (Boundary.unit .srv)))
      (.cons (frameMonoPro (Boundary.unit .resp) serviceBasePro)
        (.single (reindexPro (parallelBoundary (Boundary.unit .resp) Boundary.empty) (Boundary.unit .resp)))))

theorem clientCallAndCloseChain_valid : ValidChain clientCallAndCloseChain :=
  .cons .base
    (.cons (.reindex (PortIso.pairToPar .resp .srv))
      (.cons (.frame (Boundary.unit .resp) .base)
        (.single (.reindex (PortIso.parUnitRight (Boundary.unit .resp))))))

/-- 经 `evalChain` 切消后，直接得到干净的 `(srv, req) → (resp)` 可达多箭头（无 `⊕ ∅` 残留）。 -/
theorem clientCallAndClose_reachable :
    match evalChain clientCallAndCloseChain with
    | .mk _ het => ∃ k, (het k).edge = (Boundary.pair .srv .req, Boundary.unit .resp) := by
  have hStep : HasBaseArrow serviceBasePro (Boundary.pair .srv .req) (Boundary.pair .resp .srv) :=
    ⟨.step, rfl⟩
  have hRe1 :
      HasBaseArrow
        (reindexPro (Boundary.pair .resp .srv) (parallelBoundary (Boundary.unit .resp) (Boundary.unit .srv)))
        (Boundary.pair .resp .srv) (parallelBoundary (Boundary.unit .resp) (Boundary.unit .srv)) :=
    ⟨PUnit.unit, rfl⟩
  have hDrop :
      HasBaseArrow (frameMonoPro (Boundary.unit .resp) serviceBasePro)
        (parallelBoundary (Boundary.unit .resp) (Boundary.unit .srv))
        (parallelBoundary (Boundary.unit .resp) Boundary.empty) :=
    ⟨.dropSrv, rfl⟩
  have hRe2 :
      HasBaseArrow
        (reindexPro (parallelBoundary (Boundary.unit .resp) Boundary.empty) (Boundary.unit .resp))
        (parallelBoundary (Boundary.unit .resp) Boundary.empty) (Boundary.unit .resp) :=
    ⟨PUnit.unit, rfl⟩
  have hAll := vcompProf_reachable hStep (vcompProf_reachable hRe1 (vcompProf_reachable hDrop hRe2))
  change match evalChain clientCallAndCloseChain with | .mk _ het => ∃ k, (het k).edge = _
  rcases hAll with ⟨k, hk⟩
  exact ⟨k, congrArg PolyArrow.edge hk⟩

/-- **Dialectica 正向可达链路 2（外部持有 `.ctrl` 旁路 + 客户端共享 `forkSrv` 与 `dropSrv`）**：
    展示 `.srv` 具有笛卡尔复制/丢弃能力，而外部 `.ctrl` 沿旁路严格 1-对-1 原样透传。 -/
def sharedClientsWithExternalCtrlChain : ProChain.{0, 0} ServiceTree ServiceTree :=
  let ctrlSrv : Boundary.{0, 0} ServicePort := parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .srv)
  .cons (frameMonoPro (Boundary.unit .ctrl) serviceBasePro)
    (.cons (reindexPro
        (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .srv .srv))
        (parallelBoundary ctrlSrv (Boundary.unit .srv)))
      (.cons (frameMonoPro ctrlSrv serviceBasePro)
        (.single (reindexPro (parallelBoundary ctrlSrv Boundary.empty) ctrlSrv))))

theorem sharedClientsWithExternalCtrlChain_valid :
    ValidChain sharedClientsWithExternalCtrlChain :=
  let ctrlSrv : Boundary.{0, 0} ServicePort := parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .srv)
  let regroupIso :
      PortIso (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .srv .srv))
              (parallelBoundary ctrlSrv (Boundary.unit .srv)) :=
    (PortIso.parCongr (PortIso.refl (Boundary.unit .ctrl)) (PortIso.pairToPar .srv .srv))
      |>.trans (PortIso.parAssoc (Boundary.unit .ctrl) (Boundary.unit .srv) (Boundary.unit .srv)).symm
  .cons (.frame (Boundary.unit .ctrl) .base)
    (.cons (.reindex regroupIso)
      (.cons (.frame ctrlSrv .base)
        (.single (.reindex (PortIso.parUnitRight ctrlSrv)))))

/-- 经 `evalChain` 切消后，确认 `(ctrl ⊕ srv) → (ctrl ⊕ srv)` 可达：客户端完成共享复制与释放，外部 `.ctrl` 纹丝不动。 -/
theorem sharedClientsWithExternalCtrl_reachable :
    match evalChain sharedClientsWithExternalCtrlChain with
    | .mk _ het => ∃ k,
        (het k).edge =
          (parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .srv),
           parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .srv)) := by
  let ctrlSrv : Boundary.{0, 0} ServicePort := parallelBoundary (Boundary.unit .ctrl) (Boundary.unit .srv)
  have hFork :
      HasBaseArrow (frameMonoPro (Boundary.unit .ctrl) serviceBasePro)
        ctrlSrv (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .srv .srv)) :=
    ⟨.forkSrv, rfl⟩
  have hRe1 :
      HasBaseArrow
        (reindexPro (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .srv .srv))
          (parallelBoundary ctrlSrv (Boundary.unit .srv)))
        (parallelBoundary (Boundary.unit .ctrl) (Boundary.pair .srv .srv))
        (parallelBoundary ctrlSrv (Boundary.unit .srv)) :=
    ⟨PUnit.unit, rfl⟩
  have hDrop :
      HasBaseArrow (frameMonoPro ctrlSrv serviceBasePro)
        (parallelBoundary ctrlSrv (Boundary.unit .srv))
        (parallelBoundary ctrlSrv Boundary.empty) :=
    ⟨.dropSrv, rfl⟩
  have hRe2 :
      HasBaseArrow (reindexPro (parallelBoundary ctrlSrv Boundary.empty) ctrlSrv)
        (parallelBoundary ctrlSrv Boundary.empty) ctrlSrv :=
    ⟨PUnit.unit, rfl⟩
  have hAll := vcompProf_reachable hFork (vcompProf_reachable hRe1 (vcompProf_reachable hDrop hRe2))
  rcases hAll with ⟨k, hk⟩
  exact ⟨k, congrArg PolyArrow.edge hk⟩

end LojitaCtx.Oracle
