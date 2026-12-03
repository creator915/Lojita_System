import LojitaCtx.Oracle.Base

/-!
# 通用常驻服务余代数、终余代数与虚装备精化/双模拟（`LojitaCtx.Oracle.Coalg`）

## 本文件用到的范畴式编程核心原语（来自 `LojitaCtx.ColoredPolycategory` 与 `Base`）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree` / `ColorTree.mono`、`PolyArrow` / `PolyProfunctor`、
  `ColoredPolycategory`、`LiftSpec` / `ColoredPolycategory.lift` / `baseProjection`。
- **函子层（`Functor`）**：`ColorMap`、`PolyArrowMap` / `PolyArrowMap.edge_eq`、`PolyProfunctorMap`、
  `ColorFunctor`、`Proarrow`。
- **虚装备层（`Equipment`）**：`companion`、`vcompProf`、`ProChain`、`VirtualCell`、
  `ProEquiv`、`FunctorSquareCommutes`。

## 结构总览（全部落入 `ServiceBase.lift`、`ColorFunctor` 与 `Equipment`，零空壳函子）
1. **交互容器签名 `Sig`、余代数 `ServerCoalg` 与零 `fuel` 终余代数 `Server`**（最大不动点 `νX. ∀ q, Ret q × X`）：
   - `Server.call` / `Server.after` / `Server.ofPure` 与余归纳展开 `ServerCoalg.unfold`。
2. **真实语义升维 `coalgCat` / `serverCat` / `pureCat`（基于 `ServiceBase.lift`）**：
   - 将 `ServiceBase` 的 `.srv` / `.req` / `.resp` 纤维提升为真实值 `S` / `E.Op` / `Sigma E.Ret`；
   - `.step` 的 `PolyProfunctor` 真实携带每条 `(s, q) → (⟨q, r⟩, s')` 转移超边，
     `.forkSrv` 携带 `s → (s, s)`，`.dropSrv` 携带 `s → ()`；
   - 经 `ServiceBase.lift_arrow_noCtrl` 与 `baseProjection` 自动继承 `T0` 不可关停 `NoCtrl` 门禁。
3. **非空洞 `ColorFunctor` 双向刻画与终结性泛性质**：
   - `coalgFunctorOfHom`：任意余代数同态构造严格保色函子 `ColorFunctor (stateColorMap E f) (coalgCat c₁) (coalgCat c₂)`；
   - `coalgHomOfColorFunctor`：**反向提取**——任意该类型 `ColorFunctor` 自动逼出严格余代数同态方程（绝非空壳）；
   - `unfoldFunctor` 与 `serverCat_terminal`：终余代数唯一性直接表达为 `ColorFunctor` 泛性质。
4. **虚装备精化与双模拟**：
   - **有状态缓存精化（图 1 交换方块 `FunctorSquareCommutes`）**：受不变式约束的缓存服务折叠到纯规约
     `pureCat spec` 再嵌入 `serverCat E`，与直接 `unfoldFunctor` 严格交换（两层嵌套色块）；
   - **多进程并发无干扰定理**（`multi_process_non_interference`）；
   - **关系式双模拟（`Proarrow` + `VirtualCell` 双向刻画 + 共归纳相等）**：
     `bisimToVirtualCell`、`bisimStepOfVirtualCell` 与 `bisim_unfold_eq`。
-/

namespace LojitaCtx.Oracle
open LojitaCtx.ColoredPolycategory

/-! ## 1. 通用交互容器签名 `Sig`、余代数 `ServerCoalg` 与零 `fuel` 终余代数 `Server` -/

/-- 通用请求-响应容器签名 `Σ`。 -/
structure Sig where
  Op  : Type
  Ret : Op → Type

/-- 具体的有状态 Mealy 余代数 `(S, step)`，刻画常驻服务的单步状态转移。 -/
structure ServerCoalg (E : Sig) (S : Type) where
  step : S → (q : E.Op) → E.Ret q × S

/-- 余代数同态谓词：`f : S₁ → S₂` 严格保持每步应答与后继状态。 -/
def IsCoalgHom {E : Sig} {S₁ S₂ : Type}
    (c₁ : ServerCoalg E S₁) (c₂ : ServerCoalg E S₂) (f : S₁ → S₂) : Prop :=
  ∀ (s : S₁) (q : E.Op),
    (c₂.step (f s) q).1 = (c₁.step s q).1 ∧
    (c₂.step (f s) q).2 = f (c₁.step s q).2

/-- **终余代数最大不动点（`νF_E`）**：函子 `X ↦ ∀ q : E.Op, E.Ret q × X` 在 `Type` 中的精确逆极限，
    零 `fuel` 且物理上无 `stop` 析构子。 -/
@[ext]
structure Server (E : Sig) where
  replyAt : List E.Op → (q : E.Op) → E.Ret q

namespace Server

/-- 析构子（`&` 外部选择）：处理单条请求 `q`，返回应答与演化后的常驻服务 `Server E`。 -/
def call {E : Sig} (srv : Server E) (q : E.Op) : E.Ret q × Server E :=
  (srv.replyAt [] q, ⟨fun hs q' => srv.replyAt (q :: hs) q'⟩)

/-- 经过任意多进程请求历史 `hs` 后的剩余服务状态。 -/
def after {E : Sig} (srv : Server E) (hs : List E.Op) : Server E :=
  ⟨fun tail q => srv.replyAt (hs ++ tail) q⟩

theorem after_nil {E : Sig} (srv : Server E) : srv.after [] = srv := rfl

theorem after_cons {E : Sig} (srv : Server E) (q : E.Op) (qs : List E.Op) :
    srv.after (q :: qs) = ((srv.call q).2).after qs := rfl

theorem after_append {E : Sig} (srv : Server E) (xs ys : List E.Op) :
    srv.after (xs ++ ys) = (srv.after xs).after ys := by
  cases srv
  simp only [Server.after, List.append_assoc]

/-- 纯无状态 / 平稳常驻服务（`!`-幂等只读预言机）。 -/
def ofPure {E : Sig} (spec : (q : E.Op) → E.Ret q) : Server E :=
  ⟨fun _ q => spec q⟩

theorem ofPure_call {E : Sig} (spec : (q : E.Op) → E.Ret q) (q : E.Op) :
    (ofPure spec).call q = (spec q, ofPure spec) := rfl

theorem ofPure_after {E : Sig} (spec : (q : E.Op) → E.Ret q) (noise : List E.Op) :
    (ofPure spec).after noise = ofPure spec := rfl

/-- 终余代数自身作为 `ServerCoalg E (Server E)`。 -/
def coalg (E : Sig) : ServerCoalg E (Server E) where
  step := Server.call

/-- 纯无状态规约 `spec` 作为单点状态余代数 `ServerCoalg E PUnit`。 -/
def pureCoalg {E : Sig} (spec : (q : E.Op) → E.Ret q) : ServerCoalg E PUnit where
  step _ q := (spec q, PUnit.unit)

end Server

namespace ServerCoalg

/-- 沿有限请求历史 `hs` 推进内部状态 `S`。 -/
def runHistory {E : Sig} {S : Type} (c : ServerCoalg E S) : S → List E.Op → S
  | s, []      => s
  | s, q :: qs => runHistory c (c.step s q).2 qs
termination_by structural _ hs => hs

theorem runHistory_append {E : Sig} {S : Type} (c : ServerCoalg E S)
    (s : S) (xs ys : List E.Op) :
    c.runHistory s (xs ++ ys) = c.runHistory (c.runHistory s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (c.step s x).2

/-- 余归纳展开（Anamorphism）：将任意具体有状态余代数映射入终余代数 `Server E`。 -/
def unfold {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) : Server E where
  replyAt hs q := (c.step (c.runHistory s hs) q).1

theorem unfold_call {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) (q : E.Op) :
    (c.unfold s).call q = ((c.step s q).1, c.unfold (c.step s q).2) := rfl

theorem unfold_isHom {E : Sig} {S : Type} (c : ServerCoalg E S) :
    IsCoalgHom c (Server.coalg E) c.unfold :=
  fun _ _ => ⟨rfl, rfl⟩

theorem unfold_after {E : Sig} {S : Type} (c : ServerCoalg E S) (s : S) (hs : List E.Op) :
    (c.unfold s).after hs = c.unfold (c.runHistory s hs) := by
  apply Server.ext
  funext tail q
  dsimp only [Server.after, unfold]
  rw [runHistory_append]

/-- 终余代数唯一性（点态形式，随后直接升格为 `ColorFunctor` 泛性质 `serverCat_terminal`）。 -/
theorem unfold_unique {E : Sig} {S : Type} (c : ServerCoalg E S)
    (f : S → Server E) (hHom : IsCoalgHom c (Server.coalg E) f) :
    f = c.unfold := by
  funext s
  apply Server.ext
  funext hs
  induction hs generalizing s with
  | nil =>
    funext q
    exact (hHom s q).1
  | cons q₀ tail ih =>
    funext q
    have hNext : (⟨fun hs' q' => (f s).replyAt (q₀ :: hs') q'⟩ : Server E) = f (c.step s q₀).2 :=
      (hHom s q₀).2
    have hAt : (f s).replyAt (q₀ :: tail) q = (f (c.step s q₀).2).replyAt tail q :=
      congrFun (congrFun (congrArg Server.replyAt hNext) tail) q
    rw [hAt]
    exact congrFun (ih (c.step s q₀).2) q

end ServerCoalg

/-! ## 2. 真实语义升维：`ServiceBase.lift` 构造 `coalgCat` / `serverCat` / `pureCat` -/

/-- 将 `ServiceBase` 的 4 类底端口升维为具体服务纤维：
    `.ctrl` 保持系统外不透明单点，`.srv ↦ S`、`.req ↦ E.Op`、`.resp ↦ Sigma E.Ret`。 -/
def serviceSubColor (E : Sig) (S : Type) : ServicePort → ColorTree.{0, 0}
  | .ctrl => .point ServicePort.ctrl
  | .srv  => ColorTree.mono S _root_.id
  | .req  => ColorTree.mono E.Op _root_.id
  | .resp => ColorTree.mono (Sigma E.Ret) _root_.id

/-- 升维后的两层嵌套颜色树。 -/
abbrev ServiceLiftedTree (E : Sig) (S : Type) : ColorTree.{0, 0} :=
  .color ServicePort (serviceSubColor E S)

/-- 交互步 `.step` 在纤维上的输入端口边界 `(srv := s, req := q)`。 -/
def stepInBoundary (E : Sig) {S : Type} (s : S) (q : E.Op) :
    Boundary.{0, 0} (FiberObj (serviceSubColor E S) (Boundary.pair .srv .req)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, s⟩
    | ⟨true⟩  => ⟨⟨true⟩, q⟩⟩

/-- 交互步 `.step` 在纤维上的输出端口边界 `(resp := r, srv := s')`。 -/
def stepOutBoundary (E : Sig) {S : Type} (r : Sigma E.Ret) (s' : S) :
    Boundary.{0, 0} (FiberObj (serviceSubColor E S) (Boundary.pair .resp .srv)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, r⟩
    | ⟨true⟩  => ⟨⟨true⟩, s'⟩⟩

/-- `.forkSrv` 在纤维上的输入/输出边界 `s → (s, s)`。 -/
def forkInBoundary (E : Sig) {S : Type} (s : S) :
    Boundary.{0, 0} (FiberObj (serviceSubColor E S) (Boundary.unit .srv)) :=
  Boundary.unit ⟨PUnit.unit, s⟩

def forkOutBoundary (E : Sig) {S : Type} (s : S) :
    Boundary.{0, 0} (FiberObj (serviceSubColor E S) (Boundary.pair .srv .srv)) :=
  ⟨ULift.{0} Bool, fun
    | ⟨false⟩ => ⟨⟨false⟩, s⟩
    | ⟨true⟩  => ⟨⟨true⟩, s⟩⟩

/-- `.dropSrv` 在纤维上的输入边界 `s → ()`。 -/
def dropInBoundary (E : Sig) {S : Type} (s : S) :
    Boundary.{0, 0} (FiberObj (serviceSubColor E S) (Boundary.unit .srv)) :=
  Boundary.unit ⟨PUnit.unit, s⟩

/-- 任意具体余代数 `c : ServerCoalg E S` 诱导的标准 `LiftSpec ServiceBase`：
    每条原子操作均携带真实语义超边族 `PolyProfunctor`。 -/
def coalgLiftSpec {E : Sig} {S : Type} (c : ServerCoalg E S) : LiftSpec.{0, 0} ServiceBase where
  subColor := serviceSubColor E S
  objCat := fun
    | .ctrl => .point ServicePort.ctrl
    | .srv  => ColoredPolycategory.ofType S PEmpty PEmpty.elim
    | .req  => ColoredPolycategory.ofType E.Op PEmpty PEmpty.elim
    | .resp => ColoredPolycategory.ofType (Sigma E.Ret) PEmpty PEmpty.elim
  L := fun _ => PUnit
  arrowProf := fun
    | .step, _ =>
        .mk (S × E.Op) fun ⟨s, q⟩ =>
          let (r, s') := c.step s q
          .base (stepInBoundary E s q, stepOutBoundary E ⟨q, r⟩ s')
    | .forkSrv, _ =>
        .mk S fun s => .base (forkInBoundary E s, forkOutBoundary E s)
    | .dropSrv, _ =>
        .mk S fun s => .base (dropInBoundary E s, Boundary.empty)

/-- **有状态服务有色复范畴 `coalgCat c`**（直接由 `ServiceBase.lift` 生成）。 -/
def coalgCat {E : Sig} {S : Type} (c : ServerCoalg E S) :
    ColoredPolycategory.{0, 0} (ServiceLiftedTree E S) :=
  ServiceBase.lift (coalgLiftSpec c)

/-- **终余代数服务有色复范畴 `serverCat E`**（`Server E` 对应的 `ServiceBase.lift`）。 -/
abbrev serverCat (E : Sig) : ColoredPolycategory.{0, 0} (ServiceLiftedTree E (Server E)) :=
  coalgCat (Server.coalg E)

/-- **纯无状态规约有色复范畴 `pureCat spec`**（`PUnit` 状态对应的 `ServiceBase.lift`）。 -/
abbrev pureCat {E : Sig} (spec : (q : E.Op) → E.Ret q) :
    ColoredPolycategory.{0, 0} (ServiceLiftedTree E PUnit) :=
  coalgCat (Server.pureCoalg spec)

/-- **自动继承 `T0` 不可关停门禁**：任意余代数升维范畴的多箭头均满足 `NoCtrl`。 -/
theorem coalgCat_arrow_noCtrl {E : Sig} {S : Type} (c : ServerCoalg E S)
    (a : (coalgCat c).ArrowIdx) :
    NoCtrl ((coalgCat c).arrowEdge a).1 ∧ NoCtrl ((coalgCat c).arrowEdge a).2 :=
  ServiceBase.lift_arrow_noCtrl (coalgLiftSpec c) a

/-- 经 `baseProjection` 投回底空间仍满足 `NoCtrl`。 -/
theorem coalgCat_baseProjection_noCtrl {E : Sig} {S : Type} (c : ServerCoalg E S)
    (a : (coalgCat c).baseProjection.ArrowIdx) :
    NoCtrl ((coalgCat c).baseProjection.arrowEdge a).1 ∧
    NoCtrl ((coalgCat c).baseProjection.arrowEdge a).2 :=
  ServiceBase.lift_baseProjection_noCtrl (coalgLiftSpec c) a

/-! ## 3. 非空洞 `ColorFunctor` 双向刻画与终余代数泛性质 -/

/-- 由状态映射 `f : S₁ → S₂` 诱导的保色映射（`.srv` 纤维映射 `f`，其余纤维恒等）。 -/
def stateColorMap (E : Sig) {S₁ S₂ : Type} (f : S₁ → S₂) :
    ColorMap.{0, 0} (ServiceLiftedTree E S₁) (ServiceLiftedTree E S₂) :=
  .color _root_.id fun
    | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
    | .srv  => .color f (fun s => .point s (f s))
    | .req  => ColorMap.id (ColorTree.mono E.Op _root_.id)
    | .resp => ColorMap.id (ColorTree.mono (Sigma E.Ret) _root_.id)

private theorem stepInBoundary_map {E : Sig} {S₁ S₂ : Type} (f : S₁ → S₂) (s : S₁) (q : E.Op) :
    Boundary.map (mapFiberObj (stateColorMap E f).sub (Boundary.pair .srv .req))
      (stepInBoundary E s q) = stepInBoundary E (f s) q := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem stepOutBoundary_map {E : Sig} {S₁ S₂ : Type} (f : S₁ → S₂)
    (r : Sigma E.Ret) (s' : S₁) :
    Boundary.map (mapFiberObj (stateColorMap E f).sub (Boundary.pair .resp .srv))
      (stepOutBoundary E r s') = stepOutBoundary E r (f s') := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem forkInBoundary_map {E : Sig} {S₁ S₂ : Type} (f : S₁ → S₂) (s : S₁) :
    Boundary.map (mapFiberObj (stateColorMap E f).sub (Boundary.unit .srv))
      (forkInBoundary E s) = forkInBoundary E (f s) :=
  Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))

private theorem forkOutBoundary_map {E : Sig} {S₁ S₂ : Type} (f : S₁ → S₂) (s : S₁) :
    Boundary.map (mapFiberObj (stateColorMap E f).sub (Boundary.pair .srv .srv))
      (forkOutBoundary E s) = forkOutBoundary E (f s) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

/-- **正向构造**：任意余代数同态 `IsCoalgHom c₁ c₂ f` 诱导严格的保色函子 `ColorFunctor`。 -/
def coalgFunctorOfHom {E : Sig} {S₁ S₂ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂} {f : S₁ → S₂}
    (hHom : IsCoalgHom c₁ c₂ f) :
    ColorFunctor (stateColorMap E f) (coalgCat c₁) (coalgCat c₂) :=
  .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun s => .point s (f s)) PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType E.Op PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma E.Ret) PEmpty PEmpty.elim))
    _root_.id
    (fun
      | ⟨.step, PUnit.unit⟩ =>
          .lifted (stateColorMap E f).sub (stateColorMap E f).sub ServiceOp.step.edge
            (.mk (fun ⟨s, q⟩ => (f s, q)) (fun ⟨s, q⟩ => by
              have hEq := hHom s q
              have hOut :
                  Boundary.map (mapFiberObj (stateColorMap E f).sub (Boundary.pair .resp .srv))
                    (stepOutBoundary E ⟨q, (c₁.step s q).1⟩ (c₁.step s q).2) =
                  stepOutBoundary E ⟨q, (c₂.step (f s) q).1⟩ (c₂.step (f s) q).2 := by
                rw [stepOutBoundary_map, hEq.1, hEq.2]
              exact .baseOfEq _ _ (Prod.ext (stepInBoundary_map f s q) hOut)))
      | ⟨.forkSrv, PUnit.unit⟩ =>
          .lifted (stateColorMap E f).sub (stateColorMap E f).sub ServiceOp.forkSrv.edge
            (.mk f (fun s =>
              .baseOfEq _ _ (Prod.ext (forkInBoundary_map f s) (forkOutBoundary_map f s))))
      | ⟨.dropSrv, PUnit.unit⟩ =>
          .lifted (stateColorMap E f).sub (stateColorMap E f).sub ServiceOp.dropSrv.edge
            (.mk f (fun s =>
              .baseOfEq _ _ (Prod.ext (forkInBoundary_map f s)
                (Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e)))))))

private theorem step_edge_unique {op : ServiceOp}
    (h : Hyperedge.map _root_.id _root_.id ServiceOp.step.edge = op.edge) :
    op = .step := by
  cases op with
  | step => rfl
  | forkSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)
  | dropSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)

/-- 兼容 `-DgenCtorIdx=false` 的 `ColorFunctor.color` 拆解引理。 -/
private theorem extractColorArrMap {c₁ c₂ : ColorTree.{0, 0}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory c₁} {E₂ : ColoredPolycategory c₂}
    (F : ColorFunctor cm E₁ E₂)
    {O₁ O₂ : Type} {sub₁ : O₁ → ColorTree.{0, 0}} {sub₂ : O₂ → ColorTree.{0, 0}}
    {mapO : O₁ → O₂} {subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))}
    {fib₁ : (o : O₁) → ColoredPolycategory (sub₁ o)} {fib₂ : (o : O₂) → ColoredPolycategory (sub₂ o)}
    {A₁ A₂ : Type} {arr₁ : A₁ → PolyArrow sub₁ sub₁} {arr₂ : A₂ → PolyArrow sub₂ sub₂}
    (hc₁ : c₁ = .color O₁ sub₁) (hc₂ : c₂ = .color O₂ sub₂)
    (hcm : HEq cm (ColorMap.color mapO subMap))
    (hE₁ : HEq E₁ (ColoredPolycategory.color fib₁ A₁ arr₁))
    (hE₂ : HEq E₂ (ColoredPolycategory.color fib₂ A₂ arr₂)) :
    ∃ mapA : A₁ → A₂, ∀ a : A₁, Nonempty (PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) := by
  cases F with
  | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hc₁)
  | color _ mapA arrM =>
      let ⟨hO₁, hSub₁⟩ := ColorTree.color_inj hc₁
      let ⟨hO₂, hSub₂⟩ := ColorTree.color_inj hc₂
      cases hO₁; cases eq_of_heq hSub₁
      cases hO₂; cases eq_of_heq hSub₂
      cases eq_of_heq hcm; cases eq_of_heq hE₁; cases eq_of_heq hE₂
      exact ⟨mapA, fun a => ⟨arrM a⟩⟩

/-- 兼容 `-DgenCtorIdx=false` 的 `PolyArrowMap.lifted` 拆解引理。 -/
private theorem extractLiftedProfMap
    {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂}
    (am : PolyArrowMap cmIn cmOut a₁ a₂)
    {edge : Hyperedge.{0, 0, 0} S₁ T₁}
    {p₁ : PolyProfunctor (fiberColor inC₁ edge.1) (fiberColor outC₁ edge.2)}
    {p₂ : PolyProfunctor (fiberColor inC₂ (Boundary.map f edge.1)) (fiberColor outC₂ (Boundary.map g edge.2))}
    (h₁ : a₁ = .lifted edge p₁)
    (h₂ : a₂ = .lifted (Hyperedge.map f g edge) p₂) :
    Nonempty (PolyProfunctorMap (fiberColorMap cmIn edge.1) (fiberColorMap cmOut edge.2) p₁ p₂) := by
  cases am with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
  | lifted _ _ _ pm =>
      let ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁
      let ⟨hE₂, hP₂⟩ := PolyArrow.lifted_inj h₂
      cases hE₁; cases eq_of_heq hP₁; cases eq_of_heq hP₂
      exact ⟨pm⟩

/-- **反向提取（证明 `ColorFunctor` 绝非空壳）**：
    给定任意 `ColorFunctor (stateColorMap E f) (coalgCat c₁) (coalgCat c₂)`，
    无需对 `mapA`/`mapK` 做任何额外假设，`PolyArrowMap.edge_eq` 自动逼出严格余代数同态方程 `IsCoalgHom c₁ c₂ f`。 -/
theorem coalgHomOfColorFunctor {E : Sig} {S₁ S₂ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂} {f : S₁ → S₂}
    (F : ColorFunctor (stateColorMap E f) (coalgCat c₁) (coalgCat c₂)) :
    IsCoalgHom c₁ c₂ f := by
  rcases extractColorArrMap F rfl rfl HEq.rfl HEq.rfl HEq.rfl with ⟨mapA, hArrM⟩
  rcases hArrM ⟨.step, PUnit.unit⟩ with ⟨hStepA⟩
  have hOp : (mapA ⟨.step, PUnit.unit⟩).1 = .step :=
    step_edge_unique (PolyArrowMap.edge_eq hStepA)
  rcases hMapEq : mapA ⟨.step, PUnit.unit⟩ with ⟨op, u⟩
  rw [hMapEq] at hOp hStepA
  dsimp only at hOp
  subst hOp
  cases u
  rcases extractLiftedProfMap hStepA rfl rfl with ⟨pm⟩
  cases pm with
  | mk mapK hetM =>
      intro s q
      rcases hK : mapK (s, q) with ⟨s₂, q₂⟩
      have hEdge := PolyArrowMap.edge_eq (hetM (s, q))
      rw [hK] at hEdge
      have hIn := congrArg Prod.fst hEdge
      have hOut := congrArg Prod.snd hEdge
      dsimp only [stepInBoundary, stepOutBoundary, Hyperedge.map, Boundary.map,
        mapFiberObj, stateColorMap, ColorMap.sub, ColorMap.mapObj, ColorMap.id] at hIn hOut
      injection hIn with _ hfIn
      injection hOut with _ hfOut
      have hs₂ : f s = s₂ := by
        have h0 := congrFun hfIn ⟨false⟩
        exact eq_of_heq (Sigma.mk.inj h0).2
      have hq₂ : q = q₂ := by
        have h1 := congrFun hfIn ⟨true⟩
        exact eq_of_heq (Sigma.mk.inj h1).2
      subst hs₂
      subst hq₂
      have hResp : (⟨q, (c₁.step s q).1⟩ : Sigma E.Ret) = ⟨q, (c₂.step (f s) q).1⟩ := by
        have h0 := congrFun hfOut ⟨false⟩
        exact eq_of_heq (Sigma.mk.inj h0).2
      have hNext : f (c₁.step s q).2 = (c₂.step (f s) q).2 := by
        have h1 := congrFun hfOut ⟨true⟩
        exact eq_of_heq (Sigma.mk.inj h1).2
      exact ⟨(eq_of_heq (Sigma.mk.inj hResp).2).symm, hNext.symm⟩

/-- **余归纳展开保色函子 `unfoldFunctor`**：将任意有状态服务 `coalgCat c` 映射到终余代数 `serverCat E`。 -/
def unfoldFunctor {E : Sig} {S : Type} (c : ServerCoalg E S) :
    ColorFunctor (stateColorMap E c.unfold) (coalgCat c) (serverCat E) :=
  coalgFunctorOfHom c.unfold_isHom

/-- **纯规约嵌入保色函子 `ofPureFunctor`**：将无状态纯规约 `pureCat spec` 映射到终余代数 `serverCat E`。 -/
def ofPureFunctor {E : Sig} (spec : (q : E.Op) → E.Ret q) :
    ColorFunctor (stateColorMap E (fun _ => Server.ofPure spec)) (pureCat spec) (serverCat E) :=
  coalgFunctorOfHom (fun _ _ => ⟨rfl, rfl⟩)

/-- **终余代数泛性质（`ColorFunctor` 唯一性定理）**：
    从任意 `coalgCat c` 指向终余代数 `serverCat E` 的保色函子，其状态纤维映射必然唯一等于 `c.unfold`。 -/
theorem serverCat_terminal {E : Sig} {S : Type} (c : ServerCoalg E S)
    (f : S → Server E)
    (F : ColorFunctor (stateColorMap E f) (coalgCat c) (serverCat E)) :
    f = c.unfold :=
  c.unfold_unique f (coalgHomOfColorFunctor F)

/-! ## 4. 虚装备精化（图 1 交换图）、多进程无干扰与关系双模拟（`Proarrow` + `VirtualCell`） -/

/-- 有状态实现（如含小容量有界缓存与 FIFO/LRU 淘汰）在满足 `P` 的请求上精化纯数学规约 `spec`。 -/
def RefinesSpecOn {E : Sig} {S : Type} (P : E.Op → Prop)
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q) : Prop :=
  ∀ (s : S), inv s →
    (∀ (q : E.Op), inv (c.step s q).2) ∧
    (∀ (q : E.Op), P q → (c.step s q).1 = spec q)

theorem runHistory_preserves_inv {E : Sig} {S : Type} {P : E.Op → Prop}
    {c : ServerCoalg E S} {inv : S → Prop} {spec : (q : E.Op) → E.Ret q}
    (hRef : RefinesSpecOn P c inv spec) {s : S} (hInv : inv s) (hs : List E.Op) :
    inv (c.runHistory s hs) := by
  induction hs generalizing s with
  | nil => exact hInv
  | cons q qs ih => exact ih ((hRef s hInv).1 q)

/-- 将保持不变式 `inv` 的余代数限制到合法状态子类型 `{ s : S // inv s }`。 -/
def restrictCoalg {E : Sig} {S : Type} (c : ServerCoalg E S) (inv : S → Prop)
    (hInv : ∀ s, inv s → ∀ q, inv (c.step s q).2) :
    ServerCoalg E { s : S // inv s } where
  step s q := ((c.step s.1 q).1, ⟨(c.step s.1 q).2, hInv s.1 s.2 q⟩)

/-- 当有状态缓存服务对全部请求精化 `spec` 时，遗忘缓存直接构成指向 `pureCat spec` 的保色函子。 -/
def refinesToPureFunctor {E : Sig} {S : Type}
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q)
    (hRef : RefinesSpecOn (fun _ => True) c inv spec) :
    ColorFunctor
      (stateColorMap E (fun (_ : { s : S // inv s }) => PUnit.unit))
      (coalgCat (restrictCoalg c inv (fun s hs => (hRef s hs).1)))
      (pureCat spec) :=
  coalgFunctorOfHom fun s q => ⟨((hRef s.1 s.2).2 q trivial).symm, rfl⟩

/-- **缓存与有界淘汰透明性定理**：
    只要缓存命中与淘汰保持不变式 `inv`，有状态实现展开到终余代数中与 `Server.ofPure spec` 完全重合。 -/
theorem unfold_eq_ofPure {E : Sig} {S : Type}
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q)
    (hRef : RefinesSpecOn (fun _ => True) c inv spec) {s₀ : S} (hInit : inv s₀) :
    c.unfold s₀ = Server.ofPure spec := by
  apply Server.ext
  funext hs q
  exact (hRef (c.runHistory s₀ hs) (runHistory_preserves_inv hRef hInit hs)).2 q trivial

/-- **多进程并发无干扰定理**：
    经历其他 OS 进程任意穿插请求 `noise` 后，任意纯请求 `q` 仍严格返回精确数学结论 `spec q`。 -/
theorem multi_process_non_interference {E : Sig} {S : Type} {P : E.Op → Prop}
    {c : ServerCoalg E S} {inv : S → Prop} {spec : (q : E.Op) → E.Ret q}
    (hRef : RefinesSpecOn P c inv spec) {s₀ : S} (hInit : inv s₀)
    (noise : List E.Op) (ownPrefix : List E.Op) {q : E.Op} (hP : P q) :
    ((c.unfold s₀).after noise).replyAt ownPrefix q = spec q := by
  dsimp only [Server.after, ServerCoalg.unfold]
  exact (hRef _ (runHistory_preserves_inv hRef hInit (noise ++ ownPrefix))).2 q hP

/-- 两层嵌套颜色树上的伴随合成引理：当两个 `stateColorMap` 复合后在状态纤维上逐点相等时，
    虚装备图 1 方块 `FunctorSquareCommutes` 严格交换。 -/
private def stateSquareCommutes {E : Sig} {S₁ S₂ S₃ S₄ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂}
    {c₃ : ServerCoalg E S₃} {c₄ : ServerCoalg E S₄}
    {fu : S₁ → S₂} {fv : S₃ → S₄} {ff : S₁ → S₃} {fg : S₂ → S₄}
    (u : ColorFunctor (stateColorMap E fu) (coalgCat c₁) (coalgCat c₂))
    (v : ColorFunctor (stateColorMap E fv) (coalgCat c₃) (coalgCat c₄))
    (f : ColorFunctor (stateColorMap E ff) (coalgCat c₁) (coalgCat c₃))
    (g : ColorFunctor (stateColorMap E fg) (coalgCat c₂) (coalgCat c₄))
    (hSq : ∀ s : S₁, fg (fu s) = fv (ff s)) :
    FunctorSquareCommutes u v f g where
  toFun := .mk
    (fun
      | ⟨.ctrl, _, _⟩ => ⟨.ctrl, .ctrl, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.srv,  _, _⟩ => ⟨.srv,  .srv,  ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.req,  _, _⟩ => ⟨.req,  .req,  ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.resp, _, _⟩ => ⟨.resp, .resp, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨k₁, k₂, comp⟩ => by
      cases k₁ <;> cases k₂
      · exact .base (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .ctrl .ctrl)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .srv .srv)
          (.mk (fun ⟨s, _, _⟩ => ⟨s, ff s, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨s, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hS : fu s = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hS
            exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ =>
              Sigma.ext rfl (heq_of_eq (hSq s))))))))
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .req .req)
          (.mk (fun ⟨q, _, _⟩ => ⟨q, q, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨q, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, ColorMap.id, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hQ : q = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hQ
            exact .baseOfEq _ _ rfl))
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .resp .resp)
          (.mk (fun ⟨r, _, _⟩ => ⟨r, r, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨r, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, ColorMap.id, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hR : r = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hR
            exact .baseOfEq _ _ rfl)))
  invFun := .mk
    (fun
      | ⟨.ctrl, _, _⟩ => ⟨.ctrl, .ctrl, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.srv,  _, _⟩ => ⟨.srv,  .srv,  ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.req,  _, _⟩ => ⟨.req,  .req,  ⟨⟨⟨rfl, rfl⟩⟩⟩⟩
      | ⟨.resp, _, _⟩ => ⟨.resp, .resp, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩)
    (fun ⟨k₁, k₂, comp⟩ => by
      cases k₁ <;> cases k₂
      · exact .base (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .ctrl .ctrl)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .srv .srv)
          (.mk (fun ⟨s, _, _⟩ => ⟨s, fu s, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨s, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hS : ff s = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hS
            exact .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun _ =>
              Sigma.ext rfl (heq_of_eq (hSq s).symm)))))))
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .req .req)
          (.mk (fun ⟨q, _, _⟩ => ⟨q, q, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨q, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, ColorMap.id, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hQ : q = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hQ
            exact .baseOfEq _ _ rfl))
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨hK, _⟩⟩⟩; exact Bool.noConfusion hK
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · rcases comp with ⟨⟨⟨_, hM⟩⟩⟩
        dsimp only [ColorMap.isPoint, PolyArrow.edge, Hyperedge.unary, Boundary.unit] at hM
        injection hM with _ hf; exact ServicePort.noConfusion (congrFun hf PUnit.unit)
      · exact .lifted (ColorMap.id (ServiceLiftedTree E S₁)).sub
          (ColorMap.id (ServiceLiftedTree E S₄)).sub (Hyperedge.unary .resp .resp)
          (.mk (fun ⟨r, _, _⟩ => ⟨r, r, ⟨⟨⟨rfl, rfl⟩⟩⟩⟩) (fun ⟨r, _, ⟨⟨⟨_, hMid⟩⟩⟩⟩ => by
            dsimp only [ColorMap.isPoint, ColorMap.id, pushProf, pushArrow, companion, PolyArrow.edge,
              Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hMid
            injection hMid with _ hf
            have hEq := congrFun hf PUnit.unit
            have hR : r = _ := eq_of_heq (Sigma.mk.inj hEq).2
            cases hR
            exact .baseOfEq _ _ rfl)))

/-- **图 1 虚装备交换图（缓存精化与终余代数展开严格交换）**：
    受不变式约束的缓存服务先经 `refinesToPureFunctor` 遗忘缓存再经 `ofPureFunctor` 嵌入终余代数，
    与直接沿 `unfoldFunctor` 展开到 `serverCat E` 在 `FunctorSquareCommutes` 下严格交换。 -/
def refines_commutes {E : Sig} {S : Type}
    (c : ServerCoalg E S) (inv : S → Prop) (spec : (q : E.Op) → E.Ret q)
    (hRef : RefinesSpecOn (fun _ => True) c inv spec) :
    let cInv := restrictCoalg c inv (fun s hs => (hRef s hs).1)
    FunctorSquareCommutes
      (refinesToPureFunctor c inv spec hRef)
      (coalgFunctorOfHom (c₁ := Server.coalg E) (c₂ := Server.coalg E) (f := _root_.id) (fun _ _ => ⟨rfl, rfl⟩))
      (unfoldFunctor cInv)
      (ofPureFunctor spec) :=
  let cInv := restrictCoalg c inv (fun s hs => (hRef s hs).1)
  stateSquareCommutes
    (refinesToPureFunctor c inv spec hRef)
    (coalgFunctorOfHom (c₁ := Server.coalg E) (c₂ := Server.coalg E) (f := _root_.id) (fun _ _ => ⟨rfl, rfl⟩))
    (unfoldFunctor cInv)
    (ofPureFunctor spec)
    (fun s => by
      have hU : cInv.unfold s = c.unfold s.1 := by
        apply Server.ext
        funext hs q
        have hRun : ∀ (l : List E.Op) (x : { s : S // inv s }),
            (cInv.runHistory x l).1 = c.runHistory x.1 l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons hd tl ih => intro x; exact ih ⟨(c.step x.1 hd).2, (hRef x.1 x.2).1 hd⟩
        change (c.step (cInv.runHistory s hs).1 q).1 = (c.step (c.runHistory s.1 hs) q).1
        rw [hRun hs s]
      rw [hU]
      exact (unfold_eq_ofPure c inv spec hRef s.2).symm)

/-! ### 关系式双模拟（`Proarrow` + `VirtualCell` 双向刻画与共归纳相等） -/

/-- 状态纤维上的单层颜色树与保色单步转移映射。 -/
abbrev StateTree (S : Type) : ColorTree.{0, 0} := ColorTree.mono S _root_.id

def stepStateMap {E : Sig} {S : Type} (c : ServerCoalg E S) (q : E.Op) :
    ColorMap.{0, 0} (StateTree S) (StateTree S) :=
  .color (fun s => (c.step s q).2) (fun s => .point s (c.step s q).2)

/-- 将两个不同内部实现的状态关系 `R : S₁ → S₂ → Prop` 直接编码为虚装备跨块虚箭头 `Proarrow`。 -/
def relPro {S₁ S₂ : Type} (R : S₁ → S₂ → Prop) :
    Proarrow.{0, 0} (StateTree S₁) (StateTree S₂) :=
  .mk { p : S₁ × S₂ // R p.1 p.2 } (fun ⟨⟨s₁, s₂⟩, _⟩ => .base (Hyperedge.unary s₁ s₂))

/-- 两个不同实现之间的双模拟关系 `IsBisimulation`（同请求必得同应答，且后继状态仍落在 `R` 中）。 -/
def IsBisimulation {E : Sig} {S₁ S₂ : Type}
    (c₁ : ServerCoalg E S₁) (c₂ : ServerCoalg E S₂) (R : S₁ → S₂ → Prop) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → ∀ q : E.Op,
    (c₁.step s₁ q).1 = (c₂.step s₂ q).1 ∧
    R (c₁.step s₁ q).2 (c₂.step s₂ q).2

/-- **双模拟正向构造虚装备 2-胞腔 `VirtualCell`**：
    对每条请求 `q`，`relPro R` 沿 `(step₁ q, step₂ q)` 推下仍落在 `relPro R` 中。 -/
def bisimToVirtualCell {E : Sig} {S₁ S₂ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂} {R : S₁ → S₂ → Prop}
    (hBisim : IsBisimulation c₁ c₂ R) (q : E.Op) :
    VirtualCell (stepStateMap c₁ q) (stepStateMap c₂ q) (.single (relPro R)) (relPro R) :=
  .mk
    (fun ⟨⟨s₁, s₂⟩, hR⟩ => ⟨((c₁.step s₁ q).2, (c₂.step s₂ q).2), (hBisim s₁ s₂ hR q).2⟩)
    (fun ⟨⟨_, _⟩, _⟩ => .baseOfEq _ _ rfl)

/-- **反向提取（证明 `VirtualCell` 绝非空壳）**：
    由 `relPro R` 上的 `VirtualCell` 直接提取状态转移保持关系 `R`。 -/
theorem bisimStepOfVirtualCell {E : Sig} {S₁ S₂ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂} {R : S₁ → S₂ → Prop} (q : E.Op)
    (cell : VirtualCell (stepStateMap c₁ q) (stepStateMap c₂ q) (.single (relPro R)) (relPro R)) :
    ∀ s₁ s₂, R s₁ s₂ → R (c₁.step s₁ q).2 (c₂.step s₂ q).2 := by
  cases cell with
  | mk mapK hetM =>
      intro s₁ s₂ hR
      rcases hMap : mapK ⟨(s₁, s₂), hR⟩ with ⟨⟨t₁, t₂⟩, hRt⟩
      have hEdge := PolyArrowMap.edge_eq (hetM ⟨(s₁, s₂), hR⟩)
      rw [hMap] at hEdge
      dsimp only [stepStateMap, ColorMap.mapObj, PolyArrow.edge, Hyperedge.map,
        Hyperedge.unary, Boundary.map, Boundary.unit] at hEdge
      have h1 := congrArg Prod.fst hEdge
      have h2 := congrArg Prod.snd hEdge
      injection h1 with _ hf1
      injection h2 with _ hf2
      have ht₁ : (c₁.step s₁ q).2 = t₁ := congrFun hf1 PUnit.unit
      have ht₂ : (c₂.step s₂ q).2 = t₂ := congrFun hf2 PUnit.unit
      subst ht₁
      subst ht₂
      exact hRt

/-- **共归纳等价定理**：由双模拟关系 `R` 关联的两个任意内部实现状态，展开到终余代数 `Server E` 中完全相等。 -/
theorem bisim_unfold_eq {E : Sig} {S₁ S₂ : Type}
    {c₁ : ServerCoalg E S₁} {c₂ : ServerCoalg E S₂} {R : S₁ → S₂ → Prop}
    (hBisim : IsBisimulation c₁ c₂ R) {s₁ : S₁} {s₂ : S₂} (hR : R s₁ s₂) :
    c₁.unfold s₁ = c₂.unfold s₂ := by
  apply Server.ext
  funext hs
  induction hs generalizing s₁ s₂ with
  | nil =>
      funext q
      exact (hBisim s₁ s₂ hR q).1
  | cons q₀ tail ih =>
      funext q
      exact congrFun (ih (hBisim s₁ s₂ hR q₀).2) q

end LojitaCtx.Oracle
