# Lojita System 最新版范畴式编程完整指南（LLM 可直接理解与执行版）

> **本文档定位**：Lojita System 最新一代**范畴式编程（Categorical Programming）**的权威理论与工程执行手册，面向大语言模型（LLM 智能体）与系统架构师编写。  
> 本文档与工作区 [`AGENTS.md`](./AGENTS.md)、函数式/代数式理论导论 [`COLORED_POLYCATEGORY_FP_GUIDE.md`](./COLORED_POLYCATEGORY_FP_GUIDE.md)、系统组装架构规范 [`COMPOSABLE_LOJITA_ARCHITECTURE.md`](./COMPOSABLE_LOJITA_ARCHITECTURE.md) 及所有权文档 [`Ownership/README.md`](./Ownership/README.md) 保持完全同步，完整覆盖最新落地的双机制内核 [`LojitaKernel/Kernel.lean`](./LojitaKernel/Kernel.lean)、[`LojitaKernel/Recipe.lean`](./LojitaKernel/Recipe.lean) 与 [`LojitaKernel/EquipmentProofs.lean`](./LojitaKernel/EquipmentProofs.lean)。

---

## 目录

- [第 0 章：核心世界观与四条第一性原理（LLM 必读总纲）](#第-0-章核心世界观与四条第一性原理llm-必读总纲)
- [第 1 章：工作区边界、冻结底座清单与反造轮子地图](#第-1-章工作区边界冻结底座清单与反造轮子地图)
- [第 2 章：规范有色复范畴与虚装备核心演算（`Core` / `Functor` / `Equipment`）](#第-2-章规范有色复范畴与虚装备核心演算core--functor--equipment)
- [第 3 章：机制 1 —— 纵向蓝图提升（总体清晰、细节复杂：`Lift`）](#第-3-章机制-1--纵向蓝图提升总体清晰细节复杂lift)
- [第 4 章：机制 2 —— 横向任意阶自适应叠下降（局部简单、总体复杂：`Descent`）](#第-4-章机制-2--横向任意阶自适应叠下降局部简单总体复杂descent)
- [第 5 章：NixOS 式双机制配方 `Recipe` 与逐层 `Transport`（含 Early Cutoff）](#第-5-章nixos-式双机制配方-recipe-与逐层-transport含-early-cutoff)
- [第 6 章：Dialectica 相继式、可插拔 `MathSystem`、四路故障归因与自适应并发](#第-6-章dialectica-相继式可插拔-mathsystem四路故障归因与自适应并发)
- [第 7 章：在线流式余代数、冻结 POSIX 窄腰、`Ownership` 与元/客体层相对性](#第-7-章在线流式余代数冻结-posix-窄腰ownership-与元客体层相对性)
- [第 8 章：`lojita-kerneld` 编译铁律、`-DgenCtorIdx=false` 套路与报错速修字典](#第-8-章lojita-kerneld-编译铁律-dgenctoridxfalse-套路与报错速修字典)
- [第 9 章：LLM 直接执行标准作战流程（SOP 决策树与交卷自检清单）](#第-9-章llm-直接执行标准作战流程sop-决策树与交卷自检清单)

---

## 第 0 章：核心世界观与四条第一性原理（LLM 必读总纲）

在 Lojita System 中写任何程序或做任何数学形式化前，必须彻底内化以下**四条第一性原理**。违反任意一条即退化为传统无结构代码（“Lean Slop”），无法享受范畴切消、自动继承守恒律与 NixOS 式配方搬运。

### 0.1 原理一：范畴是“世界（World）”，程序与证明永远是“嵌套保色复函子”

1. **有色复范畴 `ColoredPolycategory` 不是程序，而是“世界规约”**：
   - 在 1 层底世界（`ColoredPolycategory.mono` / `ofType`）中，每个对象的内部只是无结构的单点 `.point`。
   - **颜色（Color）**划分模块角色、数据类型分类或资源象限；**`n → m` 多箭头（Multi-Arrow）**声明所有合法程序必须遵守的**假言操作边界、因果交互接口与线性资源守恒律**。
   - 例如：某颜色若无 `1 → 2` 生成元则物理上不可复制，无 `1 → 0` 生成元则物理上不可丢弃/泄漏，无需在外部打任何散装 `Prop` 补丁。
2. **你写的每一个程序（以及每一个构造性数学证明）都是在函子空间中求点 —— 即构造嵌套保色复函子 `BundledColorFunctor E₁ E₂`**：
   - `ColorMap c₁ c₂` 逐层映射嵌套颜色骨架（数据/状态/纤维点的变换）；
   - `ColorFunctor colorMap E₁ E₂` 给出多箭头同态 `PolyArrowMap`，其边界条件 `PolyArrowMap.edge_eq` **在类型层面自动逼出递归方程、状态不变量与资源守恒**。
3. **三条绝对禁止的退化红线**：
   - **严禁退化为“黑盒裸函数 + 散装外部 `Prop` 补丁（Hilbert 式 Lean Slop）”**：禁止先写一堆无范畴结构的裸函数，再在外面贴 `∀ x y, ... → ...` 谓词补丁。
   - **严禁过早锁死 1-范畴模式函子 `F X` 或运行时 `Free` 标签树**：多进多出结构一律留在底世界 `n → m` 多箭头中，使内部纤维载体（AST、字节切片、Cayley 差分函数 `D → D`、`Cofree` 备忘录、余代数状态机）保持完全自由。
   - **严禁把在线流/常驻服务拍扁成等 EOF 的批处理函数或大段 `FreeSys.bind` 面条代码**：流式与交互协议一律建模为 `2 → 2` 零 `fuel` 余代数（`ServerCoalg` / `coalgCat` / `LoopServer` / `PosixMachine.unfold`）。

### 0.2 原理二：颜色是树（`ColorTree` = 多次纤维化与奇点迭代吹胀）

普通复范畴的颜色是平面的集合，而 Lojita 的颜色是归纳树 `ColorTree`（`.point val` | `.color O sub`）：
- **几何本质**：把一个粗粒度单点 `.point` 替换为 `.color O sub`，在代数几何与范畴论上就是**纤维化升维（Displayed Fibration）或奇点吹胀（Blow-up）**——原本坍缩在一点里无法区分的内部状态或奇点分支，被展开为一个新的内部复范畴。
- **迭代吹胀故意不压平**：“奇点吹胀里面又有奇点，再吹胀”直接对应多层嵌套的 `ColorTree`。我们知道奇点内部有精细结构，但**故意不强行压平**（除非显式在局部路径调用 `flattenOnceAt`），从而完整保护底层架构骨架不被局部细节污染。

### 0.3 原理三：求目标函子的两大正交构造机制（`Lift` 与 `Descent`）

面对复杂系统或复杂定理，目标始终是构造高层嵌套保色复函子 `BundledColorFunctor`，但复杂度来源不同，对应**两大正交构造机制**：

```mermaid
flowchart TD
  Goal["目标：构造复杂嵌套保色复函子 BundledColorFunctor"]
  Goal -->|"情形 1：总体框架清晰，局部细节复杂"| M1["机制 1：纵向蓝图提升 (Lift)"]
  Goal -->|"情形 2：各具体情况简单，总体全局复杂"| M2["机制 2：横向任意阶自适应叠下降 (Descent)"]
  M1 --> M1S["先写底层蓝图函子 f₀ : B₁ ⟶ B₂\n再经 ColoredPolycategory.lift 吹胀纤维\n提升出高层函子 g : E₁ ⟶ E₂ (FunctorSquareCommutes)"]
  M2 --> M2S["先在图册 Atlas 各碎片上写局部函子 fs i : A.patch i ⟶ D\n再验证重合区任意阶叠相容性 StackCompat\n经 glueFunctor 黏合下降为总体函子"]
  M1S --> Recipe["统一于 NixOS 式双机制配方树 Recipe (.atom / .comp / .lift / .descent)"]
  M2S --> Recipe
```

1. **机制 1（纵向提升 `Lift`：`liftTask` / `Recipe.lift`）**：
   - **适用场景**：总体架构与阶段划分清晰，但局部数据结构、性能表示（如 $O(n)$ 差分流、DP 备忘表）或协议细节复杂。
   - **做法**：先立极简底世界与可 `evalFast` 求值的 `T0` 骨架蓝图函子（目标并非停留在底层，而是以底蓝图锁定高层边界与守恒律），再 `lift` 升维写出高层嵌套保色复函子，并用 `FunctorSquareCommutes` 锁定上下层交换性。
2. **机制 2（横向下降 `Descent`：`Atlas` / `StackCompat` / `glueFunctor` / `descentTask` / `Recipe.descent`）**：
   - **适用场景**：每一类具体/局部情况各自都很简单，但情况众多、奇点交错导致总体全局极其复杂。
   - **做法**：先针对每种具体情况分别写出局部嵌套保色复函子 `fs i : BundledColorFunctor (A.patch i) D`，再通过相容性条件下降黏合为处理总体情况的单一函子。
   - **为什么相容性是“任意阶自适应叠（Adaptive $\omega$-Stack）”而非平面层（Sheaf）或固定 1-叠（1-Stack）？**
     - 相容性的直观含义是：**重合的部分绝不能被当成不同情况；同一个输入可能同时出现在多个不同碎片中，绝不能被当成不同输入而算出冲突输出**。
     - 因为我们的复范畴具有多层嵌套 `ColorTree`（奇点吹胀里又有奇点再吹胀，且不同碎片的吹胀深度可以异构），平面 0-层等式无法穿透多层纤维，固定 1-叠在二阶以上吹胀奇点处又会截断失真。
     - 在 `LojitaKernel.Kernel` 中，`StackCompat` 的粘合阶数直接由 `ColorTree` 的良基归纳深度**局部自适应决定**：在 `.point` 叶节点自动退化为 0-层严格等式；在 $k$ 层吹胀奇点处自动展开为 $k$ 层 `PolyProfunctorMap` 相干见证——**具体结构有几层，粘合条件就有几层，把无穷叠从证明负担变成了按需伸缩的精确工具**。

### 0.4 原理四：Dialectica 相继式防卡死 + 顺着 NixOS 式配方的逐层 `Transport`

1. **Dialectica 相继式（$\Gamma \vdash \Delta$ vs $\Gamma_{\text{bad}} \vdash [\bot]$）**：
   - 可计算世界与一般数学系统中，没人能静态预判一组默认前提 $\Gamma$ 与规约 $Q$ 是否存在合法函子解。单路死磕空纤维 `Sol Q = ∅` 会无限空转。
   - 因此一切开发任务都组织为二层颜色树 `TaskTree` 上的虚箭头 `SeqPro`：正向求解构造见证点（$\Gamma \vdash \Delta$），反向证伪在 Lean 4 元层证明见证纤维为空（`Points s → False`，即 $\Gamma_{\text{bad}} \vdash [\bot]$），二者由 `evalChain`（`realizes_vcomp`）切消并受 `soundness` 定理保护。
2. **顺着 NixOS 式配方树一层层 `Transport`（`LojitaKernel.Recipe`）**：
   - 当只有机制 1 时，需求演化只能沿提升塔纵向牵动；引入机制 1 + 机制 2 双机制后，每个派生函子 `DerivedFunctor` 都携带一棵声明式 NixOS 配方树 `Recipe`（`.atom`、`.comp`、`.lift`、`.descent` 任意互嵌）。
   - 当底世界、图册分片或靶范畴发生演化时，**搬运（`Transport`）不再是推倒重写，而是构造一棵与 `Recipe` 同构的 `TransportPlan` 顺着配方树逐层递归搬运**，并在未受影响的子树与跨片边界上触发零重证 **Early Cutoff**！

---

## 第 1 章：工作区边界、冻结底座清单与反造轮子地图

### 1.1 工作区物理所有权树（`lojita-slim-exp`）

- **唯一主工作区根目录**：`/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp`（分支 `refactor/canonical-slim`）
- **唯一常驻编译器端点**：`.lojita/kerneld.sock`（`TreeCAS` 仓库位于 `.lojita/cas`）

| 子树路径 | 状态 | 职责与修改权限 |
| :--- | :---: | :--- |
| `LojitaCtx/ColoredPolycategory.lean`<br>`LojitaCtx/ColoredPolycategory/{Core,Functor,Equipment}.lean` | 🟢 已冻结 | **只读 `Keep`**：全系统唯一有色复范畴、保色函子与虚装备底座 |
| `LojitaCtx/Posix/*`, `LojitaCtx/Io/*`, `LojitaCtx/Oracle/*`<br>`Lojita/*`, `LojitaDaemonNext/*`, `runtime/*` | 🟢 已冻结 | **只读 `Keep`**：7 类 `PolyOp` POSIX 窄腰、`Buf`/`FsLib`、4 指令常驻 `lojita-kerneld` 与 `TreeCAS` |
| `Ownership/*` | 🟢 已冻结 | **只读 `Keep`**：四象限资源所有权、自循环 `LoopServer`、外置 `activation.conf` 惰性激活与 `ppoll`/`-SIGKILL` 并发抢占 |
| `LojitaKernel/{Kernel,EquipmentProofs,Recipe,ComputableRefute,DaemonTransport}.lean` | 🟢 核心内核 | **双机制开发内核**：Dialectica 相继式、机制 1 `liftTask`、机制 2 任意阶叠 `Atlas`/`StackCompat`/`glueFunctor`、NixOS 式 `Recipe` 与 `TransportPlan` |
| `LojitaSys/*`, `LojitaAssembler/*` | 🔵 系统编排层 | 可插拔 `MathSystem`、作用域隔离工具目录、`Lean.*` 下游反射组装器与 `TreeCAS` `SystemClosure` |

### 1.2 反造轮子速查表（LLM 写代码前必核对）

**绝对禁止**在任何模块中重新发明平面 `List Color` 复范畴、自由电路 AST、玩具一阶 DSL/小编译器、手写 IO 循环或手写 Nix 哈希器。直接 `import` 以下现成模块：

| 你需要的能力 | 必须直接 `import` 的模块 | 直接使用的规范定义 / 定理 |
| :--- | :--- | :--- |
| 多端口超边、嵌套色树、复范畴与提升 | `LojitaCtx.ColoredPolycategory` | `Boundary`, `Hyperedge`, `ColorTree`, `PolyArrow`, `PolyProfunctor`, `ColoredPolycategory.{mono,ofType,lift,baseProjection,flattenOnceAt}`, `LiftSpec` |
| 保色映射、保色函子、虚箭头与切消 | `LojitaCtx.ColoredPolycategory` | `ColorMap`, `PolyArrowMap.{base,baseOfEq,lifted,edge_eq}`, `ColorFunctor`, `BundledColorFunctor`, `Proarrow`, `companion`, `conjoint`, `restrict`, `ProChain`, `evalChain`, `VirtualCell`, `FunctorSquareCommutes`, `ProarrowSquareCommutes` |
| 相继式切消、机制 1 `liftTask`、机制 2 任意阶叠黏合与跨片反驳 | `LojitaKernel.Kernel` | `Task`, `Sol`, `SeqPro`, `seqPro`, `realizes_vcomp`, `soundness`, `solvePro`, `refutePro`, `transportPro`, `liftTask`, `Atlas`, `codomainEnvelope`, `StackCompat`, `DescentDatum`, `glueFunctor`, `unglueFunctor`, `DescentCover.unflattened`, `glueTask`, `unliftArrowMap`, `refuteGluePro`, `descentTask`, `fanInDescentPro` |
| 任意深度交换方块判据与二维方块拼贴 | `LojitaKernel.EquipmentProofs` | `colorMap_comp_assoc`, `companionIdMap`, `companionCompEquiv`, `companionEqOfProEquiv`, `functorSquareOfColorMapEq`, `colorMapEqOfFunctorSquare`, `square_vpaste`, `square_hpaste`, `hyperedge_unary_inj` |
| NixOS 式双机制配方与逐层 `Transport` | `LojitaKernel.Recipe` | `Recipe.{atom,comp,lift,descent}`, `DerivedFunctor`, `liftEarlyCutoff`, `transportLift`, `AtlasMorphism`, `transportStackCompat`, `transportDescent`, `descentEarlyCutoff`, `transportDescentTargetStrict`, `transportDescentAtlas`, `TransportPlan`, `TransportPlan.apply`, `recipeTransportPro` |
| 可计算子范畴不可判定/连续模反驳 | `LojitaKernel.ComputableRefute` | `IsComputableFunctor`, `RefuteComputable`, `refute_halting`, `refute_rice`, `refute_all_false` |
| 广义可插拔数学系统与虚胞腔反模型反驳 | `LojitaSys.MathSystem.Base`<br>`LojitaSys.MathSystem.Proofs` | `MathSystem.{Prove,Refute,toTask}`, `PolyDeductionSystem`, `refute_by_virtual_countermodel` |
| 在线流与常驻服务余代数 | `LojitaCtx.Oracle.Base`<br>`LojitaCtx.Oracle.Coalg` | `Sig`, `ServerCoalg`, `Server`, `coalgCat`, `serverCat`, `coalgFunctorOfHom`, `unfoldFunctor`, `IsBisimulation`, `bisim_unfold_eq` |
| 冻结 POSIX 窄腰与流式帧读写 | `LojitaCtx.Posix.{Types,Program,PolyOp}`<br>`LojitaCtx.Io.{Buf,FsLib}` | `FreeSys`, `PosixMachine.{ofFree,unfold,loop,doneOr,bind,map}`, `FsLib.{readFileAll,writeFileTrunc,writeFileAtomic,readDir}`, `writeAll`, `readExact` |
| 目录所有权、并发竞速与惰性局部服务 | `Ownership.{Base,Spec,Prog,PosixFunctor}` | `ResSt`, `WireSig`, `LoopServer`, `ActivationPolicy`, `Prog.{withLocalServer,spawnWorker,awaitWorker,awaitAnyP,abortManyP}`, `posixPollAny`, `posixAbortMany` |

### 1.3 蓝图与见证物理分离铁律

每个非平凡子系统必须将**蓝图规约文件**（`*Base.lean` / `*Spec.lean`：仅含底世界、范畴签名、任务规约、函子类型与主定理声明，保持 80–200 行高可读性）与**构造见证文件**（`*Proofs.lean` / `*Impl.lean`：结构归纳证明、底层 `HEq` 消解与状态机实现细节）分文件隔离。未经形式化反驳（`: False`）批准，严禁为迎合实现而私自降低蓝图规约。

---

## 第 2 章：规范有色复范畴与虚装备核心演算（`Core` / `Functor` / `Equipment`）

### 2.1 多端口超边与颜色树（`Core.lean`）

```lean
-- 1) 索引多态端口边界（免除 List 顺序编码与人为 × 打包）
abbrev Boundary.{v, t} (X : Type t) : Type (max t (v + 1)) := (I : Type v) × (I → X)
-- 常用构造子：
-- Boundary.empty                : 0 端口 ()
-- Boundary.unit x               : 1 端口 (x)（索引类型为 PUnit）
-- Boundary.pair x y             : 2 端口 (x, y)（索引类型为 ULift Bool：⟨false⟩ ↦ x, ⟨true⟩ ↦ y）
-- Boundary.ofList xs            : 有限列表端口
-- Boundary.omega f              : 可数无穷端口 (Nat → X)

-- 2) n → m 有向超边
abbrev Hyperedge.{v, t₁, t₂} (Src : Type t₁) (Tgt : Type t₂) :=
  Boundary.{v, t₁} Src × Boundary.{v, t₂} Tgt
-- Hyperedge.unary x y           : (x) → (y)
-- Hyperedge.binary x y z        : (x, y) → (z)

-- 3) 任意深度嵌套颜色树
inductive ColorTree : Type (max (u + 1) (w + 1)) where
  | point {α : Type u} (val : α) : ColorTree
  | color (O : Type w) (sub : O → ColorTree) : ColorTree

-- 单层纯单点色树简写：.color O (fun o => .point (pt o))
def ColorTree.mono {α : Type u} (O : Type w) (pt : O → α) : ColorTree.{u, w}
```

### 2.2 多箭头、集体族与 `ColoredPolycategory.lift`

`PolyArrow` 与 `PolyProfunctor` 互归纳定义：
- `.base edge`：落到底层 `.point` 单点之间的超边；
- `.lifted edge prof`：跨色块超边 `edge`，内部携带下一层纤维对象 `FiberObj inC edge.1 → FiberObj outC edge.2` 上的 `prof : PolyProfunctor`；
- `PolyProfunctor.mk (K : Type w) (het : K → PolyArrow inC outC)`：由索引集 `K` 参数化的一族跨块多箭头（既可表达确定性函数图 `K := Input`，也可表达一对多关系或代数构造族）。

给定任意底复范畴 `B : ColoredPolycategory c`，通过 `LiftSpec B` 即可做 Displayed 纤维化升维：

```lean
structure LiftSpec {c : ColorTree.{u, w}} (B : ColoredPolycategory.{u, w} c) where
  subColor  : c.Obj → ColorTree.{u, w}
  objCat    : (o : c.Obj) → ColoredPolycategory.{u, w} (subColor o)      -- 每个底对象吹胀出的垂直子范畴
  L         : B.ArrowIdx → Type w                                        -- 每条底多箭头的水平提升分支索引
  arrowProf : (a : B.ArrowIdx) → L a →                                   -- 跨纤维水平交互 PolyProfunctor
              PolyProfunctor (fiberColor subColor (B.arrowEdge a).1)
                             (fiberColor subColor (B.arrowEdge a).2)
```

- **零 `cast` 边界对齐性质**：`(B.lift spec).arrowEdge ⟨a, l⟩` 与 `B.arrowEdge a` **定义相等（`rfl`）**！
- **自动守恒继承**：提升后的全空间经 `baseProjection` 投回底空间，底空间禁止的操作（如无复制箭头、无丢弃 `.ctrl` 箭头）在全空间自动不可达。

### 2.3 保色映射与嵌套保色复函子（`Functor.lean`）

```lean
inductive ColorMap : ColorTree.{u, w} → ColorTree.{u, w} → Type (max (u + 1) (w + 1)) where
  | point {α β : Type u} (x : α) (y : β) : ColorMap (.point x) (.point y)
  | color (mapO : O₁ → O₂) (subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))) :
      ColorMap (.color O₁ sub₁) (.color O₂ sub₂)

inductive ColorFunctor : {c₁ c₂ : ColorTree.{u, w}} → ColorMap c₁ c₂ →
    ColoredPolycategory c₁ → ColoredPolycategory c₂ → Type (max (u + 1) (w + 1)) where
  | point (x : α) (y : β) : ColorFunctor (.point x y) (.point x) (.point y)
  | color
      (fibFunctor : (o : O₁) → ColorFunctor (subMap o) (fib₁ o) (fib₂ (mapO o)))
      (mapA       : A₁ → A₂)
      (arrMap     : (a : A₁) → PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) :
      ColorFunctor (.color mapO subMap) (.color fib₁ A₁ arr₁) (.color fib₂ A₂ arr₂)

structure BundledColorFunctor (E₁ : ColoredPolycategory c₁) (E₂ : ColoredPolycategory c₂) where
  colorMap : ColorMap c₁ c₂
  functor  : ColorFunctor colorMap E₁ E₂
```

> **关键结构洞察（Early Cutoff 的数学根源）**：仔细观察 `ColorFunctor.color` 的第三个字段 `arrMap`——它的类型**只依赖下一层颜色映射 `subMap`**，完全不依赖下一层纤维内部箭头实现 `fibFunctor`！这正是第 4、5 章跨层/跨片 Early Cutoff 能够零重证成立的根本原因。

### 2.4 虚装备、零 `fuel` 切消与二维方块拼贴（`Equipment.lean` & `EquipmentProofs.lean`）

1. **虚箭头与正反伴随嵌入**：
   - `Proarrow c₁ c₂ := PolyProfunctor c₁.subColor c₂.subColor`；
   - `companion (cm : ColorMap c₁ c₂) : Proarrow c₁ c₂`（正向伴随 $f_*$，边为 `o → mapO o`）；
   - `conjoint (cm : ColorMap c₁ c₂) : Proarrow c₂ c₁`（反向余伴随 $f^*$，边为 `mapO o → o`）。
2. **笛卡尔拉回限制 `restrict`**：
   - `restrict (cm_f : ColorMap c_A c_C) (cm_g : ColorMap c_B c_D) (Q : Proarrow c_C c_D) : Proarrow c_A c_B`（即 $Q(f, g)$），自带典范笛卡尔 2-胞腔 `restrictCartCell`；
   - 多入多出复伴随 $L \dashv R$ 直接表达为 `ProEquiv (restrict L (ColorMap.id _) Hom_D) (restrict (ColorMap.id _) R Hom_C)`。
3. **零 `fuel` 虚箭头链切消 `ProChain` / `evalChain`**：
   - `vcompProf P₁ P₂` 通过 `Composable a₁ a₂`（`a₁.isLifted = a₂.isLifted ∧ a₁.edge.2 = a₂.edge.1`）直接配对消去中间边界，既实现了 Hylomorphism 去森林化，也实现了相继式逻辑的切消（Cut-Elimination）。
4. **有向 2-胞腔 `VirtualCell` 与二维交换方块 `SquareCommutes`**：
   - `VirtualCell cm_f cm_g top Q := PolyProfunctorMap cm_f.sub cm_g.sub (evalChain top) Q`（有向精化、贪心算法可靠性、抽象解释安全性与反模型反驳的统一载体）；
   - `FunctorSquareCommutes u v f g`（图 1：纯保色函子交换方块）与 `ProarrowSquareCommutes P Q f g`（图 2：关系双模拟与 Morita 桥接交换方块）。
5. **`LojitaKernel.EquipmentProofs` 提供的方块秒证工具（告别手写 `ProEquiv` 样板！）**：
   - **充要判据**：在任意嵌套 `ColorTree` 深度下，不必手工展开 `evalChain` 构造双向 `PolyProfunctorMap`！直接调用：
     ```lean
     -- 由颜色映射复合等式一步构造 FunctorSquareCommutes：
     functorSquareOfColorMapEq u v f g (hEq : cm_g.comp cm_u = cm_v.comp cm_f) : FunctorSquareCommutes u v f g
     -- 由 FunctorSquareCommutes 反向提取严格颜色映射复合等式：
     colorMapEqOfFunctorSquare (sq : FunctorSquareCommutes u v f g) : cm_g.comp cm_u = cm_v.comp cm_f
     ```
   - **二维拼贴定理**：`square_vpaste sqTop sqBot`（纵向多层 `lift` 塔拼贴）与 `square_hpaste sqL sqR`（横向流水线交换方块拼贴）；
   - **恒等对角自动保持**：`companionIdMap (cm : ColorMap c₁ c₂)` 自动给出任意保色映射保持 `companion (ColorMap.id _)` 的 `PolyProfunctorMap`。

---

## 第 3 章：机制 1 —— 纵向蓝图提升（总体清晰、细节复杂：`Lift`）

### 3.1 何时选用机制 1？

当系统的**全局数据流、模块边界与阶段划分非常清晰**，但**内部局部表示或算法细节很复杂**时（例如：编译器前端→IR→后端流水线、先写 $O(n^2)$ 列表拼接规约再精化为 $O(n)$ Cayley 差分函数 `Out → Out`、先写资源状态守恒骨架再挂载真实字节缓冲与状态机），使用机制 1。

> **核心原则**：先写底层蓝图的目的，**绝不是停留在底层，而是用底层蓝图锁定并构造出高层的嵌套保色复函子**。

### 3.2 机制 1 标准三步执行模板（100% 可经 `lojita-kerneld` 验证）

#### 第 1 步：立 1 层底世界 + 早停 `: False` 结构反驳 + 可求值 `T0` 骨架函子
不要只写空洞的类型名表！在 `T0` 同时给出一个跟踪关键可观测量（如标签平衡计数、字节长度、资源句柄数）的可求值骨架函子 `skel₀`，彻底封死 `T1` 写出返回空列表 `[]` 的退化作弊解。

#### 第 2 步：用 `LiftSpec` / `B.lift`（或直接多层 `.color`）吹胀挂载 `T1` 具体纤维
挂载真实 AST、紧凑切片或 $O(n)$ 差分函数载体，构造遗忘投影函子 `p₁ : E₁ ⟶ B₁`、`p₂ : E₂ ⟶ B₂`。

#### 第 3 步：构造高层保色函子 `upper : E₁ ⟶ E₂`，用 `functorSquareOfColorMapEq` 一步闭合 `liftTask` 与 `DerivedFunctor.ofLift`

```lean
import LojitaCtx.ColoredPolycategory
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe

namespace Guide.Mechanism1Lift
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe

-- 1) T0 底蓝图（两模式：false 常规区，true 待吹胀奇点区，含自环多箭头）
abbrev natTree : ColorTree.{0, 0} := ColorTree.mono Nat _root_.id
abbrev natCat  : ColoredPolycategory.{0, 0} natTree := ColoredPolycategory.ofType Nat PEmpty PEmpty.elim
def natMap (fn : Nat → Nat) : ColorMap natTree natTree := .color fn (fun n => .point n (fn n))
def natEndo (fn : Nat → Nat) : ColorFunctor (natMap fn) natCat natCat :=
  .color (fun n => .point n (fn n)) PEmpty.elim (fun a => PEmpty.elim a)

abbrev baseSub (b : Bool) : ColorTree.{0, 0} := ColorTree.mono PUnit (fun _ => b)
abbrev baseTree : ColorTree.{0, 0} := .color Bool baseSub
def baseB : ColoredPolycategory.{0, 0} baseTree :=
  .color (fun b => ColoredPolycategory.mono PUnit (fun _ => b) PEmpty PEmpty.elim) PUnit
    (fun _ => .lifted (Hyperedge.unary true true)
      (.mk PUnit (fun _ => .base (Hyperedge.unary ⟨PUnit.unit, PUnit.unit⟩ ⟨PUnit.unit, PUnit.unit⟩))))

-- 2) T1 吹胀空间：将底单点纤维吹胀为 Nat 纤维，水平箭头分裂为 Bool 标记的两条通道
abbrev blownTree : ColorTree.{0, 0} := .color Bool (fun _ => natTree)
def blownCat : ColoredPolycategory.{0, 0} blownTree :=
  .color (fun _ => natCat) (PUnit × Bool)
    (fun _ => .lifted (Hyperedge.unary true true)
      (.mk Nat (fun n => .base (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))

-- 遗忘投影 p : blownCat ⟶ baseB（把吹胀纤维坍缩回底单点）
def projCm : ColorMap blownTree baseTree :=
  .color _root_.id (fun b => .color (fun _ => PUnit.unit) (fun n => .point n b))

def projB : BundledColorFunctor blownCat baseB :=
  ⟨projCm, .color
    (fun b => .color (fun n => .point n b) PEmpty.elim (fun a => PEmpty.elim a))
    Prod.fst
    (fun _ => .lifted (inC₁ := fun _ => natTree) (inC₂ := baseSub)
      (outC₁ := fun _ => natTree) (outC₂ := baseSub) (f := _root_.id) (g := _root_.id)
      projCm.sub projCm.sub (Hyperedge.unary true true)
      (.mk (fun _ => PUnit.unit) (fun n => .base
        (fiberColorMap (f := _root_.id) projCm.sub (Boundary.unit true))
        (fiberColorMap (f := _root_.id) projCm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

-- 3) 高层保色复函子 upper 及一步闭合 liftTask / DerivedFunctor.ofLift
def upper : BundledColorFunctor blownCat blownCat :=
  let fn : Bool → Nat → Nat := fun b n => if b then 2 * n else n + 1
  let cm : ColorMap blownTree blownTree := .color _root_.id (fun b => natMap (fn b))
  ⟨cm, .color (fun b => natEndo (fn b)) _root_.id (fun ⟨PUnit.unit, _⟩ =>
    .lifted (inC₁ := blownTree.subColor) (inC₂ := blownTree.subColor)
      (outC₁ := blownTree.subColor) (outC₂ := blownTree.subColor)
      (f := _root_.id) (g := _root_.id) cm.sub cm.sub (Hyperedge.unary true true)
      (.mk (fn true) (fun n => .base
        (fiberColorMap cm.sub (Boundary.unit true))
        (fiberColorMap cm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

def baseBlueprint : DerivedFunctor baseB baseB := DerivedFunctor.id baseB

-- 利用 functorSquareOfColorMapEq 一行证完二层 FunctorSquareCommutes！
def upperComm : FunctorSquareCommutes upper.functor baseBlueprint.eval.functor projB.functor projB.functor :=
  functorSquareOfColorMapEq _ _ _ _ rfl

-- 既可作为 Kernel.liftTask 的闭合解 Sol，也可封装为携带构建谱系的 DerivedFunctor：
def liftedSol : Sol (liftTask (fun _ => True) projB projB baseBlueprint.eval) :=
  ⟨upper, trivial, ⟨upperComm⟩⟩

def liftedDerived : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofLift projB projB baseBlueprint upper upperComm

end Guide.Mechanism1Lift
```

---

## 第 4 章：机制 2 —— 横向任意阶自适应叠下降（局部简单、总体复杂：`Descent`）

### 4.1 何时选用机制 2？

当问题全局情况盘根错节、边界退化/奇点分支众多，难以直接写出单一全局算法或单一全局证明，但**拆分成若干局部情况（分片/图表/局部域/分类子空间）后，每一片上的嵌套保色复函子都非常清晰易写**时，使用机制 2。

### 4.2 任意阶自适应叠下降的数学机制（`LojitaKernel.Kernel`）

1. **图册 `Atlas.{u, w} I`**（[Kernel.lean#L166-L178](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp/LojitaKernel/Kernel.lean#L166-L178)）：
   ```lean
   structure Atlas.{u, w} (I : Type w) where
     sub     : I → ColorTree.{u, w}                        -- 各碎片的局部颜色树（支持异构深度，不强求压平！）
     patch   : (i : I) → ColoredPolycategory.{u, w} (sub i) -- 各局部情况的有色复范畴
     Overlap : Type w                                      -- 跨片重合关系索引
     overlap : Overlap → PolyArrow sub sub                 -- 跨片重叠多箭头（标记哪些跨片输入代表同一个对象）
   ```
   - `A.toCat : ColoredPolycategory (.color I A.sub)` 将图册直接视为一个外层由 `I` 索引的有色复范畴；反之任意外层 `.color` 复范畴均可由 `Atlas.ofCat` 无损拆成图册。
2. **靶范畴包络 `codomainEnvelope D coh`**（[Kernel.lean#L180-L189](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp/LojitaKernel/Kernel.lean#L180-L189)）：
   - 默认 `coh := companion (ColorMap.id cD)`（严格保色恒等对角：要求不同碎片对重合输入的输出在靶 `D` 的每一层吹胀纤维上严格一致）；
   - 当靶空间本身携带高阶内部同构虚箭头（如范畴等价/规范化重写群胚）时，只需将 `coh` 换为该高阶内部同构 `Proarrow cD cD`，无需修改任何定义。
3. **任意阶自适应叠相容性 `StackCompat`**（[Kernel.lean#L193-L204](file:///root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp/LojitaKernel/Kernel.lean#L193-L204)）：
   ```lean
   abbrev StackCompatOn (A : Atlas I) (coh : Proarrow cD cD) (cms : (i : I) → ColorMap (A.sub i) cD) :=
     (a : A.Overlap) →
       PolyArrowMap (f := fun _ => PUnit.unit) (g := fun _ => PUnit.unit)
         cms cms (A.overlap a) (envelopeArrow coh)

   abbrev StackCompat (A : Atlas I) (D : ColoredPolycategory cD)
       (coh : Proarrow cD cD := companion (ColorMap.id cD))
       (fs : (i : I) → BundledColorFunctor (A.patch i) D) :=
     StackCompatOn A coh (fun i => (fs i).colorMap)
   ```
   - **深度自适应**：`A.overlap a` 是 `.base` 时，`PolyArrowMap` 直接退化为 0-层端口值相等；`A.overlap a` 是 $k$ 层嵌套吹胀 `.lifted` 时，`PolyArrowMap` 自动展开 $k$ 层 `PolyProfunctorMap` 相干映射。
   - **无损黏合双射**：`glueFunctor` 与 `unglueFunctor` 在 `DescentDatum A D coh`（局部函子族 + `StackCompat`）与 `BundledColorFunctor A.toCat (codomainEnvelope D coh)` 之间构成严格互逆双射（`unglue_glue` 定义相等 `rfl`，`glue_unglue` 构造性定理）。
   - **下降覆盖 `DescentCover`**：`DescentCover.unflattened A D coh` 默认保留完整多层吹胀骨架不压平；若下游需要进一步复合压平投影或余极限折叠函子 `q : codomainEnvelope D coh ⟶ DOut`，只需传入 `⟨fun d => q.comp (glueFunctor A D coh d)⟩`。

### 4.3 机制 2 正向黏合与跨片重叠冲突 `: False` 反驳完整模板

当两个局部函子在重叠区对同一输入给出了不一致输出（把同一输入当成了不同情况）时，使用 `LojitaKernel.Kernel.unliftArrowMap` + `LojitaKernel.EquipmentProofs.hyperedge_unary_inj` 逐层剥离吹胀纤维即可在十几行内证出 `StackCompat → False`，并生成 `refuteGluePro`（`[glueTask] ⊢ [⊥]`）：

```lean
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import Guide.Mechanism1Lift

namespace Guide.Mechanism2Descent
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open Guide.Mechanism1Lift

-- 辅助构造器：给定各分支 Nat 变换生成 blownCat 自函子
def mkBlown (fn : Bool → Nat → Nat) : BundledColorFunctor blownCat blownCat :=
  let cm : ColorMap blownTree blownTree := .color _root_.id (fun b => natMap (fn b))
  ⟨cm, .color (fun b => natEndo (fn b)) _root_.id (fun ⟨PUnit.unit, _⟩ =>
    .lifted (inC₁ := blownTree.subColor) (inC₂ := blownTree.subColor)
      (outC₁ := blownTree.subColor) (outC₂ := blownTree.subColor)
      (f := _root_.id) (g := _root_.id) cm.sub cm.sub (Hyperedge.unary true true)
      (.mk (fn true) (fun n => .base
        (fiberColorMap cm.sub (Boundary.unit true))
        (fiberColorMap cm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

-- 1) 定义两碎片二层吹胀图册：碎片 false 与碎片 true 在奇点纤维 (b = true, n) 上完全重合
def overlapProf : PolyProfunctor
    (fiberColor (fun (_ : Bool) => blownTree) (Boundary.unit false))
    (fiberColor (fun (_ : Bool) => blownTree) (Boundary.unit true)) :=
  .mk Nat (fun n =>
    .lifted (Hyperedge.unary ⟨PUnit.unit, true⟩ ⟨PUnit.unit, true⟩)
      (.mk PUnit (fun _ => .base (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))

def twoPatchAtlas : Atlas.{0, 0} Bool where
  sub     := fun _ => blownTree
  patch   := fun _ => blownCat
  Overlap := PUnit
  overlap := fun _ => .lifted (Hyperedge.unary false true) overlapProf

-- 2) 正向黏合：碎片 false 来自机制 1 (.lift)，碎片 true 为局部原子函子 (.atom)，在重合区 (true, n) 均输出 2 * n
def patch1Good : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofAtom (mkBlown (fun b n => if b then 2 * n else n + 10))

def patchesGood : (i : Bool) → DerivedFunctor (twoPatchAtlas.patch i) blownCat
  | false => liftedDerived
  | true  => patch1Good

def compatGood : StackCompat twoPatchAtlas blownCat (companion (ColorMap.id blownTree))
    (fun i => (patchesGood i).eval) := fun _ =>
  let cmAll : ColorMap (.color Bool twoPatchAtlas.sub) (.color PUnit (fun _ => blownTree)) :=
    .color (fun _ => PUnit.unit) (fun i => (patchesGood i).eval.colorMap)
  let fcFalse := fiberColorMap cmAll.sub (Boundary.unit false)
  let fcTrue  := fiberColorMap cmAll.sub (Boundary.unit true)
  .lifted (inC₁ := twoPatchAtlas.sub) (inC₂ := fun _ => blownTree)
    (outC₁ := twoPatchAtlas.sub) (outC₂ := fun _ => blownTree)
    (f := fun _ => PUnit.unit) (g := fun _ => PUnit.unit) cmAll.sub cmAll.sub
    (Hyperedge.unary false true)
    (.mk (fun _ => true) (fun n =>
      .lifted fcFalse fcTrue (Hyperedge.unary ⟨PUnit.unit, true⟩ ⟨PUnit.unit, true⟩)
        (.mk (fun _ => 2 * n) (fun _ => by exact .baseOfEq _ _ rfl))))

-- 下降得到总体派生函子（外层 .descent 正交嵌套内层 .lift 与 .atom！）
def globalFunctor : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  DerivedFunctor.ofDescent twoPatchAtlas _ (DescentCover.unflattened twoPatchAtlas blownCat) patchesGood compatGood

-- 3) 负向反驳：若碎片 true 把重叠输入 (true, 1) 误算为 3（而碎片 false 算为 2），用 unliftArrowMap 逐层剥离证伪！
def fsConflict : (i : Bool) → BundledColorFunctor (twoPatchAtlas.patch i) blownCat
  | false => upper
  | true  => mkBlown (fun b n => if b then 2 * n + 1 else n + 10)

theorem refute_overlap_mismatch :
    StackCompat twoPatchAtlas blownCat (companion (ColorMap.id blownTree)) fsConflict → False := by
  intro compat
  cases unliftArrowMap (compat PUnit.unit) rfl rfl with
  | mk mapK hetM =>
    have inner := hetM 1
    have hEdge1 : Hyperedge.unary.{0, 0, 0} (uIn true) (uIn true) = Hyperedge.unary (uIn (mapK 1)) (uIn (mapK 1)) :=
      PolyArrowMap.edge_eq inner
    have hK : true = mapK 1 := congrArg Sigma.snd (hyperedge_unary_inj hEdge1).1
    rw [← hK] at inner
    cases unliftArrowMap inner rfl rfl with
    | mk mapN hetN =>
      have hEdge2 : Hyperedge.unary.{0, 0, 0} (uIn (2 : Nat)) (uIn (3 : Nat)) =
          Hyperedge.unary (uIn (mapN PUnit.unit)) (uIn (mapN PUnit.unit)) :=
        PolyArrowMap.edge_eq (hetN PUnit.unit)
      obtain ⟨h1, h2⟩ := hyperedge_unary_inj hEdge2
      exact absurd ((congrArg Sigma.snd h1).trans (congrArg Sigma.snd h2).symm) (by decide)

-- 直接生成 Dialectica 反驳相继式 [glueTask] ⊢ [⊥]
def conflictRefuteSeq : SeqPro.{1} :=
  refuteGluePro (DescentCover.unflattened twoPatchAtlas blownCat)
    (functorTask twoPatchAtlas.toCat (codomainEnvelope blownCat) (fun _ => True) (fun _ => True))
    rfl fsConflict refute_overlap_mismatch

end Guide.Mechanism2Descent
```

### 4.4 机制 2 的三种相继式协作模式

在分形多节点开发时，`LojitaKernel.Kernel` 为机制 2 提供了三种标准相继式入口：
1. **分步黏合（`glueTask` / `gluePro` / `refuteGluePro`）**：各子节点先独立交出局部函子 `fs i`，再由父节点或胶水子节点单独求解 `StackCompat A D coh fs`（若发现重叠边界契约不一致则交出 `refuteGluePro` 触发精准局部返工）。
2. **整体下降任务（`descentTask` / `descentPro`）**：将 `DescentDatum A D coh` 作为任务载体一次性验证局部规约与总体规约。
3. **并行多前提扇入切消（`patchFrontier` + `fanInDescentPro`）**：当各局部任务的 `Spec` 已经在重叠边界锁定了输入输出契约（从而由 `γ : Val (patchFrontier localTasks)` 可直接构造 `StackCompat`）时，`fanInDescentPro` 给出多前提相继式 `patchFrontier localTasks ⊢ [globalTask]`，与各并行局部闭合解 $\emptyset \vdash [\text{localTasks } i]$ 一步切消出总体解！

---

## 第 5 章：NixOS 式双机制配方 `Recipe` 与逐层 `Transport`（含 Early Cutoff）

### 5.1 核心思想：顺着 NixOS 式配方树一层层搬运

在 [`LojitaKernel/Recipe.lean`](./LojitaKernel/Recipe.lean) 中，任何复杂函子不再是一个编译完就丢失构造历史的扁平黑盒，而是携带一棵声明式派生配方树 `Recipe`（封装在 `DerivedFunctor E₁ E₂` 中）：
- `.atom f`：原子叶函子；
- `.comp r₂ r₁`：前后流水线复合；
- `.lift p₁ p₂ base upper comm`：机制 1 节点（记录底投影 `p₁, p₂`、底蓝图子配方 `base`、高层实现 `upper` 与交换见证 `comm`）；
- `.descent A coh cover patches compat`：机制 2 节点（记录图册 `A`、各局部情况的子配方族 `patches i` 与任意阶叠相容见证 `compat`）。

当需求变更、数据结构重构、图册奇点再分片或靶范畴升级时，顺着这棵 `Recipe` 树从顶向下匹配搬运：

| 配方节点与演化情形 | 对应 `LojitaKernel.Recipe` 组合子 / `TransportPlan` 构造子 | 复用与重算成本（NixOS 缓存效应） |
| :--- | :--- | :--- |
| **任意未变子树**（`Keep`） | `TransportPlan.keep r` | **$O(1)$ 零重算**（整棵子配方原样保留） |
| **机制 1 纤维内优化**（如箭头标记/快路径重构，投影颜色 `p₂ ∘ upper'` 不变） | `liftEarlyCutoff` / `TransportPlan.liftCutoff` | **纵向 Early Cutoff**：底层蓝图子配方 `base` **零改动复用** |
| **机制 1 底蓝图与全空间同步升级** | `transportLift` / `TransportPlan.lift` | 先递归搬运底子配方 `base ⇝ base'`，再沿保投影适配器 `(ε₁, ε₂)` 同步牵动高层 |
| **机制 2 片内重派生**（某碎片内部 `.lift` 或算法重构，各片 `ColorMap` 不变） | `descentEarlyCutoff` | **横向 Early Cutoff**：跨片任意阶叠胶水 `compat` **零重证直接复用**！ |
| **机制 2 靶范畴演化**（`H : DerivedFunctor D D'`） | `transportDescentTargetStrict` | 自动将 `H` 分发到各片，并由 `companionIdMap` **全自动零手工证明**推前对角叠胶水 |
| **机制 2 源图册加细 / 奇点再分片 / 弃片**（`M : AtlasMorphism A' A`） | `transportDescentAtlas` | 未变片由 `DerivedFunctor.id` 原样 `Keep`，新分片自动拉回原局部配方与叠胶水，弃片自然从 `I'` 脱落（`Drop`） |
| **机制 2 全通用跨层递归搬运**（源图册 `M` + 靶演化 `H` + 各片内部子配方递归搬运） | `transportDescent` / `TransportPlan.descent` | 允许各碎片先在各自 `.lift` / `.descent` 子树内完成深度递归搬运（无需套冗余外层 `.comp`），只要颜色映射对齐即自动重装叠胶水！ |
| **端口数发生分裂的跨粒度演化**（如 1 端口拆为 2 独立通道，$1 \neq 2$） | `Equipment.ProarrowSquareCommutes` / `restrict` | 通过虚箭头 Morita 桥接在旧单通道复范畴与新双通道复范畴之间无损搬运守恒性质 |

### 5.2 跨层 `TransportPlan` 与相继式切消完整可执行模板

```lean
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import Guide.Mechanism1Lift
import Guide.Mechanism2Descent

namespace Guide.NixRecipeTransport
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open Guide.Mechanism1Lift Guide.Mechanism2Descent

-- 构造碎片 false 上的新纤维箭头实现 upperSwapped（翻转水平箭头 Bool 通道标记，但 ColorMap 与 upper 完全相同！）
def upperSwapped : BundledColorFunctor blownCat blownCat :=
  let fn : Bool → Nat → Nat := fun b n => if b then 2 * n else n + 1
  let cm : ColorMap blownTree blownTree := .color _root_.id (fun b => natMap (fn b))
  ⟨cm, .color (fun b => natEndo (fn b)) (fun ⟨u, tag⟩ => ⟨u, !tag⟩) (fun ⟨PUnit.unit, _⟩ =>
    .lifted (inC₁ := blownTree.subColor) (inC₂ := blownTree.subColor)
      (outC₁ := blownTree.subColor) (outC₂ := blownTree.subColor)
      (f := _root_.id) (g := _root_.id) cm.sub cm.sub (Hyperedge.unary true true)
      (.mk (fn true) (fun n => .base
        (fiberColorMap cm.sub (Boundary.unit true))
        (fiberColorMap cm.sub (Boundary.unit true))
        (Hyperedge.unary ⟨PUnit.unit, n⟩ ⟨PUnit.unit, n⟩))))⟩

-- 1) 顺着 globalFunctor 的 .descent(.lift, .atom) 配方树逐层执行 TransportPlan：
--    - 碎片 false 走 .liftCutoff（复用 baseBlueprint，不重跑底蓝图）；
--    - 碎片 true 走 .keep（O(1) 截断复用 patch1Good）；
--    - 外层 .descent 自动零重证复用二层叠胶水 compatGood！
def planCutoff :
    TransportPlan globalFunctor.recipe
      twoPatchAtlas.toCat (codomainEnvelope blownCat) globalFunctor.eval.colorMap :=
  .descent compatGood (AtlasMorphism.id twoPatchAtlas) (.id blownCat) (ProEquiv.refl _).toFun
    (DescentCover.unflattened twoPatchAtlas blownCat)
    (cmPatches' := fun i => (patchesGood i).eval.colorMap)
    (fun i => match i with
      | false => .liftCutoff (p₁ := projB) (p₂ := projB) (upper := upper)
                   baseBlueprint.recipe upperComm upperSwapped rfl
      | true  => .keep patch1Good.recipe)
    (fun _ => ((ColorMap.id_comp _).trans (ColorMap.comp_id _)).symm)
    globalFunctor.eval.colorMap
    (fun _ hd => congrArg (ColorMap.color _) (funext hd))

def globalAfterCutoff : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  planCutoff.apply

-- 2) 靶端演化搬运：靶空间 blownCat 整体升级（乘 3），自动分发到所有碎片并由 companionIdMap 自动搬运叠胶水！
def targetUpgrade : DerivedFunctor blownCat blownCat :=
  DerivedFunctor.ofAtom (mkBlown (fun _ n => 3 * n))

def globalUpgraded : DerivedFunctor twoPatchAtlas.toCat (codomainEnvelope blownCat) :=
  transportDescentTargetStrict twoPatchAtlas targetUpgrade
    (DescentCover.unflattened twoPatchAtlas blownCat) patchesGood compatGood

-- 3) 桥接至 Kernel.SeqPro 相继式并与初始闭合解做 vcompProf 切消
abbrev RTask := recipeTask twoPatchAtlas.toCat (codomainEnvelope blownCat) (fun _ => True) (fun _ => True)

def initSolvePro : SeqPro.{1} := solvePro RTask ⟨globalFunctor, trivial, trivial⟩

def cutoffStepPro : SeqPro.{1} :=
  recipeTransportPro (E₁ := twoPatchAtlas.toCat) (E₂ := codomainEnvelope blownCat)
    (E'₁ := twoPatchAtlas.toCat) (E'₂ := codomainEnvelope blownCat)
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
    (fun d => ⟨d.eval.colorMap, .replace d.recipe globalAfterCutoff⟩)
    (fun _ h => h) (fun _ _ h => h)

theorem cut_eliminated_transport :
    ∃ f, Realizes (vcompProf initSolvePro cutoffStepPro) Boundary.empty (Boundary.unit RTask) f :=
  ⟨_, realizes_vcomp (realizes_seqPro _ _ _) (realizes_seqPro _ _ _)⟩

end Guide.NixRecipeTransport
```

---

## 第 6 章：Dialectica 相继式、可插拔 `MathSystem`、四路故障归因与自适应并发

### 6.1 区分“能写出命题（句法点 `Stmt`）”与“能证明命题（垂直见证点 `Points s`）”

在 [`LojitaSys/MathSystem/Base.lean`](./LojitaSys/MathSystem/Base.lean) 中，一切数学系统或计算系统统一表示为二层纤维化：
```lean
structure MathSystem.{u, v} where
  Stmt   : Type u          -- 地板层：所有合式问题/边界规约（包括假命题、独立命题、不可计算规约）
  Points : Stmt → Type v   -- 垂直纤维层：该问题之上的合法证明或可计算构造见证

abbrev MathSystem.Prove  (M : MathSystem) (s : M.Stmt) : Type v := M.Points s
abbrev MathSystem.Refute (M : MathSystem) (s : M.Stmt) : Prop   := M.Points s → False
```
- **为什么 `Refute` 必须定义为元层纤维判空 `M.Points s → False`（而不是客体系统内部的 `⊢ ¬s`）？**  
  因为在群论中“所有群都交换 $xy = yx$”既不可证，其否定 $\neg(\forall x y, xy=yx)$ 也不可证（平凡群存在，它是**独立命题**）；在线性资源系统中“丢弃 `.ctrl` 端口”甚至连否定联结词都没有！若把反驳定义为客体内部证 $\neg s$，`solve` 与 `refute` 两路都会死循环。而定义为元层纤维为空 `M.Points s → False` 后：
  1. **深嵌入复范畴演绎系统（`PolyDeductionSystem`）**：只需向任意有限反模型或守恒量域构造一条投影 `ColorMap` 与 `VirtualCell`，直接调用 [`LojitaSys/MathSystem/Proofs.lean`](./LojitaSys/MathSystem/Proofs.lean) 的万能反模型定理 **`refute_by_virtual_countermodel`** 即可一步证伪（例如把群项投到 6 元对称群 $S_3$ 证伪交换律、统计线性逻辑原子净极性计数证伪缩并律、用 `projCtrl : ServiceTree → BoolTree` 证伪泄露 `.ctrl`）。
  2. **浅嵌入可计算世界（`LojitaKernel.ComputableRefute`）**：对一阶可编码类型直接调用 `refute_halting` / `refute_rice`；对高阶流/函数输入 `(Nat → Bool) → Bool` 利用有限前缀连续模（`instComputableFunSeq`）构造前缀一致但后缀翻转的尖峰反例输入证出 `False`。

### 6.2 显式默认前提相继式与四路故障精准归因

每个被唤醒的求解节点只负责**一条带显式默认前提 $\Gamma$ 的局部相继式**，绝不做长程盲目试错。一旦发生反驳 $\Gamma_{\text{bad}} \vdash [\bot]$，按最小冲突前提集 $\Gamma_{\text{bad}}$ 确定唯一恢复动作（单调账本只增不改，修订版使用新版本号如 `task_v2`）：

| 反驳相继式形态 | 故障根因定位 | 最小代价恢复动作（复用一切无辜资产） |
| :--- | :--- | :--- |
| **`[Q] ⊢ [⊥]`**（不含上游前提 $\Gamma$） | 局部任务规约 $Q$ 自身矛盾或不可计算（如要求在线流在未读完前预知全局目录） | 上游 `T0` 与所有兄弟模块 **100% 保留不动**；将 `q_v1` 记入 `refuted`，修正局部规约后派发 `q_v2` |
| **`[P_T0_bad, Q_Lift] ⊢ [⊥]`** | 上游 `T0` 底蓝图做了无法提升的过度简化（$c_0 \notin \mathrm{Im}(p)$） | 将 `P_T0_bad` 记入 `refuted`（自动熔断依赖它的下游分支），修订 `t0_v2`；**不依赖 `P_T0_bad` 的兄弟子树零返工保留** |
| **`[glueTask] ⊢ [⊥]`**（`refuteGluePro`） | 机制 2 中两个局部情况函子在跨片重叠区对同一输入产出了冲突结果 | 仅修正重叠边界契约不一致的那一个局部碎片，用 `descentEarlyCutoff` / 重装 `StackCompat` 恢复 |
| **`[P_Cut, Q_New] ⊢ [⊥]`** | 两阶段中间切口纤维信息量不足以支撑新增需求 | 将中间切口再做一层 `lift`（或拆通道），旧下游通过遗忘投影 `F₁.comp forget`（`transportPro`）一行无损复用 |

### 6.3 置信度驱动的自适应并发（拒绝盲目双开浪费算力）

并发竞速受 `Kernel.soundness` 与进程组批抢占 `posixAbortMany`（`-SIGKILL` + `childReap` 零孤儿）保护，但**绝不在所有常规任务上盲目同时启动 `solve` 与 `refute`**：
1. **高置信度常规模块**：每个独立子模块只启动 **1 个正向 `solve` 进程**（无交模块之间通过 `parPro` 横向并行扇出）。
2. **边界存疑规约或运行期停滞（Stall）**：仅当边界本身高度存疑时才预先双开 `solve ∥ refute`；否则先单跑 `solve`，通过 `lazy:<ms>` 检查点 `LoopServer` / `ppoll` 定时非破坏性巡检——**仅当检测到 `stalled == true` 时**，保持原 `solve` 继续运行并动态补发一条平行 `refute` 探针，首个通过 `lojita-kerneld` 验章者立即抢占清理对侧进程。

---

## 第 7 章：在线流式余代数、冻结 POSIX 窄腰、`Ownership` 与元/客体层相对性

### 7.1 在线流与常驻服务 = 零 `fuel` `2 → 2` 余代数（`LojitaCtx.Oracle.Coalg`）

凡涉及流式解析（按块读入字节流立即吐出就绪帧，不等 EOF）、增量状态协议或常驻守护服务，**一律按 `2 → 2` 余代数建模**：

```lean
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg

namespace Guide.StreamCoalg
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle

-- 1) 交互签名：每吃入 1 字节，可能立即吐出一行完整帧 (some line)，或继续缓冲 (none)
abbrev LineSig : Sig where
  Op  := UInt8
  Ret := fun _ => Option (List UInt8)

-- 2) O(n²) 直观规约余代数 vs O(1) 反向栈高效实现余代数
def specCoalg : ServerCoalg LineSig (List UInt8) where
  step buf b := if b == 10 then (some buf, []) else (none, buf ++ [b])

def fastCoalg : ServerCoalg LineSig (List UInt8) where
  step rev b := if b == 10 then (some rev.reverse, []) else (none, b :: rev)

-- 3) 余代数同态直接提升为非空洞保色函子 ColorFunctor，并展开至零 fuel 终余代数 serverCat！
def fastRefinesSpec :
    ColorFunctor (stateColorMap LineSig List.reverse) (coalgCat fastCoalg) (coalgCat specCoalg) :=
  coalgFunctorOfHom fun rev b => by
    dsimp [fastCoalg, specCoalg]
    cases b == 10 with
    | true  => exact ⟨rfl, rfl⟩
    | false => exact ⟨rfl, (List.reverse_cons (a := b) (as := rev)).symm⟩

def fastToTerminal :
    ColorFunctor (stateColorMap LineSig fastCoalg.unfold) (coalgCat fastCoalg) (serverCat LineSig) :=
  unfoldFunctor fastCoalg

end Guide.StreamCoalg
```

### 7.2 冻结 POSIX 窄腰与 `Ownership` 资源所有权准则

1. **访问 Linux OS 的唯一通道**：82 个系统调用收敛为 7 类 `PolyOp`（`acquire | release | observe | mutate | getAttr | setAttr | await`），配合零 `fuel` 状态机 `PosixMachine Δ S A` 及缓冲库 `LojitaCtx.Io.{Buf,FsLib}`。
   - **重要编码铁律**：`FreeSys` 的 `do` 块只允许写**有限步、无循环的原子系统调用微序列**；凡涉及循环读写、轮询或流式推进，必须写在 `PosixMachine.unfold` / `PosixMachine.loop` 状态机层！
2. **四象限 `Ownership`（`QuadColor := { dat, res, ctrl, sharedSrv }`）**：
   - `.dat`：纯值字节（可自由复制与丢弃）；
   - `.res`：独占目录子树/文件句柄（严格单持有线性资源，并行子节点必须经 `SplitCtx` 划分无交目录切片）；
   - `.ctrl`：子进程/服务生命周期控制权（反仿射：绝不可静默丢弃泄露孤儿进程，退出前必须显式 `childReap` 或 `unmountLocalServerFree`）；
   - `.sharedSrv`：词法作用域 `Prog.withLocalServer` 挂载的自循环局部服务端点（$s \to s$，是常驻 `alwaysOn` 还是按需休眠 `lazy:<ms>` 完全由外置 `.lojita/activation.conf` 决定，双模拟等价性由 `Ownership.Spec.lazyEagerBisimCell` 保证）。

### 7.3 元层（Meta-Layer）与客体层（Object-Layer）的相对论翻转

- **元层**：当前节点会话期间在宿主机 `WorldRunner` 中**真实执行**的工具与控制脚本（如读写本节点文件、调用 `lojita-kerneld`、父节点唤醒/竞速子节点）。
- **客体层**：当前节点在 `src/*.lean` 中编写的目标交付代码。由于 `FreeSys`、`PosixMachine` 与 `Ownership.Prog` 全是 100% 纯构造性归纳/余归纳数学对象，**哪怕你正在编写一个重度操作 Socket、文件系统与多进程的操作系统级程序，在开发与验证阶段它依然是 100% 纯静态数学数据**（通过 `lojita-kerneld` 的 `checkModule` 验章与 `evalFast` 纯内存模拟，无需在本节点宿主机裸跑未验章二进制！）。
- 当父节点把一个 `PosixMachine` 模块分包给纯叶求解子节点时，POSIX 原语从父节点的“可执行元层能力”自动翻转为子节点的“只写不跑的客体层形式代码”，彻底杜绝越权逃逸。

---

## 第 8 章：`lojita-kerneld` 编译铁律、`-DgenCtorIdx=false` 套路与报错速修字典

> **本章是 LLM 一次编译通过（零返工）的关键生命线。向 `lojita-kerneld` 提交任何 `.lean` 模块前必须逐条遵守！**

### 8.1 `lojita-kerneld` 模块语法分流铁律（`SyntaxTriage`）

1. **严格单层模块外壳**：
   - 文件顶部只能是连续的 `import ...` 语句（允许普通块注释 `/- ... -/`，**严禁使用模块文档注释 `/-! ... -/`**，且在 `agy_ownership_run` 内联代码中 `import` 后直接写 `namespace`）；
   - 紧接着**唯一一个**顶层 `namespace <ModName>`，文件末尾以 `end <ModName>` 收尾；
   - **严禁嵌套内层 `namespace Foo ... end Foo`**（会报 `unsupportedCommand: Lean.Parser.Command.namespace`）；需要分组命名请直接写带点的声明名 `def MyType.foo ...`；
   - **严禁顶层 `universe u w` 命令**（会报 `unsupportedCommand: Lean.Parser.Command.universe`）；宇宙多态参数一律挂在单个声明名后：`def myDef.{u, w} ...`；
   - **严禁使用保留根命名空间前缀**：顶层 `namespace` 首段不得为 `Lojita`（注意：`LojitaKernel`、`LojitaSys` 合法，单独 `Lojita.*` 保留给底层内核）、`Lean`、`Lake`、`System`、`Std`、`IO`、`Test`、`Main`。测试模块请命名为 `namespace LojitaKernel.TestXxx` 或项目业务命名空间。
2. **纯净度与直接导入闭包**：
   - **绝对禁止**：`sorry`、`admit`、`axiom`、`partial`、`unsafe`、`noncomputable`、`IO.*`、`#eval`、`#check`、`#print`、自定义 `macro`/`syntax`/`elab`、独立行 `deriving instance ...`；
   - `deriving Repr, DecidableEq, Inhabited` 必须内联挂在 `inductive`/`structure` 末尾；对**嵌套递归或互递归 AST**（如含 `List Expr` 字段），只挂 `deriving Inhabited` 并手写结构相等函数（避免编译器生成 `._unsafe_rec` 被 `AxiomGuard` 拦截）；
   - **禁止裸写 `import Mathlib`**（会导致全量加载超时/OOM）；需要静态编译为轻量 ELF（`~7 MB` `canSlimLink`）的可执行模块保持**零 `Mathlib.*`、零 `Lean.*` 导入**；凡直接引用了某模块的定义或构造子，必须显式 `import` 该具体模块。
3. **`PosixMachine` 顶层类型签名规范**：
   - 顶层 `def app` 切勿写成 `def app : PosixMachine CoreCaps _ UInt32 := ...`（顶层类型里的 `_` 占位符无法合一复杂状态积类型）；**直接省略返回类型标注写 `def app := ...` 让 Lean 自动推导状态类型 `S`**，或用显式 `abbrev State := ...` 命名状态类型。
   - 拼接两个状态类型不同（$S_1 \neq S_2$）的 `PosixMachine` 分支时，使用 `PosixMachine.doneOr` 或和状态 `S₁ ⊕ S₂`（`eitherMachine`）。

### 8.2 `-DgenCtorIdx=false` 索引族消解标准套路

`LojitaCtx` 编译时开启了 `-DgenCtorIdx=false` 以极致瘦身静态二进制，因此 `ColorTree`、`ColoredPolycategory`、`ColorMap`、`PolyArrow`、`PolyArrowMap`、`ColorFunctor` **均没有 `.ctorIdx` 与 `.noConfusion`**！

1. **千万不要直接对指标已具象化的依赖类型做构造子区分 `cases`**：
   - 错误写法：已知 `F : ColorFunctor badCm DocBase HtmlBase`，直接 `cases F` 会触发 `mkNoConfusion: Missing ColorTree.ctorIdx`！
   - **正确标准套路**：
     - **剥离 `.lifted` 层 `PolyArrowMap`**：直接调用内核现成组合子 **`LojitaKernel.Kernel.unliftArrowMap am rfl rfl`**（无需自己写 `cases`）！
     - **消解一般 `ColorFunctor`**（泛化指标 + `isColor` 判别 + `ColorTree.color_inj`）：
       ```lean
       private theorem elimFunctor {c₁ c₂ : ColorTree.{0, 0}} {cm : ColorMap c₁ c₂}
           {E₁ : ColoredPolycategory c₁} {E₂ : ColoredPolycategory c₂} (F : ColorFunctor cm E₁ E₂)
           (h₁ : c₁ = .color O₁ sub₁) (h₂ : c₂ = .color O₂ sub₂) ... : Goal := by
         cases F with
         | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor h₁)
         | color fibF mapA arrM =>
           obtain ⟨hO₁, hs₁⟩ := ColorTree.color_inj h₁
           obtain ⟨hO₂, hs₂⟩ := ColorTree.color_inj h₂
           cases hO₁; cases eq_of_heq hs₁; cases hO₂; cases eq_of_heq hs₂
           ...
       ```
2. **带 `termination_by structural` 的递归定义切勿把递归调用包进 `by cases hEq` 策略块内**：
   - 仿照 `Functor.lean` 的 `stepColor` + `compAux` 模式：把 `cases` / `ColorTree.color_inj` 抽到非递归辅助函数 `stepColor ... (ih : ...)` 中，主递归函数保持纯项模式 `match c₁, c₂, cm₁ with`，即可 100% 通过结构递归检查。

### 8.3 常见 `lojita-kerneld` 报错字符串 $\to$ 一行速修字典

| 报错关键词（`DETAIL`） | 根本原因 | 一行精确修复方案 |
| :--- | :--- | :--- |
| `unsupportedCommand: Lean.Parser.Command.universe` | 文件顶层写了 `universe u w` | 删掉 `universe` 行，改为声明级 `def foo.{u, w}` |
| `unsupportedCommand: Lean.Parser.Command.namespace` | 顶层 `namespace` 内又嵌套了子 `namespace` | 删掉内层 `namespace X ... end X`，函数名直接写 `def X.bar` |
| `forbiddenNamespace: Test.Xxx` | 使用了保留根前缀 `Test`/`Lojita`/`Lean`/`Std`/`Main` | 改用允许的项目前缀，如 `namespace LojitaKernel.TestXxx` |
| `mkNoConfusion: Missing ...ColorTree.ctorIdx` 或 `...PolyArrow.ctorIdx` | 对固定构造子指标的 `ColorFunctor` / `PolyArrowMap` 直接做了 `cases` | 对 `PolyArrowMap` 调 `unliftArrowMap am rfl rfl`；对 `ColorFunctor` 先泛化 `c₁ c₂` 指标再用 `Bool.noConfusion (congrArg ColorTree.isColor h)` + `ColorTree.color_inj` |
| `Application type mismatch ... ColorTree.Obj (?m.xx ...)` 在 `.lifted` 或 `fiberColorMap` 处 | 颜色族是常函数 `fun _ => natTree`，高阶统一解不出隐式参数 `inC₁`/`inC₂` | 在 `.lifted` 上显式传 `(inC₁ := ...) (inC₂ := ...) (outC₁ := ...) (outC₂ := ...)`，或把保色映射捆成 `cm : ColorMap ...` 后传 `cm.sub` |
| `PolyArrowMap.baseOfEq ... (PolyArrow.base ?m.xx)` | 项模式直接写 `.baseOfEq _ _ rfl` 时 `rfl` 先于目标类型合一 | 改写为 `(by exact .baseOfEq _ _ rfl)`，让目标类型先锁定两端超边再验 `rfl` |
| `invalid '▸' notation ... StackCompat` | `StackCompat` 是 `abbrev`，`▸` 宏未展开表层缩写 | 写 `show StackCompatOn A coh (fun i => (fs' i).colorMap) from (funext hCm).symm ▸ compat` |
| `Tactic 'cases'tag` 顺序颠倒（`match false with` 出现在第一分支） | `Bool` 构造子顺序为 `false` 在前、`true` 在后，用匿名 `·` 易写反 | 永远显式写出 `cases b with \| true => ... \| false => ...` |
| `failed to infer structural recursion` | 递归调用出现在 `by cases hEq` 产生的 `Eq.rec` 内部 | 拆出非递归 `stepColor (ih : ...)` 辅助函数，主函数保持纯项模式 `match` |
| `Boundary.pair` 上的 `.baseOfEq` 提示函数不等 | `Boundary.pair` 索引类型为 `ULift Bool`，两端映射函数需外延相等 | 用 `Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun \| ⟨false⟩ => rfl \| ⟨true⟩ => rfl))) rfl` |
| `Boundary.empty` 上的 `.baseOfEq` 提示函数不等 | 空边界 `PEmpty → X` 的两个不同表达式未自动外延相等 | 用 `Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun i => PEmpty.elim i))) rfl` |
| `AxiomGuard` 报 `._unsafe_rec` | 嵌套递归归纳类型挂了 `deriving DecidableEq` / `BEq` | 只挂 `deriving Inhabited`，手写结构递归 `eqXxx : T → T → Bool` |

---

## 第 9 章：LLM 直接执行标准作战流程（SOP 决策树与交卷自检清单）

当 LLM 接收到任何新的编程、算法优化、系统协议开发或形式化数学任务时，**严格按以下 6 步 SOP 执行**（在 `agy_host` 下全程使用内置文件工具 + `lojita_sys` MCP 工具，严禁冷启动 `lean`/`lake`/`cc`）：

### 9.1 六步执行 SOP 决策树

1. **第 1 步（问题诊断与机制选型）**：
   - 先问：**目标函子的复杂度在哪里？**
     - 若**总体阶段清晰、局部数据表示或性能复杂** $\implies$ 主框架选 **机制 1（`Lift`）**；
     - 若**具体子情况各自简单、全局分支与奇点耦合复杂** $\implies$ 主框架选 **机制 2（`Atlas` + `StackCompat` + `Descent`）**；
     - 若**兼而有之**（例如全局按奇点分片，而关键碎片内部又需从骨架蓝图提升出高效数据结构或流式余代数） $\implies$ 直接用 **`LojitaKernel.Recipe` 正交嵌套 `.descent` 与 `.lift`**！
     - 若涉及**在线流 / 常驻交互协议** $\implies$ 纤维层直接挂载 `LojitaCtx.Oracle.Coalg`（`ServerCoalg` / `coalgCat`）或 `Ownership.LoopServer`。
2. **第 2 步（立蓝图文件 `*Base.lean` / `*Spec.lean` 并验章）**：
   - 定义无 AST 的 1 层底世界（`ColoredPolycategory.mono` / `ofType`）或异构图册 `Atlas`；
   - 写出至少 1 条 `: False` 早停结构反驳或重叠冲突反驳定理（确认世界规约非退化真门禁）以及可求值 `T0` 骨架函子；
   - 调用 `agy_verify_mod({ file: "...Spec.lean" })`（自动解析本地 `import` DAG！）拿到 `OK mod=... snap=...`，并用 `agy_eval_closed` 对闭项观测样本做 `evalFast` 快检。
3. **第 3 步（写构造见证与实现文件 `*Impl.lean` / `*Proofs.lean`）**：
   - 构造 `T1+` 提升纤维、`ColorFunctor`、`FunctorSquareCommutes`（优先用 `functorSquareOfColorMapEq`）及/或各局部碎片函子与任意阶叠相容见证 `StackCompat`；
   - 封装为 `DerivedFunctor`（携带完整 `Recipe` 谱系），并导出 `Sol` / `SeqPro` 相继式见证；
   - 调用 `agy_verify_mod({ file: "...Impl.lean" })` 验章；若发现规约本身不可行，立即切换构造 `: False` 反驳模块并调 `agy_verify_refute` 按第 6.2 节四路归因精准回退最小冲突前提。
4. **第 4 步（接入可执行入口与静态 ELF 签章实跑，仅限需落盘运行的系统任务）**：
   - 在 `Main.lean` 中**直接 `import` 并调用已验证的 `DerivedFunctor` / `ServerCoalg` 核心逻辑**（严禁在 CLI 外壳里绕过范畴函子重写一套裸业务逻辑！）；
   - 调用 `agy_build_exe({ mainFile: "...Main.lean", outBin: ".lojita/..." })` 铸造 `ExeSeal` 静态 ELF，再通过 `agy_exe_run` / `agy_prog_exec` 实跑验收。
5. **第 5 步（需求迭代走 `TransportPlan` 与 Early Cutoff）**：
   - 后续修改或扩展需求时，先对照既有 `Recipe` 树列出每个节点的 `Keep / LiftCutoff / Lift / Descent` 搬运计划，写出 `TransportPlan` 复用一切未变底蓝图、未变局部碎片与未变 `StackCompat` 叠胶水；废弃旧文件同步清理零残留。
6. **第 6 步（工作区卫生核验收口）**：
   - 调用 `agy_git({ action: "status" })` 与 `agy_git({ action: "diffStat" })` 核验冻结层（`LojitaCtx/*`、`Ownership/*`、`Lojita/*`）零越界修改、零临时垃圾文件、零孤儿后台进程。

### 9.2 LLM 交卷前 10 项强制自检清单

- [ ] **1. 真范畴编程**：核心逻辑是否真正定义为 `ColoredPolycategory` 世界之间的 `ColorFunctor` / `BundledColorFunctor` / `DerivedFunctor`（而非裸函数 + 散装 `Prop`）？
- [ ] **2. 蓝图与见证分离**：规约蓝图文件是否控制在百行级高可读性，未掺杂冗长底层证明胶水？
- [ ] **3. 非退化门禁**：`T0` 骨架或图册是否包含真实可区分的观测不变量及 `: False` 反驳见证（排除了返回空值 `[]` 的退化实现）？
- [ ] **4. 双机制恰当选型**：纵向抽象与实现分离用了机制 1（`.lift` + `functorSquareOfColorMapEq`），横向分类/奇点分片黏合用了机制 2（`Atlas` + `StackCompat` + `.descent`），且多层吹胀奇点未被粗暴压平破坏结构？
- [ ] **5. 配方谱系完整**：最终函子是否保留了 `Recipe`（`DerivedFunctor`），支持后续 `TransportPlan` 逐层搬运与 Early Cutoff？
- [ ] **6. 零人造 `fuel`**：流式 I/O 与常驻交互是否全部采用 `ServerCoalg` / `LoopServer` / `PosixMachine.unfold`，无硬编码 `fuel` 截断、无等 EOF 批处理退化？
- [ ] **7. 零造轮子与封闭世界**：零私自重造复范畴/IO/进程/小编译器，可执行路径零 `Mathlib.*` 与零 `Lean.*` 污染？
- [ ] **8. `SyntaxTriage` 与零公理合规**：单层顶层 `namespace`、无顶层 `universe` 命令、无 `/-! -/`、无保留根命名空间、零 `sorry`/`partial`/`unsafe`/`noncomputable`/`IO.*`？
- [ ] **9. 常驻 `lojita-kerneld` 全绿验章**：所有新增/修改 `.lean` 模块是否均已通过 `agy_verify_mod`（及可执行入口 `agy_build_exe`）获得真实 `ModSeal` / `ExeSeal`？
- [ ] **10. 工作区洁净**：冻结底座零改动、临时文件与子进程全部归零？
