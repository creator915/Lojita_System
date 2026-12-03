# Lojita System 范畴式编程规范与清创瘦身边界指南

> **本文档定位**：新开对话的**首要架构准则与上下文入口**。规定 Lojita System 的范畴式编程核心范式、已确立的规范数学结构、标准开发流程，以及当前工作区 [`lojita-clean-next`](./) 的新老代码处置边界。  
> **注意**：根目录下的旧版 [`AGENTS.md`](./AGENTS.md) 仍包含过渡期的 6 指令旧协议描述与旧仓库路径，若与本文档冲突，**一律以本文档为准**（并在阶段 2 完成后同步更新 `AGENTS.md`）。

---

## 一、工作区定位与三条工程铁律

1. **物理隔离铁律**：
   - 当前开发锁定在独立工作区 `/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next`（分支 `refactor/canonical-slim`），使用本目录私有的 `.lake`、`.lojita/kerneld.sock` 与 `.lojita/cas`。
   - **严禁触碰或编译**原目录 `../lojita-posix-next`、`../../Lojita_System`、`../CodeTransport` 及 `../worktrees/*`。
2. **蓝图与见证物理分离铁律（掌控力保障）**：
   - 每个模块必须将**蓝图规约层**（`Cat` / `Spec`：仅含范畴签名、类型规约、函子类型与主定理命题，保持百行级高可读性）与**构造见证层**（`Impl` / `Proofs`：长归纳证明、编解码细节与底层胶水）分文件隔离。
   - **架构师只审阅并冻结蓝图规约层**（全底座合计控制在 ~2,000–2,600 行）；未经形式化反驳（Dialectica `: False`）批准，严禁为迁就证明或实现而私自篡改蓝图定义。
3. **基础设施自举检验铁律（Dogfooding）**：
   - 底层设施建好一层，必须在下一层真实开发中立即投入使用：用冻结的 IO 层承载 `Ownership`；用瘦身定型后的常驻 `lojita-kerneld` 检验和静态编译后续产出的**全部**客体层 Lean 4 模块（禁止退回每次冷启动 `lean` CLI 单跑）；用范畴式机制（蓝图 `Lift`、Dialectica 正反门禁、横向 `Transport`）直接组织本次重构返工。

---

## 二、范畴式编程核心思想与已确立的规范结构

### 2.1 唯一规范复范畴编码（以 [`LojitaCtx/ColoredPolycategory.lean`](./LojitaCtx/ColoredPolycategory.lean) 为唯一标准）

全系统共享**唯一一份**标准有色复范畴、保色函子、保色 Poly-Profunctor、交换图与虚装备底座（纯 Lean 4 `Init` 零外部依赖，通过 G1 纯净度门禁），**严禁任何业务模块再私自重定义平面 `List Color` 复范畴或私有 `PolyFunctor`**：

1. **索引多态边界与单色特例（接线律归于具体构造子）**（[`Core.lean`](./LojitaCtx/ColoredPolycategory/Core.lean)）：
   - 端口族直接采用标准依赖和 `Boundary X := (I : Type v) × (I → X)`，对索引类型 `I` 完全多态（兼容 `PEmpty`/`PUnit`/`Fin n`、`Nat` ($\omega$) 与任意序数）；
   - 有向超边为依赖和二元组 `Hyperedge Src Tgt := Boundary Src × Boundary Tgt`。单点无内部结构，同边界单点多箭头天然重合，无需额外“全交换”命题公理；
   - 全系统仅设唯一复范畴类型 `ColoredPolycategory`；单色复范畴即其 1 层纯单点构造子 `ColoredPolycategory.mono`（接线律仅存于具体多箭头构造子，不写死在结构中）。
2. **颜色树、有色复范畴与 Displayed 提升 `lift`（支持任意层“色里又有色”）**（[`Core.lean`](./LojitaCtx/ColoredPolycategory/Core.lean)）：
   - `ColorTree`（`.point` / `.color O sub`）刻画 Displayed Category（`p : E → B`）的任意层嵌套拼接骨架；
   - `ColoredPolycategory c` 为按颜色树索引的归纳类型：普通单点对象间多箭头为 `.base`（依赖和二元组），涉及色块对象时为 `.lifted`（携带按纤维颜色索引的 `PolyProfunctor` 集体）；
   - `ColoredPolycategory.lift` 与 `LiftSpec` 直接将任意底 `ColoredPolycategory` 的对象提升为子有色复范畴、底多箭头提升为 `PolyProfunctor` 族，`baseProjection` 将全空间 `E` 投回本层纯单点 `ColoredPolycategory`。
3. **保色映射、保色函子与保色 Poly-Profunctor**（[`Functor.lean`](./LojitaCtx/ColoredPolycategory/Functor.lean)）：
   - `ColorMap` 逐层保持嵌套颜色树结构，向上提升为多箭头态射 `PolyArrowMap`、`PolyProfunctorMap` 与完整保色函子 `ColorFunctor`（及打包形式 `BundledColorFunctor`），均具备恒等与复合闭性；
   - 两个有色复范畴之间的跨块虚箭头统一定义为 `Proarrow c₁ c₂` / `ColorPolyProfunctor E₁ E₂`。
4. **虚装备（Virtual Equipment）与统一交换图判定**（[`Equipment.lean`](./LojitaCtx/ColoredPolycategory/Equipment.lean)）：
   - 伴随嵌入 `companion`（`f_*`）与余伴随嵌入 `conjoint`（`f^*`）把任意保色映射/保色函子嵌入为正反向虚箭头；
   - 笛卡尔拉回限制 `restrictProf` / `restrict`（`Q(f, g)`）附带典范笛卡尔 2-胞腔 `restrictCartCell`；
   - `vcompProf` / `ProChain` / `evalChain` 给出任意长度虚箭头链的虚拟复合，`VirtualCell` 表达有向 Lax 多胞腔，`SquareCommutes`（及特化 `FunctorSquareCommutes`、`ProarrowSquareCommutes`、`CartesianSquare`）统一判定纯函子交换图（图 1）、虚箭头交换图（图 2）与任意元虚装备交换图。
5. **不动点与余代数纪律（零人造 `fuel`）**：
   - 有限步必停机搜索对应幂等稳定化 `f^(n+1)(x₀) = f^n(x₀)`；
   - 反应式流式 I/O 与常驻服务统一采用终余代数最大不动点 `νF`（如 `PosixMachine`、`Server`），**严禁在纯协议或流读写中硬塞人造递归计数器 `fuel`**。

### 2.2 已规范化的底层领域契约

- **OS 桥接窄腰（7 类 `PolyOp` + 余代数 `Buf`）**：
  - [`LojitaCtx/Posix/PolyOp.lean`](./LojitaCtx/Posix/PolyOp.lean) 将 82 个 Linux `SysOp` 无逃逸分解为 7 类态射：`Acquire`（获取句柄）、`Release`（释放收缩）、`Observe`（观测状态）、`Mutate`（受控变更）、`GetAttr`（纯只读幂等属性）、`SetAttr`（设置属性）、`Await`（阻塞/轮询等待），配合 [`LojitaCtx/Io/Buf.lean`](./LojitaCtx/Io/Buf.lean) 构成封闭 Lean 4 世界连接 Linux OS 的唯一受验通道。
- **所有权与调度四象限分层（`Ownership` 端口模型）**：
  - `.dat`（笛卡尔纯数据/哈希/印章，可自由复制 `1 → 2` 与丢弃 `1 → 0`）；
  - `.res`（静态 VFS 目录/文件命名空间槽位，反仿射严格线性，仅允许显式无交拆分 `split` 与合并 `join`）；
  - `.ctrl`（活跃子进程 `pidfd`+IPC 生命周期控制权，反仿射严格线性，必须显式 `stop`/`await`/`abort` 回收归还为 `.res`，实现内存与孤儿进程严格归零）；
  - `.sharedSrv`（共享服务客户端调用句柄，与所有权 `.ctrl` 解耦：客户端可复制/丢弃并发起 `call`，但**绝无 `stop` 关停权限**；根常驻服务将 `.ctrl` 留在系统外部，仅向内暴露 `.sharedSrv`）。
- **最小编译器 TCB 准则**：
  - `Lojita/Kernel` 与根常驻进程 `lojita-kerneld` **只履行编译器本职**：① 在进入 Lean 4 原生内核规约前通过薄分流层拦截物理内存/栈/WHNF 爆炸及未审公理（零 `sorry`/`unsafe`/非法 `extern`）；② 常驻预热 `Init + Std + LojitaCtx`，检验普通 Lean 模块并编译签发静态 ELF 印章。
  - **严禁在编译器层内置上层业务语义**（规约满足、提升合法性、`: False` 反驳均直接表达为普通 Lean 4 模块的类型与定理，交由标准类型检查完成）。

---

## 三、范畴式编程标准五步工作流

开发或返工任何子系统时，统一遵循以下五步闭环：

1. **立底世界 `T0` 与 Dialectica 正反门禁**：
   先在极简 1 层纯单点 `ColoredPolycategory`（`ColoredPolycategory.mono`）上定义原子操作与资源/权限守恒律，并给出证明（包括**正向可达电路**与**非法越权 `: False` 反驳定理**，例如证明客户端不可能关停根服务、`.ctrl` 不可能静默丢弃）。
2. **`ColoredPolycategory.lift` 升维写出百行级 `Spec` 蓝图**：
   通过 `LiftSpec` / `ColoredPolycategory.lift` 将 `T0` 的点值升格为复范畴（一个点对应一个颜色/色块，即 `ColorTree` 节点，支持多层嵌套），将底多箭头升格为跨块 `PolyProfunctor` 族；利用 `baseProjection` 投回底空间自动继承 `T0` 守恒律，锁定 `Spec` 蓝图文件。
3. **构造保色函子降维并证交换图/切消律**：
   先向纯指称模型构造保色函子（`ColorFunctor`）并用虚装备 `SquareCommutes` / `VirtualCell` 验证交换图与零 `fuel` 切消（Cut-Elimination）定律，再向 `PosixMachine`（`PolyOp` + `Buf`）构造保色执行函子。
4. **交由常驻 `lojita-kerneld` 验题与静态编译自举**：
   客体代码仅允许 `import LojitaCtx.*`，一律提交给本工作区常驻 `lojita-kerneld` 完成防爆分流检验、G1 纯净度审计及静态 Linux ELF 编译实跑。
5. **用横向搬运（`Transport`）组织返工与演进**：
   需求调整或返工时，先画模块接口搬运表：接口未受波及的子树标记 **`Keep`（原封不动复用）**，废弃旧设计标记 **`Drop`（`c ⇝ ⊥` 清除）**，仅对受影响边界做 **`Lift / Split` 重写**，杜绝无边界混改。

---

## 四、当前代码库新老边界总表（Keep / Canonicalize / Slim / Drop）

| 处置分类 | 涉及路径 | 现状定性与处置准则 |
| :--- | :--- | :--- |
| **🟢 冻结保留**<br>(`Keep`) | `LojitaCtx/Posix/*` (37 文件)<br>`LojitaCtx/Io/*` (19 文件)<br>`Lojita/Runtime/*`, `Lojita/Sandbox/*`<br>`Lojita/Store/TreeCAS*`, `runtime/*.c`<br>`test-g1..g5*.sh`, `Test/Posix*`, `Test/G1*` | **已通过大规模真机差分与沙箱红队验证的新底座，保持只读不改**。<br>*(注：`LojitaCtx/Utf8.lean`、`CharClass.lean`、`Terminal.lean` 与 `Lojita/Store/SExpr.lean` 虽源自旧版，但仍被新内核或 TTY 层干净复用，予以保留；`Test/Fixtures/*` 作为防爆历史回归语料保留。)* |
| **🔵 规范入库**<br>(`Canonicalize`) | [`LojitaCtx/ColoredPolycategory.lean`](./LojitaCtx/ColoredPolycategory.lean)<br>`LojitaCtx/ColoredPolycategory/{Core,Functor,Equipment}.lean`<br>[`Test/ColoredPolycategory.lean`](./Test/ColoredPolycategory.lean)<br>[`Ownership/*`](./Ownership/) *(12 文件，未跟踪)* | 1. **`LojitaCtx.ColoredPolycategory`**：已按“核心层 `Core` / 保色函子层 `Functor` / 虚装备与交换图层 `Equipment`”拆入 `LojitaCtx` 并附验证集 `Test/ColoredPolycategory.lean`，确立全仓唯一复范畴底座。<br>2. **`Ownership/*`**：**Keep** 其底层的 POSIX 回收与 VFS 隔离定律（`PosixLaws.lean` 等），将其顶层复范畴从过渡期 `Oracle/PolyCat` **返工对齐至标准 `LojitaCtx.ColoredPolycategory` + `ColoredPolycategory.lift`**，经新版 `lojita-kerneld` 自举编译实跑后正式 Git 入库。 |
| **🟡 削权瘦身**<br>(`Slim & Re-scope`) | `Lojita/Kernel/*` + `runtime/cbits/eval_guard.cpp`<br>`Lojita/Oracle/*`<br>`LojitaCtx/Oracle/*`<br>[`AGENTS.md`](./AGENTS.md) | **混入了老版 v9 越界业务设计的混合区（计划从 ~5,790 行压缩至 ~2,000 行）**：<br>- **保留**：C++ heartbeat/内存守卫、公理审计 `AxiomGuard`、AST/宏展开防爆筛查（`SyntaxTriage` 核心段 + `ElabGuard`）、静态 ELF 编译 `CompileGuard`（及可选独立闭项求值工具 `GroundEval`）。<br>- **剥离清除**：`Driver.lean` 中的 `checkRefutation`/`checkConditionalGlue`/`satisfies`、675 行影子模块对比器 `SafeCompare.lean`、无用的 `SemGraph` 图提取器、`SyntaxTriage.lean` 尾部的 v9 信封强约束与 7 个零调用 AST 改名函数。<br>- **重写常驻协议**：废除过渡期平面 `LojitaCtx/Oracle/PolyCat.lean` 与旧 6 指令协议，用标准 `LojitaCtx.ColoredPolycategory` 重建极简常驻编译器服务（仅含模块检验、静态编译与印章核验），并同步更新 `AGENTS.md`。 |
| **🔴 彻底清除**<br>(`Drop: c ⇝ ⊥`) | `LojitaCtx/Clock.lean`<br>`LojitaCtx/WebOperad.lean`<br>`LojitaCtx/TranscodeCategory.lean`<br>`LojitaCtx/Countermodel.lean`<br>`LojitaCtx/Taboo.lean`<br>`LojitaCtx/PolyTransport.lean`<br>`LojitaCtx/Filter.lean`<br>`LojitaCtx/FuzzGen.lean`<br>`LojitaCtx/Protocol.lean`<br>`LojitaCtx/Blueprint.lean` | **v8/v9 漏删遗留死代码（共 10 个文件，~1,520 行），与新版架构完全无关，阶段 0 直接清除**。<br>*(唯一细节：`Test/Fixtures/gronT1TokenSpec.block` 末尾引用了 `Blueprint.PortLift`，将其 10 行定义内联进该测试夹具即可从 `LojitaCtx` 彻底移除 `Blueprint.lean`。)* |

---

## 五、四阶段自举推进清单与核心必读索引

### 5.1 新对话推荐执行顺序
- **阶段 0（净室止血）**：清除第四节 🔴 列表中的历史死代码与 `Kernel` 内无用死函数，冻结 IO 层，跑通 `./test-io-all.sh` 锁定零退化基线。
- **阶段 1（规范范畴核入库）**：已将新版 `LojitaCtx.ColoredPolycategory`（`Core` / `Functor` / `Equipment`）合入 `LojitaCtx` 并通过 G1 纯净度门禁，清除旧版错误建模文件。
- **阶段 2（编译器与常驻守护进程削权定型 —— 自举点 A）**：完成 `Lojita/Kernel` 与 `Oracle` 瘦身，基于标准 `LojitaCtx.ColoredPolycategory` 与冻结 IO 层拉起新版常驻 `lojita-kerneld`，更新 `AGENTS.md`；**此后一切客体层编译均走该常驻服务**。
- **阶段 3（`Ownership` 规范化返工入库 —— 自举点 B）**：基于标准 `LojitaCtx.ColoredPolycategory` + `ColoredPolycategory.lift` 返工 `Ownership` 顶层范畴，复用其底层 POSIX 隔离定律，全程用阶段 2 的 `lojita-kerneld` 验题并编译并发子进程 showcase 实跑验收，完成后提交入库——至此四大基石全部收口，正式进入新版 **Lojita System Kernel（Dialectica / Lift / Transport 自动机制）** 开发。

### 5.2 架构师全局掌控必读蓝图索引（仅需读此 ~2,000 行）
1. **标准复范畴、保色函子与虚装备底座**：[`LojitaCtx/ColoredPolycategory/Core.lean`](./LojitaCtx/ColoredPolycategory/Core.lean)、[`Functor.lean`](./LojitaCtx/ColoredPolycategory/Functor.lean)、[`Equipment.lean`](./LojitaCtx/ColoredPolycategory/Equipment.lean)
2. **IO / POSIX 窄腰契约**：[`Syscall.lean`](./LojitaCtx/Posix/Syscall.lean)、[`PolyOp.lean`](./LojitaCtx/Posix/PolyOp.lean)、[`Program.lean`](./LojitaCtx/Posix/Program.lean)、[`Buf.lean`](./LojitaCtx/Io/Buf.lean)、[`TheoremPin.lean`](./Test/TheoremPin.lean)（仅看定理签名）
3. **内核防爆与公理边界**：[`KernelLimits.lean`](./Lojita/Kernel/KernelLimits.lean)、[`AxiomGuard.lean`](./Lojita/Kernel/AxiomGuard.lean) 及阶段 2 定型后的 `Oracle/Spec.lean`
4. **所有权与合法调度规约**：[`Ownership/Base.lean`](./Ownership/Base.lean)、[`Ownership/Spec.lean`](./Ownership/Spec.lean)、[`Ownership/Prog.lean`](./Ownership/Prog.lean)（阶段 3 对齐后即定型）
