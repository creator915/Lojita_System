# Lojita System 范畴式编程规范与 Kernel 开发指南

> **本文档定位**：新开对话开发 **新版 Lojita System Kernel（Dialectica / Lift / Transport 自动机制）** 的**首要架构准则与上下文入口**。  
> 四大基础底座（冻结 IO、规范 `ColoredPolycategory`、常驻 `lojita-kerneld`、规范 `Ownership`）已全部收口并入库，本文档与 [`AGENTS.md`](./AGENTS.md)、[`COLORED_POLYCATEGORY_FP_GUIDE.md`](./COLORED_POLYCATEGORY_FP_GUIDE.md) 及 [`Ownership/README.md`](./Ownership/README.md) 保持完全同步。

---

## 一、主工作区定位与四条工程铁律

1. **唯一独立主工作区铁律（单持有 `.res`）**：
   - 全仓锁定唯一自包含 Git 仓库：`/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next`（分支 `refactor/canonical-slim`），私有运行期槽位为 `.lake/` 与 `.lojita/`（`kerneld.sock`、`cas/`、临时沙箱，已由 `.gitignore` 隔离）。
   - 严禁在源码树中散落未登记临时文件、备份文件或历史遗留 worktree。
2. **蓝图与见证物理分离铁律（掌控力保障）**：
   - 每个新模块必须将**蓝图规约层**（`Base` / `Spec`：仅含 `T0` 底世界、范畴签名、类型规约、函子类型与主定理命题，保持百行级高可读性）与**构造见证层**（`Impl` / `Proofs`：归纳证明、编解码细节与底层胶水）分文件隔离。
   - **架构师只审阅并冻结蓝图规约层**；未经形式化反驳（Dialectica `: False`）批准，严禁为迁就证明或实现而私自篡改蓝图定义。
3. **封闭 Lean 4 世界与零造轮子铁律**：
   - 新版 Lojita System Kernel **严禁私自重造已存在的基础设施**（复范畴壳、IO 封装、进程/目录管理、编译器检查）；
   - 严禁写 Lean 4 封闭世界外的代码（零新增 C 代码、零未审 `extern`、零 `IO.Promise`/`Mutex`、零 `sorry`/`unsafe`/`partial`/人造 `fuel`）。
4. **常驻编译器自举铁律（Dogfooding）**：
   - 一切客体层 Lean 4 模块的防爆验题、`: False` 反驳检验、静态 Linux ELF 编译与印章核验，**一律提交给本工作区唯一常驻 `lojita-kerneld`（`.lojita/kerneld.sock`）**，严禁冷启动 `lean` CLI 单跑。

---

## 二、已冻结的规范数学底座与四大领域契约

### 2.1 唯一规范复范畴底座（[`LojitaCtx/ColoredPolycategory.lean`](./LojitaCtx/ColoredPolycategory.lean)）

全系统共享**唯一一份**标准有色复范畴、保色函子、保色 Poly-Profunctor、交换图与虚装备底座（纯 Lean 4 零自造外壳，端口同构可复用 Mathlib `Equiv`），**严禁任何上层模块再私自重定义平面 `List Color` 复范畴、自由电路 `Hom` 或私有 `PolyFunctor`**：

1. **核心层（[`Core.lean`](./LojitaCtx/ColoredPolycategory/Core.lean)）**：
   - `Boundary X := (I : Type v) × (I → X)` 与 `Hyperedge Src Tgt := Boundary Src × Boundary Tgt` 刻画索引多态 `n → m` 有向超边；接线律仅存在于具体多箭头构造子，不写死在基础结构；
   - `ColorTree`（`.point` / `.color O sub`）刻画任意层嵌套的 Displayed 拼接骨架（“色里又有色”）；
   - `ColoredPolycategory` 为唯一复范畴类型（单色纯单点底世界即 `ColoredPolycategory.mono` / `ColoredPolycategory.ofType`），经 `LiftSpec` / `ColoredPolycategory.lift` 升维构造全空间，经 `baseProjection` 投回底空间自动继承底守恒律。
2. **函子层（[`Functor.lean`](./LojitaCtx/ColoredPolycategory/Functor.lean)）**：
   - `ColorMap`、`PolyArrowMap`、`PolyProfunctorMap` 与 `ColorFunctor`（严禁空壳 `PolyArrowMap.id _`），`Proarrow` / `ColorPolyProfunctor` 表达跨块虚箭头与关系。
3. **虚装备与交换图层（[`Equipment.lean`](./LojitaCtx/ColoredPolycategory/Equipment.lean)）**：
   - `companion`（`f_*`）、`conjoint`（`f^*`）、笛卡尔拉回 `restrict`（`Q(f, g)`）与 `restrictCartCell`；
   - `vcompProf` / `ProChain` / `evalChain` 承载多步虚箭头链与零 `fuel` 切消；
   - `VirtualCell`（抽象解释可靠性与精化 2-胞腔）、`ProEquiv` 与 `SquareCommutes`（`FunctorSquareCommutes` / `ProarrowSquareCommutes`）统一判定交换图与双模拟。
4. **不动点与余代数纪律（零人造 `fuel`）**：
   - 有限步必停机搜索对应幂等稳定化 `f^(n+1)(x₀) = f^n(x₀)`；
   - 反应式流式 I/O 与常驻/循环服务统一采用终余代数最大不动点 `νF`（`PosixMachine`、`PosixMachine.loop`、`Oracle.Server`、`LoopServer`）。

### 2.2 已冻结的四大基础设施（禁止私自重造，直接依赖复用）

| 基础设施 | 唯一规范入口 | 核心能力与不变式 |
| :--- | :--- | :--- |
| **1. 冻结 IO / POSIX 窄腰** | `LojitaCtx/Posix/{Syscall,PolyOp,Program,PolyMeta}.lean`<br>`LojitaCtx/Io/Buf.lean` | 82 个 Linux `SysOp` 分解为 7 类 `PolyOp`（`Acquire`/`Release`/`Observe`/`Mutate`/`GetAttr`/`SetAttr`/`Await`）+ 零 `fuel` 终余代数 `PosixMachine` + `Buf` 帧读写；是封闭 Lean 4 世界访问 OS 的唯一受验通道。 |
| **2. 规范有色复范畴核** | `LojitaCtx/ColoredPolycategory.lean`<br>`LojitaCtx/ColoredPolycategory/{Core,Functor,Equipment}.lean` | 全系统唯一 `ColoredPolycategory`、`lift`、`ColorFunctor`、`Proarrow`、`ProChain`、`VirtualCell`、`SquareCommutes` 底座。 |
| **3. 根常驻编译器服务（`lojita-kerneld`）** | `LojitaCtx/Oracle/{Base,Coalg,Spec,WireFunctor,PosixFunctor}.lean`<br>`.lake/build/bin/lojita-kernel-cli` | 极简 4 指令编译器（`checkModule`、`buildExe`、`verifyExeSeal`、`evalFast`，物理无 `stop`）：防爆分流、零公理审计、单调印章账本 `SealLedger`、静态 ELF 编译与 `TreeCAS` 落盘；**严禁往编译器层塞上层业务语义**。 |
| **4. 所有权与进程调度系统（`Ownership`）** | `Ownership/{Base,BaseRefute,Spec,Prog,ModelFunctor,PosixLaws,PosixFunctor}.lean` | 四象限规范 `OwnBase` + `OwnBase.lift`、`VirtualCell` 线性守恒与 `: False` 反驳门禁；自循环 `LoopServer`（$s \longrightarrow s$，纯 `.dat` 通信，零 `serviceStopped` 试错，词法作用域 `withLocalServer` + `Prog.weaken`）；外置配置表驱动的 POSIX Socket Activation（`alwaysOn` / `lazySocket`）及多 Worker `ppoll` 竞速 + `posixAbortMany` 批抢占与零孤儿内核定律。 |

---

## 三、用所有权与进程系统开发后续 Lojita System Kernel（双维度规范）

`Ownership` 与 `lojita-kerneld` 既是 Lojita System Kernel 的**代码依赖底座**，其本身的设计初衷就是**用于组织编程与开发活动**。后续开发必须同时落实以下两个维度：

### 3.1 维度一：代码依赖铁律（严禁私自重造基础设施）

编写新版 Lojita System Kernel（如新建唯一活跃子树 `LojitaKernel/`）时，所有底层能力**必须直接依赖已完成模块**：

1. **范畴建模**：直接 `import LojitaCtx.ColoredPolycategory`（必要时复用 `LojitaCtx.Oracle.Base` 中的 `parallelBoundary` / `BoolTree` 与 Mathlib `Equiv`），用 `ColoredPolycategory.ofType` 立 `T0`、用 `lift` 升维、用 `VirtualCell` 证抽象解释可靠性、用 `ProChain` / `SquareCommutes` 证切消与交换图。
2. **验题、反驳与编译调度**：直接调用 `LojitaCtx.Oracle.PosixFunctor` 的 `runOverUnixOracle` / `ipcCallMachine`（或命令行 `lojita-kernel-cli`）对接 `.lojita/kerneld.sock`；规约满足、提升合法性与 Dialectica `: False` 反驳全部写成标准无公理 Lean 4 模块交由 `checkModule` 检验。
3. **目录沙箱、多子进程并发与局部服务**：直接复用 `Ownership.Spec`（`ValTy` 编解码、`ResSt`、`LoopServer`、`ActivationPolicy`）、`Ownership.Prog`（`withLocalServer`、`Prog.par`、`awaitAnyP`、`abortManyP`、`Prog.weaken`）与 `Ownership.PosixFunctor`（`loadActivationConfigMachine`、`mountLocalServerFree`、`lazyActivateOnIncomingMachine`、`waitServerSleepFree`、`unmountLocalServerFree`、`spawnIslandFree`、`posixPollAny`、`posixAbortMany`、`PosixMachine.loop`）。
   - **禁止**在 `LojitaKernel/` 里重写文件/帧读写循环、重写 `socketPair`/`ppoll`/`SIGKILL` 进程封装、或把激活策略（`alwaysOn`/`lazySocket`）写死在业务契约中。

### 3.2 维度二：开发过程本身直接调用 / 模拟所有权与进程系统

在研发 Lojita System Kernel 的全过程中，凡能直接跑静态 ELF 的环节**直接调用**，尚处于 AI/人工编辑与 Git 交互层的环节**严格模拟同构逻辑**，杜绝工作区杂乱与孤儿进程：

| 场景 | 直接调用（优先真跑） | 流程模拟（当前 AI / Shell 层边界） |
| :--- | :--- | :--- |
| **工作区与代码树（`.res` 单持有对象）** | 沙箱测试、多候选代码生成与验题工作目录直接由 `Ownership.PosixFunctor` 分配独占子树，退出时 `rmdir` 严格归零。 | 全仓锁定唯一独立目录 `lojita-clean-next`，明确区分**冻结只读子树**（四大基石）与**当前唯一可写子树**（`LojitaKernel/`）；多分支/多 Agent 并行时按 `SplitEntries` 显式建临时 `git worktree` 并划清无交子树，合并后**立即 `git worktree remove`**（`joinDir` + `rmdir`）。 |
| **开发任务契约（`Prog : s₁ ⟶ s₂`）** | 客体层有限任务写成 `Ownership.Prog` / `PosixMachine` 编译实跑，编译期静态保证所有权守恒与零悬垂调用。 | 每轮开发前先声明本次允许改动的子树白名单（$s_1 \to s_2$）与验收门禁；收尾必跑 `git diff --name-only` 确认未越界修改冻结层、`git status --short` 确认零意外文件、并经 `lojita-kernel-cli` 验题通过。 |
| **多候选探索与并行验证（`par` / `ppoll` / `abortMany`）** | 多候选证明搜索、多方案并发编译验证直接编成 `Ownership` 静态 ELF：每候选独占 `cwd` → `posixPollAny` 胜出 → `posixAbortMany` 批 `SIGKILL` + `childReap` 清场。 | 若在外部脚本做并发探测，必须记录子进程 PID 并在首个胜出或异常退出时统一 `kill -9` + `wait` + 清理临时目录，严禁遗留孤儿进程。 |
| **常驻与局部辅助服务（`Server : s ⟶ s` + 惰性激活）** | 根编译器走唯一常驻 `lojita-kerneld`；后续新增局部辅助服务（索引、CAS 同步、检索等）统一用 `Ownership` 的外置 `.lojita/activation.conf` 配为 `lazy:<ms>`——0 进程挂载、按需拉起、闲置落盘休眠。 | 严禁在终端随意 `cmd &` 遗留匿名后台守护进程；任务收口核查全机仅存在 `lojita-clean-next` 这 1 个 `lojita-kerneld` 实例。 |
| **重构与退场（`Transport` / `Drop: c ⇝ ⊥`）** | 模块接口变更按 `Keep / Canonicalize / Drop` 搬运表分层演进。 | 被替代的旧文件当场 `git rm` + 全仓 `grep` 清零旧引用，绝不保留 `.bak` / `_old` / 新旧两套并存诱发 AI 误读。 |

> **终局自举目标**：随着 Lojita System Kernel 落地，逐步将上表右列（AI 调度与工具执行壳）本身编译为左列的 `Ownership` 静态 ELF `Prog / Server`，把“事后门禁模拟”彻底闭合为 **100% 编译期 + Linux 内核级硬保证**。

---

## 四、范畴式编程标准五步工作流（新版 Lojita System Kernel 统一范式）

开发 Lojita System Kernel 的任一机制（Dialectica 证伪闭环、自动 `Lift` 蓝图展开、横向 `Transport` 搬运引擎），统一遵循以下五步闭环：

1. **立底世界 `T0` 与 Dialectica 正反门禁**：
   在 `ColoredPolycategory.ofType` 上定义极简单点底世界与守恒律，通过 `VirtualCell` 抽象解释证明**正向可达 `ProChain`** 与**负向非法操作 `: False` 反驳定理**（纯无公理定理，直接交 `lojita-kerneld check-module` 验收）。
2. **`lift` 升维写出百行级 `Spec` 蓝图**：
   通过 `LiftSpec` / `ColoredPolycategory.lift` 将底世界升格为语义有色复范畴（支持多层嵌套 `ColorTree`），借 `baseProjection` 自动继承 `T0` 守恒律并冻结蓝图文件。
3. **构造保色函子与虚装备交换图/切消律**：
   向纯指称模型构造非空洞 `ColorFunctor`，用 `SquareCommutes` / `VirtualCell` / `ProChain` + `evalChain` 验证融合律、双模拟与零 `fuel` 切消；向执行层直接复用 `Ownership.PosixFunctor` + `LojitaCtx.Oracle.PosixFunctor` 落地。
4. **交由常驻 `lojita-kerneld` 验题与静态 ELF 实跑**：
   全模块经 `lojita-kernel-cli check-module` 签发 `ModSeal`，可执行入口经 `build-exe` 编译为独立静态 Linux ELF 签发 `ExeSeal` 并真机实跑，核验零残留目录与零孤儿进程。
5. **用 `Transport` 组织迭代与工作区洁净收口**：
   需求演化先列 `Keep / Lift / Drop` 搬运表，同步清理废弃文件与旧引用，校验 `git status` 洁净后小步提交推送。

---

## 五、当前工作区所有权树边界与必读蓝图索引

### 5.1 工作区所有权树总表（`lojita-clean-next`）

| 目录 / 路径 | 状态 | 权限与用途 |
| :--- | :---: | :--- |
| `LojitaCtx/Posix/*`, `LojitaCtx/Io/*`, `Lojita/Runtime/*`, `Lojita/Sandbox/*`, `Lojita/Store/*`, `runtime/*` | 🟢 已冻结 | **只读 `Keep`**：冻结 IO / POSIX 窄腰、沙箱与 `TreeCAS` |
| `LojitaCtx/ColoredPolycategory.lean`, `LojitaCtx/ColoredPolycategory/{Core,Functor,Equipment}.lean`, `Test/ColoredPolycategory.lean` | 🟢 已冻结 | **只读 `Keep`**：全仓唯一规范有色复范畴与虚装备核 |
| `LojitaCtx/Oracle/*`, `Lojita/Oracle/*`, `Lojita/Kernel/*` | 🟢 已冻结 | **元层隔离**：常驻 4 指令编译器服务 `lojita-kerneld` |
| `Ownership/*`（9 模块 + `README.md`） | 🟢 已入库 | **基础底座**：规范所有权、自循环 `Server`、外置配置惰性激活与并发抢占 |
| 新建 `LojitaKernel/*`（阶段 4 主战场） | 🔵 活跃可写 | **当前唯一可写业务子树**：新版 Lojita System Kernel（Dialectica / Lift / Transport 自动机制） |
| `.lojita/`, `.lake/` | ⚪ 运行期槽位 | **`.gitignore` 隔离**：唯一 `kerneld.sock`、`cas/`、编译产物与瞬态沙箱 |

### 5.2 架构师全局掌控必读蓝图索引
1. **标准复范畴、保色函子与虚装备**：[`LojitaCtx/ColoredPolycategory/Core.lean`](./LojitaCtx/ColoredPolycategory/Core.lean)、[`Functor.lean`](./LojitaCtx/ColoredPolycategory/Functor.lean)、[`Equipment.lean`](./LojitaCtx/ColoredPolycategory/Equipment.lean)（函数式/代数式视角参考 [`COLORED_POLYCATEGORY_FP_GUIDE.md`](./COLORED_POLYCATEGORY_FP_GUIDE.md)）
2. **冻结 IO / POSIX 窄腰**：[`LojitaCtx/Posix/PolyOp.lean`](./LojitaCtx/Posix/PolyOp.lean)、[`Program.lean`](./LojitaCtx/Posix/Program.lean)、[`LojitaCtx/Io/Buf.lean`](./LojitaCtx/Io/Buf.lean)
3. **常驻编译器契约与公理边界**：[`LojitaCtx/Oracle/Base.lean`](./LojitaCtx/Oracle/Base.lean)、[`Spec.lean`](./LojitaCtx/Oracle/Spec.lean)、[`PosixFunctor.lean`](./LojitaCtx/Oracle/PosixFunctor.lean)、[`Lojita/Kernel/AxiomGuard.lean`](./Lojita/Kernel/AxiomGuard.lean)
4. **所有权、自循环服务与惰性激活底座**：[`Ownership/README.md`](./Ownership/README.md)、[`Ownership/Base.lean`](./Ownership/Base.lean)、[`Ownership/Spec.lean`](./Ownership/Spec.lean)、[`Ownership/Prog.lean`](./Ownership/Prog.lean)、[`Ownership/PosixFunctor.lean`](./Ownership/PosixFunctor.lean)
