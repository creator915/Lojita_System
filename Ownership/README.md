# `Ownership` 模块：规范有色复范畴所有权与进程调度系统

> **适用范围**：Lojita System 阶段 3 规范化入库版（位于 `lojita-clean-next/Ownership/`）。  
> **核心纪律**：100% 基于规范 [`LojitaCtx.ColoredPolycategory`](../LojitaCtx/ColoredPolycategory.lean)（`Core` / `Functor` / `Equipment`）建模、零自造范畴结构、100% 依托冻结 IO（`LojitaCtx.Posix.PolyOp` + `LojitaCtx.Io.Buf`）、零 Lean 4 封闭世界外代码、零 `sorry` / `partial` / `unsafe` / `fuel`，全程由本工作区常驻 [`lojita-kerneld`](../AGENTS.md) 验题与静态编译。

---

## 一、设计思路

### 1. 本体论：所有权是对象，进程是态射，`Server` 是自循环箭头

- **静态目录与文件树形状 $s : \text{ResSt}$ 是对象**：严格单持有（反仿射线性，无多持有、无静默丢弃、无隐式复制），仅允许显式无交拆分（`SplitEntries`）与合并。
- **有限任务 `Prog` / `Worker` 是态射 $s \longrightarrow s'$**：从初始所有权对象跃迁到目标对象（有限可抢占 Worker 允许以 `EndFam` 刻画正常结束或中途 `abort` 的终态族）。
- **`Server` 是作用在单一所有权对象上的自循环箭头 $s \longrightarrow s$**：
  - 每处理一次请求完成一步内部跃迁，起点与终点都是同一个静态形状对象 $s$（无 `EndFam`）；
  - 跨信道收发的 `(凭证, 命令)` 与应答全属笛卡尔纯数据（`.dat`），**与所有权完全正交**，无需追踪或回收。

### 2. 四象限规范有色复范畴分层（无自造范畴壳）

全模块直接复用阶段 1 的 `LojitaCtx.ColoredPolycategory` 与阶段 2 的 `LojitaCtx.Oracle.Coalg`：

```mermaid
flowchart TB
  T0["T0 底世界 OwnBase (ColoredPolycategory.ofType, 4 色 19 原语)"]
  VC["虚装备抽象解释 VirtualCell (projLinear 线性守恒 + projAuth 不可铸造权限)"]
  RF["Dialectica 反驳门禁 (: False) — Ownership/BaseRefute.lean"]
  L1["语义升维 OwnBase.lift → ownModelCat (零 fuel 指称与策略不变性)"]
  L2["余代数双模拟 ServiceBase.lift → lazyToEagerFunctor / lazyEagerBisimCell"]
  L3["执行升维 OwnBase.lift → posixOwnCat (纯冻结 IO + 外置配置 Socket Activation)"]
  LAW["底层 POSIX 内核定律 (Transport Keep) — PosixLaws.lean"]
  ELF["静态 ELF 实跑验收 — WorkerMain + ShowcaseMain (lojita-kerneld build-exe)"]

  T0 --> VC --> RF
  T0 --> L1
  T0 --> L2
  T0 --> L3
  LAW --> L3
  L1 --> ELF
  L3 --> ELF
```

四类底端口（`QuadColor`）职责边界严格锁定：

| 端口色 | 线性性质 | 语义角色 |
| :--- | :--- | :--- |
| `.dat` | 笛卡尔（自由复制/丢弃） | 纯数据、凭证、命令、应答、认知印章（零所有权） |
| `.res` | 反仿射严格线性 | 静态目录/文件树所有权对象 `ResSt`（仅显式无交 `split`/`join`） |
| `.ctrl` | 反仿射严格线性 | 活跃进程生命周期控制权（必须显式回收归还 `.res`，RAM 归零） |
| `.sharedSrv` | 指数（可复制/丢弃） | 活跃服务语境 $\Psi$ 中的调用接口（只能 `callShared`，**绝无 `stop` 关停权**） |

经由两条虚装备有向 2-胞腔（`VirtualCell`）与 Dialectica 反驳定理（`impossible_escape : BogusEscape → False`），编译期永久封堵三类非法操作：
1. 静默丢弃 `.ctrl` 或 `.res`；
2. 客户端仅凭 `.sharedSrv` + `.dat` 关停服务或夺取 `.res`；
3. 在纯 `.dat` 上下文中凭空伪造或调用未挂载服务 `.sharedSrv`。

### 3. 局部服务同构化与编译期零试错

局部服务与根常驻服务（`lojita-kerneld`）在范畴机制上完全同构，均经 `toSharedServer : LoopServer s sig → Server sig.toPureSig` 暴露无 `stop` 权的终余代数接口：

- **词法作用域锁死（`Prog.withLocalServer`）**：
  - 进入 `body` 时，目标子树 `slotName` 从可变目录 `Γ` 中借出锁定（`delKey slotName Γ`），`body` 既无法直接修改该子树，也**写不出提前关停**；同时 `(epId, .custom sig)` 注入服务语境 `Θ`（$\Psi$）；
  - `body` 内串行与 `Prog.par` 分支均可凭 `epId ∈ Θ` 调用 `Cmd.callShared`（收发纯 `.dat`，**无运行期 `serviceStopped` 试错**）；
  - 当且仅当 `body` 内所有活跃调用态射全部归约完结后，结构性退出自循环、移出 `epId`，将**同一形状静态对象 `srvSt`**（含最新落盘数据）交回给后续延续 `k`。
- **编译期防悬垂调用**：
  - 在作用域外（挂载前或退出后），`epId ∉ Θ`，直接调用无法通过 `lookupKey epId Θ = some ...` 类型检查；
  - 跨作用域复用独立子 `Prog` 模块通过 `SubSrvCtx Θ₁ Θ₂` + `Prog.weaken`（即 $\Psi_{\text{caller}} \subseteq \Psi_{\text{env}}$）链接，缺失所需服务时编译期直接拒收（`unmounted_service_cannot_link`）。

### 4. 外置配置驱动的 POSIX 惰性激活（Socket Activation）

“逻辑挂载”与“物理拉起”彻底分离，**激活策略（`alwaysOn` vs `lazySocket`）完全由外置磁盘配置文件决定，绝不写死在 `Prog` 或 `Server` 契约中**：

- **逻辑挂载（契约层）**：`mountLocalServerFree` 查询外置策略表：
  - `alwaysOn`：建 `AF_UNIX` 监听口并立即 `spawnChild`；
  - `lazySocket idleTimeoutMs`：仅执行 `socket` + `sockBind` + `sockListen` 预建监听口 `listenFd`（`childFd? := none`，**0 子进程、0 业务内存**）。
- **按需拉起与闲置休眠（POSIX 冻结 IO 层）**：
  - 客户端 `sockConnect` 连接已就位的监听口时由 Linux 内核监听队列缓冲（**零连接报错**）；
  - 宿主通过 `pollListenReadyMachine`（`ppoll`）感知入站连接，调用 `wakeServerFree` 以 `SpawnSpec.fdMap := [(listenFd, 3)]`（systemd 风格 fd 传递，由冻结 `posix_ext_proc.c` 自动清除 `FD_CLOEXEC`）按需派生子进程接管 `accept`；
  - 子进程以零 `fuel` 终余代数循环 `PosixMachine.loop` + `serveOneWithIdleTimeoutMachine` 受理请求；一旦 `idleTimeoutMs` 内无新请求，自动把最新状态落盘回独占目录并正常退出 `0`；宿主 `childReap` 回收进程归零内存，同时保持 `listenFd` 在线等待下次冷启唤醒。
- **数学透明性保证**：
  - `Spec.lean` 通过 `lazyToEagerFunctor`（`ColorFunctor`）与 `lazyEagerBisimCell`（`VirtualCell`）证明 `lazy_alwaysOn_equiv` 与 `lazy_reclaim_after_history`；
  - `ModelFunctor.lean` 证明全局不变性主定理 **`evalProg_policy_invariant`**：对任意完整并发 `Prog`，外置配置表在 `alwaysOn` 与任意休眠-冷启 `lazySocket` 之间切换时，返回值与最终目录状态严格相等。

---

## 二、文件结构

全模块共 **9 个 Lean 4 文件**（合计 4,141 行，零 `sorry`、零自定义 `axiom`）：

| 层级 | 文件 | 行数 | 职责与核心导出 |
| :--- | :--- | ---: | :--- |
| **T0 底世界** | [`Base.lean`](./Base.lean) | 946 | `QuadColor`、`OwnBaseOp`、`OwnBase`（`ColoredPolycategory.ofType`）、`OwnValidChain`（标准 `ProChain` + Mathlib `Equiv`）、`validChain_linear_sound` / `validChain_auth_sound`（`VirtualCell`）、正向切消见证与 3 条 `: False` 门禁 |
| **反驳门禁** | [`BaseRefute.lean`](./BaseRefute.lean) | 26 | 无公理闭合反驳定理 `impossible_escape : BogusEscape → False` |
| **规约与双模拟** | [`Spec.lean`](./Spec.lean) | 597 | `ValTy` 与前缀无关编解码（`decodeValStream_encodeVal`）、`ResSt`/`ResModel`、`EndFam`（仅 Worker）、自循环服务 `LoopServerCoalg`/`LoopServer`（$s \longrightarrow s$）、`ActivationPolicy`、`LazySlot`、`lazyToEagerFunctor`、`lazyEagerBisimCell`、`lazy_alwaysOn_equiv`、`credDbCoalg` |
| **调度演算** | [`Prog.lean`](./Prog.lean) | 454 | `SplitEntries`/`SplitCtx`、`SlotSt`、`Cmd`（无 `serviceStopped`）、`Prog`（含词法作用域 `withLocalServer`、`Prog.par`、`awaitAnyP`、`abortManyP`）、`SubSrvCtx` + `Prog.weaken`、`parLocalServerProg`、`batchPreemptProg` |
| **指称模型** | [`ModelFunctor.lean`](./ModelFunctor.lean) | 673 | 标准 `OwnBase.lift` 指称范畴 `ownModelCat`、零 `fuel` 求值器 `evalProg`、外置策略透明主定理 `evalProg_policy_invariant`、3 条具体求值切消门禁 |
| **内核定律** | [`PosixLaws.lean`](./PosixLaws.lean) | 197 | **Transport Keep**：`killChild_severs_slots_and_preserves_vfs`、`reapChild_after_kill_immediate`、Capsicum 帧不变、`disjoint_vfs_commit_frame`、`disjoint_vfs_preview_commute` |
| **POSIX 执行层** | [`PosixFunctor.lean`](./PosixFunctor.lean) | 785 | 外置策略配置文件解析与冻结 IO 加载（`parseActivationConfig` / `loadActivationConfigMachine`）、`PosixMachine.loop`、Socket Activation 套件（`mountLocalServerFree` / `lazyActivateOnIncomingMachine` / `wakeServerFree` / `waitServerSleepFree` / `unmountLocalServerFree` / `serveOneWithIdleTimeoutMachine`）、Worker 原语（`spawnIslandFree` / `posixPollAny` / `posixAbortMany`）、标准 `OwnBase.lift` 执行范畴 `posixOwnCat` |
| **子进程入口** | [`WorkerMain.lean`](./WorkerMain.lean) | 151 | 静态 ELF 多角色子进程：Mode `[1]` 快 Worker、Mode `[2]` 阻塞 Worker、Mode `[3]` 惰性局部 `credDb` 自循环服务、Mode `[4]` 并发 `AF_UNIX` 客户端 |
| **端到端实跑** | [`ShowcaseMain.lean`](./ShowcaseMain.lean) | 312 | 静态 ELF 全链路验收程序：根 `lojita-kerneld` 验章 + 外置配置惰性激活两轮冷启/休眠闭环 + 多 Worker 竞速与批抢占清理 |

---

## 三、使用方法

以下命令均在工作区根目录 `/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-clean-next` 下执行。

### 1. 确保本工作区常驻编译器 `lojita-kerneld` 在线

```bash
./scripts/ensure-kerneld.sh
.lake/build/bin/lojita-kernel-cli ping
```

### 2. 全量验题（全部走常驻 `lojita-kerneld`，严禁冷启动 `lean`）

```bash
CLI=.lake/build/bin/lojita-kernel-cli

$CLI check-module Ownership/Base.lean
$CLI check-module --dep Ownership/Base.lean Ownership/BaseRefute.lean
$CLI check-module --dep Ownership/Base.lean Ownership/Spec.lean
$CLI check-module --dep Ownership/Base.lean --dep Ownership/Spec.lean Ownership/Prog.lean
$CLI check-module --dep Ownership/Base.lean --dep Ownership/Spec.lean --dep Ownership/Prog.lean Ownership/ModelFunctor.lean
$CLI check-module --dep Ownership/Base.lean --dep Ownership/Spec.lean --dep Ownership/Prog.lean Ownership/PosixLaws.lean
$CLI check-module --dep Ownership/Base.lean --dep Ownership/Spec.lean --dep Ownership/Prog.lean \
  --dep Ownership/ModelFunctor.lean --dep Ownership/PosixLaws.lean Ownership/PosixFunctor.lean
```

### 3. 静态编译 ELF 二进制并核验印章

```bash
DEPS="--dep Ownership/Base.lean --dep Ownership/Spec.lean --dep Ownership/Prog.lean \
      --dep Ownership/ModelFunctor.lean --dep Ownership/PosixLaws.lean --dep Ownership/PosixFunctor.lean"

# 1) 编译多角色子进程静态 ELF（签发 ExeSeal 并写入 TreeCAS）
.lake/build/bin/lojita-kernel-cli build-exe $DEPS \
  Ownership/WorkerMain.lean Ownership.WorkerMain.app .lojita/own-worker-bin

# 2) （若修改过 WorkerMain，把上一步输出的 binBlob 填入 Ownership/ShowcaseMain.lean 的 workerSeal.binBlobHash）
#    编译端到端验收程序静态 ELF
.lake/build/bin/lojita-kernel-cli build-exe $DEPS \
  Ownership/ShowcaseMain.lean Ownership.ShowcaseMain.app .lojita/own-showcase-bin

# 3) 核验印章（应输出 VALID=true）
.lake/build/bin/lojita-kernel-cli verify-seal <64-hex-binBlob> Ownership.ShowcaseMain.app
```

### 4. 真机运行端到端验收

```bash
.lojita/own-showcase-bin
echo "exit=$?"   # 期望返回 0（且 .lojita/own-sandbox 完全清理、零残留子进程）
```

### 5. 编写外置激活策略配置文件

激活策略完全外置于磁盘配置文件（由 `loadActivationConfigMachine` 纯冻结 IO 加载，无需修改或重编业务代码）：

```ini
# 格式：<service_id>=alwaysOn | lazy | lazy:<idleTimeoutMs>
# 注释以 '#' 开头，空行自动忽略
kernel=alwaysOn
db=lazy:150
worker_srv=lazy
```

- `alwaysOn`：逻辑挂载时立即派生物理进程并常驻；
- `lazy`：仅预建 `AF_UNIX` 监听口（0 子进程、0 业务内存），首次请求到达时按需拉起，之后常驻直至作用域结束；
- `lazy:<ms>`：按需拉起，连续 `<ms>` 毫秒无新请求则自动落盘退出休眠（RAM 归零、监听口仍在线），下次请求到来时自动二次唤醒并从独占目录恢复状态。

---

## 四、本次自举点 B 实测验收记录

- **全 9 模块 `lojita-kerneld check-module`**：全部 `OK`（零 `sorry`、零自定义 `axiom`、零 WHNF 超时）。
- **静态 ELF 签发与核验**：
  - `Ownership.WorkerMain.app` → `binBlob=08e26f37fdff837939946166a0eac6307668972b7647fab85cc79549c6e3ccde`（`VALID=true`，x86-64 statically linked ELF）；
  - `Ownership.ShowcaseMain.app` → `binBlob=2c7f95d5612edf6343218ea7e925e489f419eb8cfdc0d2e7fe1ad1e61b0fa449`（`VALID=true`，x86-64 statically linked ELF）。
- **真机实跑 `.lojita/own-showcase-bin`**：
  - `SHOWCASE_EXIT=0`，总耗时 `0.50s`（覆盖根服务验章、外置配置 `db=lazy:150` 加载、0 进程挂载、第 1 轮冷启 `+12 → 22`、150ms 闲置落盘休眠、第 2 轮二次冷启 `+20 → 42`、卸载读盘验证 `42`、3 Worker `ppoll` 竞速与批 `SIGKILL` 回收）；
  - `.lojita/own-sandbox` 完整 `rmdir` 清理归零，`ZERO_ORPHAN_WORKERS`。
