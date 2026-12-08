# Lojita System 项目记忆与强制工程规约（全 `Ownership` Prog/Server + `lojita-kerneld`，零 Bash/Shell）

> **架构总纲**：本文件与 [`CATEGORICAL_PROGRAMMING.md`](./CATEGORICAL_PROGRAMMING.md)、[`COLORED_POLYCATEGORY_FP_GUIDE.md`](./COLORED_POLYCATEGORY_FP_GUIDE.md) 及 [`Ownership/README.md`](./Ownership/README.md) 保持同步；若细节有补充，以范畴式编程规范与 `Ownership` 文档为准。

## 1. 根常驻编译器服务（`lojita-kerneld`）与全 `Ownership` 零 Bash/Shell 强制准则

`lojita-kerneld` 是挂载在 Lojita System 根上的**唯一元层常驻编译器与已验证静态编译服务**，只履行编译器本职：按 [`LojitaCtx/Ambient.lean`](./LojitaCtx/Ambient.lean) 声明的语境配置常驻预加载 `LojitaCtx` 并按需动态加载缓存 `Mathlib.*` / `Batteries.*` / `Std.*` 子模块、防爆分流与公理审计（`SyntaxTriage` / `ElabGuard` / `AxiomGuard` / `CompileGuard`）、单调认知印章账本 `SealLedger`、显式高速闭项求值通道（`GroundEval` / 受控字节码）与内容寻址仓库 `TreeCAS`。

- **物理隔离端点（锁定当前工作区，严禁触碰历史目录）**：
  - 工作区根目录：`/root/Documents/Codex/handoffs/CodeTransport-730010e3/lojita-slim-exp`
  - `AF_UNIX` `SOCK_STREAM` Socket：`.lojita/kerneld.sock`
  - `TreeCAS` 内容寻址仓库：`.lojita/cas`
  - 守护进程日志与 PID：`.lojita/kerneld-next.log`、`.lojita/kerneld.pid`

- **强制规定（一切涉及 IO 的操作全部走 `Ownership` + `lojita-kerneld`，100% 脱离 bash/shell）**：
  1. **严禁使用 bash/shell 脚本或冷启动 `lean` / `lake` / `cc`**：
     - 禁止编写或执行 `.sh` / `bash` / `sh` / `python` 胶水命令及 shell 管道/重定向；
     - 凡检验、反驳门禁、编译静态 ELF 或求值任何客体层模块，一律通过本工作区常驻 `lojita-kerneld`（`.lojita/kerneld.sock`）。
  2. **Antigravity (`agy`) 全覆盖调用通道（MCP `lojita_server` 静态 ELF `.lojita/lojita-agy-mcp`）**：
     - **通用 `Ownership` Prog / Server 编译即执行（核心，覆盖 100% 任意 IO）**：
       - `ownership_run(code | main_file, entry?, deps_preset?, deps?, args?, cwd?, keep_bin?)`：将任意 Lean 4 `Ownership` / `PosixMachine CoreCaps` 程序经 `lojita-kerneld build-exe` + `verifyExeSeal` 编译为静态 ELF 并直接 `execve` 运行；覆盖全部 POSIX 文件系统/元信息、`git` 等外部 CLI 的受控 `spawnChild`、多 Worker 并发竞速与 `-SIGKILL` 抢占（`spawnIslandFree`/`posixPollAny`/`posixAbortMany`）、以及外置配置 `alwaysOn`/`lazy:<ms>` 局部 `Server` 挂载（`mountLocalServerFree`/`lazyActivateOnIncomingMachine`/`callUnixSharedEndpoint`/`unmountLocalServerFree`）；
       - `exe_run(bin_path, args?, cwd?, verify_blob?, verify_entry?)`：直接 `execve` 运行 `.lojita/` 或 `cas:<64-hex-sha256>` 下任意已签章静态 ELF（毫秒级启动）。
     - **声明式 `.prog` 流水线**：`prog_run(script_path, cwd?)` / `prog_exec(script, cwd?)`（直调 `.lojita/lojita-prog-runner`，支持 `build-exe`、`verify-seal`、`run-exe`、`wake`、`race`、`assert-no-proc` 等全部原语）。
     - **常驻编译器与高频快路径**：`kerneld_ping`、`kerneld_verify`、`kerneld_verify_refute`、`kerneld_build_exe`（支持 `deps_preset` 与原子 `rename`）、`kerneld_verify_seal`、`orch_run`、`bench_run`、`fs_list_dir`、`fs_search`。
  3. **声明式 `.prog` 脚本与 `Ownership` ELF 规范（替代一切 `.sh`）**：
     - 批量构建：`scripts/build-orch.prog`、`scripts/build-agy.prog`；
     - 端到端验收：`scripts/test-orch-e2e.prog`、`scripts/test-agy-ownership.prog`；
     - 凡需复用高频系统操作（如仓库巡检、局部服务、批量测试），直接写为 Lean 4 `Ownership` 模块经 `lojita-kerneld` 编译落盘至 `.lojita/`，通过 `exe_run` 或 `.prog` `run-exe` 毫秒级复用。
  4. **程序内（`Harness` 及子进程）调用与语境导入规范**：
     - 客体层程序（包括 `Harness` 自身与并发 Worker）**只能导入 `LojitaCtx.Ambient` 声明的语境子模块**（`LojitaCtx.*`、`Mathlib.<Sub>.*`、`Batteries.<Sub>.*`、`Std.<Sub>.*`；禁止裸 `import Mathlib` 防止 OOM，严禁 `import Lean` / `import Lojita` 或伪造保留命名空间）；
     - 增减语境根、常驻预热集或受审运行时优化根一律修改声明式语境配置 [`LojitaCtx/Ambient.lean`](./LojitaCtx/Ambient.lean)；
     - 通过 `LojitaCtx.Oracle.PosixFunctor` 的零 `fuel` 冻结 IO 状态机 `runOverUnixOracle` / `ipcCallMachine`（使用 `.netCap` + `.fdIoCap`）连接 `.lojita/kerneld.sock` 验题，使用 `.procCap` 派生子进程。
  5. **元层隔离铁律**：
     - 严禁对元层做在线热替换；
     - Lojita System 内部任何组件与协议均无权关停 `lojita-kerneld`（`ServiceBase` 底世界与线协议物理上无 `stop` 指令，客户端结束仅关闭自身连接 `fd`）。

## 2. 范畴式编程与纯净度纪律

- **唯一规范复范畴底座**：全系统统一基于 `LojitaCtx.ColoredPolycategory`（`Core` / `Functor` / `Equipment`）建模——以 1 层 `ColoredPolycategory.mono` 立底世界 `T0`，以 `ColoredPolycategory.lift` 构造语义纤维（严禁空壳 `PolyArrowMap.id _`），以 `ColorFunctor`、`Proarrow`、`ProChain`、`VirtualCell` 与 `SquareCommutes` 承载同态、精化、双模拟与切消，严禁业务模块私自重造平面 `List Color` 复范畴或自造电路归纳类型。
- **常驻服务五层范畴架构（`LojitaCtx/Oracle/*`）**：
  - `Base.lean`：`ServiceBase` 四端口交互底世界 + `ValidChain` + `projCtrl` 抽象解释 `VirtualCell` + Dialectica `: False` 门禁；
  - `Coalg.lean`：`ServiceBase.lift`（`coalgCat` / `serverCat` / `pureCat`）+ 双向非空洞 `ColorFunctor` + 终结性泛性质 + 缓存精化 `FunctorSquareCommutes` + 关系双模拟 `VirtualCell`；
  - `Spec.lean`：极简 4 指令 `KernelOp` / `KernelSig` + `SealLedger` 单调性 `ProChain`/`VirtualCell` + 不可伪造定理；
  - `WireFunctor.lean`：全 4 指令 + 4 应答无粘包往返定理 + 跨签名 `wireEncodeFunctor` + `opCodecSquare`/`replyCodecSquare` + 三步 `ProChain` 端到端切消；
  - `PosixFunctor.lean`：依托冻结 IO 层（`LojitaCtx.Posix.Program` + `LojitaCtx.Io.Buf`）的零 `fuel` 帧机与 `posixClientCat`。
- **零人造 `fuel` 与纯净度纪律**：反应式与流式 I/O 统一采用终余代数最大不动点 `νF`（`PosixMachine` / `Server`）；`LojitaCtx` 下严禁出现 `sorry`、`unsafe`、`partial` 或未审查 `extern`。

## 3. 所有权与进程系统（`Ownership/*`）自举开发与工作区卫生协议

后续开发（包括新版 Lojita System Kernel 及一切客体模块）优先**直接调用**或**按同构原则执行** [`Ownership/README.md`](./Ownership/README.md) 确立的所有权与进程纪律，杜绝工作区杂乱与孤儿进程：

1. **直接调用（可落盘执行的场景）**：
   - **验题/静态编译**：始终经常驻根服务 `lojita-kerneld`（`.lojita/kerneld.sock`）执行 `verify` / `verify-refute` / `build-exe` / `verify-seal`；
   - **沙箱子进程与多路竞速/抢占**：直接复用 `Ownership.PosixFunctor` 的 `spawnIslandFree`、`posixPollAny`（`ppoll`）、`posixAbortMany`（批 `SIGKILL` + `childReap`）与 `mountLocalServerFree` / `lazyActivateOnIncomingMachine` / `unmountLocalServerFree`（由外置配置文件 `activation.conf` 控制常驻或惰性激活），确保退出时子进程与临时目录严格归零。
2. **工作区单持有与 `Transport` 纪律（AI / 多 Agent 协作开发映射）**：
   - **单主工作区对象（`.res` 严格单持有）**：锁定唯一活跃主目录 `lojita-slim-exp`（分支 `refactor/canonical-slim`）；需要并行开发时，按 `SplitEntries` 思想显式划分子树/独立 worktree，合并后立即清理；
   - **进程与守护生命周期（`.ctrl` 反仿射不泄露）**：除根常驻 `lojita-kerneld`（每工作区唯一实例）外，一切临时测试进程、局部服务必须绑定作用域（`withLocalServer`），任务结束前显式回收并核对零残留进程与零临时目录；
   - **老代码显式退场（`Drop: c ⇝ ⊥`）**：废弃 `.sh` 胶水脚本与旧模块时逐步迁移为 `Ownership` 模块或 `.prog` 并核查零旧引用。
