# Lojita System 项目记忆与强制工程规约

## 1. 根常驻内核验证服务（`lojita-kerneld`）强制准则

`lojita-kerneld` 是挂载在 Lojita System 根上的**唯一元层常驻只读验题与已验证编译服务（Root `Driver Server`）**，常驻持有预加载的 `Init + Std + LojitaCtx` 环境、防崩四阶段禁忌分流层（`SyntaxTriage` / `ElabGuard` / `GroundEval` + `SafeCompare` / `CompileGuard`）、单调认知印章账本 `SealLedger` 与内容寻址仓库 `TreeCAS`。

- **常驻端点**：
  - `AF_UNIX` `SOCK_STREAM` Socket：`/root/Documents/Codex/handoffs/Lojita_System/.lojita/kerneld.sock`
  - `TreeCAS` 内容寻址仓库：`/root/Documents/Codex/handoffs/Lojita_System/.lojita/cas`
  - 守护进程日志与 PID：`/root/Documents/Codex/handoffs/Lojita_System/.lojita/kerneld.log`、`.lojita/kerneld.pid`
  - 自检与保活脚本：`./scripts/ensure-kerneld.sh`

- **强制规定（以后所有客体层 / 生成的 Lean 4 代码一律交给该常驻服务）**：
  1. **严禁每次冷启动 `lean` / `lake env lean` 单独验题客体代码**：凡检验、反驳或编译任何客体层模块（`Gen.*`），必须走常驻 `lojita-kerneld`。
  2. **命令行与脚本提交入口（`lojita-kernel-cli`）**：
     ```bash
     # 0. 确认常驻服务在线（若宿主机刚重启会自动后台拉起）
     ./scripts/ensure-kerneld.sh

     # 1. 闭模块完备性与零未兑现公理检验
     .lake/build/bin/lojita-kernel-cli check-closed [--dep dep.lean ...] <main.lean>

     # 2. 开放规约或带子桩的条件胶水检验
     .lake/build/bin/lojita-kernel-cli check-glue [--spec] [--dep dep.lean ...] [--stub stub.lean ...] <main.lean>

     # 3. 规约精化满足检验 (spec ⊑ impl)
     .lake/build/bin/lojita-kernel-cli satisfies [--subspec] [--dep dep.lean ...] [--stub stub.lean ...] <spec.lean> <impl.lean>

     # 4. 形式化不可实现性 (: ⊥) 证伪检验
     .lake/build/bin/lojita-kernel-cli check-refute [--dep dep.lean ...] <spec.lean> <witness.lean>

     # 5. 已验证静态 ELF 编译并落盘（签发不可伪造 ExeSeal）
     .lake/build/bin/lojita-kernel-cli build-exe [--dep dep.lean ...] <main.lean> <Entry.QName> [outBinPath]

     # 6. 核验二进制印章是否确系本常驻内核签发
     .lake/build/bin/lojita-kernel-cli verify-seal <64-hex-sha256> <Entry.QName>
     ```
  3. **程序内（`Harness` 及子进程）调用入口**：
     - 客体层程序（包括 `Harness` 自身与并发 Worker）**只能 `import LojitaCtx.*`**（严禁放开 `import Lean` 或 `import Lojita`）；
     - 通过 `LojitaCtx.Oracle.PosixFunctor` 的零 `fuel` 复函子 `posixClientPolyFunctor` / `runOverUnixOracleIO`（使用 `.netCap` + `.fdIoCap`）连接 `.lojita/kerneld.sock` 验题，使用 `.procCap` 派生子进程。
  4. **元层隔离铁律**：
     - 严禁对元层做在线热替换；
     - Lojita System 内部任何组件与协议均无权关停 `lojita-kerneld`（线协议禁止引入 `stop` 指令；客户端结束仅执行自身连接 `close(fd)`）。

## 2. 范畴式编程与纯净度纪律

- 优先明确**形式化规约**（`LojitaCtx/Oracle/Spec.lean`）与 **Szabo 多色复范畴结构**（`LojitaCtx/Oracle/PolyCat.lean`），再编写保结构复函子（`PolyFunctor`）。
- 反应式与流式 I/O 统一使用余代数生产性状态机（`PosixMachine` / `LojitaCtx.Io.Buf`）或终余代数 `Server`（$\nu F$），禁止在纯协议或流读写中硬塞人造 `fuel` 计数器。
- `LojitaCtx` 下严禁出现 `sorry`、`unsafe`、`partial` 或未审查 `extern`；修改 `LojitaCtx` 或 `runtime` 后必须通过 `./test-g1-purity-and-size.sh`。
