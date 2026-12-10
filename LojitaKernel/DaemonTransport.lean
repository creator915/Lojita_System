import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec

/-
# 常驻编译器多 Worker 隔离池与双通道求值器搬运蓝图（`LojitaKernel.DaemonTransport`）

以规范有色复范畴（`LojitaCtx.ColoredPolycategory`）与常驻服务余代数（`LojitaCtx.Oracle.Coalg` / `Spec`）
严格刻画从“单锁单体 `lojita-kerneld`”向“多 Worker `cgroup v2` 隔离池 + 全类型高速求值器”的搬运（`Transport`）：

## 搬运表（Keep / Lift / Drop）
- **`Keep`**：4 指令协议 `KernelSig`（物理无 `stop`）、`TreeCAS` 内容寻址存储、单调认知印章账本 `SealLedger`
  与冻结底座（`LojitaCtx` / `Lojita` / `Ownership`）。
- **`Lift`**：
  1. 单体余代数 `ServerCoalg KernelSig S_mono` $\rightsquigarrow$ 多 Worker 隔离池余代数 `poolCoalg`：
     无状态编译/校验/求值路由至 `N` 个独立 Worker（含 `cgroup v2` OOM 击毙重建与按 RSS 水位缓存淘汰），
     权威 `SealLedger` 集中驻留协调者；
  2. 证明池化余代数经缓存/Worker 遗忘映射与集中账本模型构成严格余代数同态 `IsCoalgHom`、
     非空洞保色函子 `ColorFunctor`（`coalgFunctorOfHom`）与终余代数双模拟相等（`bisim_unfold_eq`）；
  3. 双通道求值器搬运（`EvalChannel`）：
     - 通道 A（`evalFast`：`ground ⊕ reprBytecode`）不签发任何 `ModSeal`/`ExeSeal`，给出 Dialectica `: False` 反驳门禁；
     - 通道 B（`checkModule`：语法分流 + `CancelToken` RSS 硬中断 + `addDeclCore`）保持零额外公理与单调账本。
- **`Drop`（`c ⇝ ⊥`）**：
  - `evalFast` 仅限 `Nat` 类型的窄实现；
  - `cbv` / `decide_cbv` 无 `CancelToken` RSS 看门狗裸跑；
  - 强制全量预载 Mathlib 与低内存熔断不抢占在途任务。
-/

namespace LojitaKernel.DaemonTransport
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaCtx.Posix

/- ## 1. 通道分离规约（Channel A 非证明求值 vs Channel B 内核校验） -/

/-- 高性能求值器执行通道分类。 -/
inductive EvalEngine where
  | ground       -- 显式栈堆上地面求值（< 1 ms，零 IR 编译）
  | reprBytecode -- 全类型受控 IR 字节码求值（通过编译期类型安全的 `String` 线包装）
  deriving DecidableEq, Repr, Inhabited

/-- 通道 A（`evalFast`）与通道 B（`checkModule`/`buildExe`）在账本效应上的精确分离。 -/
def isLedgerMutating : KernelOp → Bool
  | .checkModule ..   => true
  | .buildExe ..      => true
  | .verifyExeSeal .. => false
  | .evalFast ..      => false

/-- 协调者规范状态：仅含权威单调 `SealLedger`（无任何缓存或 Worker 细节）。 -/
structure CoordModelState where
  ledger : SealLedger

/-- 规范纯语义预言机（对无状态请求仅依赖请求本身，与 Worker 编号、LRU 缓存、OOM 重建完全无关）。 -/
structure PureCompilerOracle where
  checkMod : List ModRef → ModRef → Except Bytes ModSeal
  buildExe : List ModRef → Bytes → Except Bytes ExeSeal
  evalFast : List ModRef → ModRef → Bytes → Except Bytes FastEvalResult

/-- 纯语义协调者单步转移（所有 `ModSeal`/`ExeSeal` 严格单调写入权威账本）。 -/
def coordModelStep (oracle : PureCompilerOracle) (st : CoordModelState)
    (q : KernelOp) : KernelSig.Ret q × CoordModelState :=
  match q with
  | .checkModule deps mod =>
    match oracle.checkMod deps mod with
    | .ok ms =>
      (.ok ms, { ledger := { st.ledger with mintedMods := ms :: st.ledger.mintedMods } })
    | .error e => (.error e, st)
  | .buildExe deps entry =>
    match oracle.buildExe deps entry with
    | .ok es =>
      (.ok es, { ledger := { st.ledger with mintedExes := es :: st.ledger.mintedExes } })
    | .error e => (.error e, st)
  | .verifyExeSeal cand =>
    (.ok (st.ledger.mintedExes.contains cand), st)
  | .evalFast deps mod decl =>
    (oracle.evalFast deps mod decl, st)

def coordModelCoalg (oracle : PureCompilerOracle) : ServerCoalg KernelSig CoordModelState where
  step := coordModelStep oracle

/- ## 2. 多 Worker `cgroup v2` 隔离池状态与余代数 -/

/-- 单个 Worker 槽位的抽象状态：本地 LRU 缓存摘要、内存水位与 OOM 自愈计数。 -/
structure WorkerSlotState (Cache : Type) where
  cache      : Cache
  rssKB      : Nat
  oomRespawn : Nat

/-- 多 Worker 池整体状态：权威账本 + `N` 个隔离 Worker + 调度轮转状态。 -/
structure PoolState (n : Nat) (Cache : Type) where
  ledger   : SealLedger
  workers  : Fin n → WorkerSlotState Cache
  rrCursor : Nat

/-- 池化执行策略：对给定请求选择 Worker、执行后更新该 Worker 本地缓存（或在 OOM 后重置为空缓存并自愈）。 -/
structure PoolPolicy (n : Nat) (Cache : Type) (oracle : PureCompilerOracle) where
  emptyCache : Cache
  pickWorker : Nat → KernelOp → Fin n
  stepWorker :
    (w : WorkerSlotState Cache) → (q : KernelOp) →
    WorkerSlotState Cache
  -- 关键健全性不变式：任意 Worker 的缓存命中/淘汰/OOM 重启绝不改变无状态预言机的语义应答。
  -- （物理实现对应：只读 TreeCAS 共享 + 确定性 Lean 4 编译 + OOM 时返回确定性错误或重建干净缓存）
  workerReply :
    (w : WorkerSlotState Cache) → (q : KernelOp) →
    q.isStateless → KernelSig.Ret q
  reply_sound :
    ∀ w q (h : q.isStateless),
      workerReply w q h = (coordModelStep oracle { ledger := {} } q).1

/-- 多 Worker 池单步转移：
    - `verifyExeSeal` 在协调者本地 $O(1)$ 直答，不占任何 Worker；
    - `checkModule` / `buildExe` / `evalFast` 派发至选定隔离 Worker，应答回流协调者并单调更新权威 `SealLedger`。 -/
def poolStep {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) (st : PoolState n Cache)
    (q : KernelOp) : KernelSig.Ret q × PoolState n Cache :=
  match q with
  | .verifyExeSeal cand =>
    (.ok (st.ledger.mintedExes.contains cand), st)
  | .checkModule deps mod =>
    let idx := pol.pickWorker st.rrCursor (.checkModule deps mod)
    let w := st.workers idx
    let rep := pol.workerReply w (.checkModule deps mod) trivial
    let w' := pol.stepWorker w (.checkModule deps mod)
    let workers' := fun j => if j = idx then w' else st.workers j
    let ledger' := match rep with
      | .ok ms => { st.ledger with mintedMods := ms :: st.ledger.mintedMods }
      | .error _ => st.ledger
    (rep, { ledger := ledger', workers := workers', rrCursor := st.rrCursor + 1 })
  | .buildExe deps entry =>
    let idx := pol.pickWorker st.rrCursor (.buildExe deps entry)
    let w := st.workers idx
    let rep := pol.workerReply w (.buildExe deps entry) trivial
    let w' := pol.stepWorker w (.buildExe deps entry)
    let workers' := fun j => if j = idx then w' else st.workers j
    let ledger' := match rep with
      | .ok es => { st.ledger with mintedExes := es :: st.ledger.mintedExes }
      | .error _ => st.ledger
    (rep, { ledger := ledger', workers := workers', rrCursor := st.rrCursor + 1 })
  | .evalFast deps mod decl =>
    let idx := pol.pickWorker st.rrCursor (.evalFast deps mod decl)
    let w := st.workers idx
    let rep := pol.workerReply w (.evalFast deps mod decl) trivial
    let w' := pol.stepWorker w (.evalFast deps mod decl)
    let workers' := fun j => if j = idx then w' else st.workers j
    (rep, { ledger := st.ledger, workers := workers', rrCursor := st.rrCursor + 1 })

def poolCoalg {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) : ServerCoalg KernelSig (PoolState n Cache) where
  step := poolStep pol

/- ## 3. 范畴搬运主定理：余代数同态、保色函子、终余代数双模拟与单调性 -/

/-- 遗忘投影：丢弃所有 Worker 私有 LRU 缓存、RSS 水位与 OOM 重启计数，仅保留权威账本。 -/
def forgetPool {n : Nat} {Cache : Type} (st : PoolState n Cache) : CoordModelState :=
  { ledger := st.ledger }

/-- **搬运核心定理 1（严格余代数同态 `IsCoalgHom`）**：
    多 Worker 隔离池（无论多少个 Worker、如何 LRU 淘汰、如何 OOM 击毙重建）
    经 `forgetPool` 严格同态于中心化纯规范协调者余代数。 -/
theorem forgetPool_isCoalgHom {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) :
    IsCoalgHom (poolCoalg pol) (coordModelCoalg oracle) forgetPool := by
  intro st q
  cases q with
  | checkModule deps mod =>
    have hrep := pol.reply_sound (st.workers (pol.pickWorker st.rrCursor (.checkModule deps mod)))
      (.checkModule deps mod) trivial
    dsimp only [poolCoalg, coordModelCoalg, poolStep, coordModelStep, forgetPool] at hrep ⊢
    rw [hrep]
    cases oracle.checkMod deps mod with
    | ok ms => exact ⟨rfl, rfl⟩
    | error e => exact ⟨rfl, rfl⟩
  | buildExe deps entry =>
    have hrep := pol.reply_sound (st.workers (pol.pickWorker st.rrCursor (.buildExe deps entry)))
      (.buildExe deps entry) trivial
    dsimp only [poolCoalg, coordModelCoalg, poolStep, coordModelStep, forgetPool] at hrep ⊢
    rw [hrep]
    cases oracle.buildExe deps entry with
    | ok es => exact ⟨rfl, rfl⟩
    | error e => exact ⟨rfl, rfl⟩
  | verifyExeSeal cand =>
    exact ⟨rfl, rfl⟩
  | evalFast deps mod decl =>
    have hrep := pol.reply_sound (st.workers (pol.pickWorker st.rrCursor (.evalFast deps mod decl)))
      (.evalFast deps mod decl) trivial
    dsimp only [poolCoalg, coordModelCoalg, poolStep, coordModelStep, forgetPool] at hrep ⊢
    rw [hrep]
    exact ⟨rfl, rfl⟩

/-- **搬运核心定理 2（非空洞保色函子 `ColorFunctor`）**：
    将余代数同态自动提升为规范有色复范畴之间的严格保色函子 `coalgCat (poolCoalg pol) → coalgCat (coordModelCoalg oracle)`。 -/
def poolTransportFunctor {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) :
    ColorFunctor (stateColorMap KernelSig forgetPool)
      (coalgCat (poolCoalg pol))
      (coalgCat (coordModelCoalg oracle)) :=
  coalgFunctorOfHom (forgetPool_isCoalgHom pol)

/-- **搬运核心定理 3（终余代数观测等价 / 双模拟）**：
    任意多 Worker 池状态 `st` 展开到终余代数 `Server KernelSig`，
    与纯规范模型展开在任意有限/无限多进程交互历史上完全相等。 -/
theorem pool_unfold_eq_model {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) (st : PoolState n Cache) :
    (poolCoalg pol).unfold st = (coordModelCoalg oracle).unfold (forgetPool st) := by
  let R : PoolState n Cache → CoordModelState → Prop := fun p m => forgetPool p = m
  have hBisim : IsBisimulation (poolCoalg pol) (coordModelCoalg oracle) R := by
    intro p m hpm q
    subst hpm
    have h := forgetPool_isCoalgHom pol p q
    exact ⟨h.1.symm, h.2.symm⟩
  exact bisim_unfold_eq hBisim rfl

/-- **搬运核心定理 4（单步与多步账本单调性）**：
    Worker 池任意单步操作（含 OOM 击毙与重建）严格保持权威 `SealLedger` 单调增长。 -/
theorem poolStep_ledger_mono {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) (st : PoolState n Cache) (q : KernelOp) :
    SealLedger.Sub st.ledger (poolStep pol st q).2.ledger := by
  cases q with
  | checkModule deps mod =>
    simp only [poolStep]
    cases pol.workerReply (st.workers (pol.pickWorker st.rrCursor (.checkModule deps mod)))
      (.checkModule deps mod) trivial with
    | ok ms =>
      exact ⟨fun m hm => List.mem_cons_of_mem ms hm, fun e he => he⟩
    | error _ =>
      exact ⟨fun _ h => h, fun _ h => h⟩
  | buildExe deps entry =>
    simp only [poolStep]
    cases pol.workerReply (st.workers (pol.pickWorker st.rrCursor (.buildExe deps entry)))
      (.buildExe deps entry) trivial with
    | ok es =>
      exact ⟨fun m hm => hm, fun e he => List.mem_cons_of_mem es he⟩
    | error _ =>
      exact ⟨fun _ h => h, fun _ h => h⟩
  | verifyExeSeal cand =>
    exact ⟨fun _ h => h, fun _ h => h⟩
  | evalFast deps mod decl =>
    exact ⟨fun _ h => h, fun _ h => h⟩

/-- **Dialectica `: False` 健全性门禁 1（`evalFast` 通道物理上无法伪造印章）**：
    通道 A（`evalFast`）无论返回 `"ground"` 还是 `"bytecode"`（任意 `Repr`/`String` 类型），
    都不可能向 `SealLedger` 注入任何未签发的 `ExeSeal` 或 `ModSeal`。 -/
theorem evalFast_cannot_forge_exeSeal {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) (st : PoolState n Cache)
    (deps : List ModRef) (mod : ModRef) (decl : Bytes) (cand : ExeSeal)
    (hFresh : cand ∉ st.ledger.mintedExes)
    (hForged : cand ∈ (poolStep pol st (.evalFast deps mod decl)).2.ledger.mintedExes) :
    False :=
  hFresh hForged

/-- **Dialectica `: False` 健全性门禁 2（Worker OOM 自愈与缓存重置不丢失已签发印章）**：
    即便任意 Worker 被 Linux `cgroup v2` 击毙并重置为空缓存，协调者已签发印章永不回退。 -/
theorem worker_respawn_preserves_seals {n : Nat} {Cache : Type}
    (st : PoolState n Cache) (victim : Fin n) (emptyCache : Cache) (cand : ExeSeal)
    (hMinted : cand ∈ st.ledger.mintedExes) :
    let st' : PoolState n Cache := {
      st with
      workers := fun j =>
        if j = victim then { cache := emptyCache, rssKB := 0, oomRespawn := (st.workers j).oomRespawn + 1 }
        else st.workers j
    }
    cand ∈ st'.ledger.mintedExes :=
  hMinted

/-- **搬运核心定理 5（完备账本不变式 `SoundKernelLedger`）**：
    多 Worker 隔离池严格满足 `LojitaCtx.Oracle.Spec.SoundKernelLedger`，
    自动继承单步/多步虚装备 `VirtualCell`（`ledgerStepSound` / `ledgerHistorySound`）
    与跨任意并发历史的印章不可伪造定理（`unforged_exe_seal_across_history`）。 -/
theorem pool_soundKernelLedger {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) :
    SoundKernelLedger (poolCoalg pol) (fun st => st.ledger) (fun _ => True) := by
  intro st _
  refine ⟨fun q => ⟨trivial, poolStep_ledger_mono pol st q⟩, fun _ => rfl, fun q => ?_⟩
  cases q with
  | checkModule deps mod =>
    dsimp only [poolCoalg, poolStep, MintOriginPost]
    cases pol.workerReply (st.workers (pol.pickWorker st.rrCursor (.checkModule deps mod)))
      (.checkModule deps mod) trivial with
    | ok _ => exact fun _ h => h
    | error _ => exact fun _ h => h
  | buildExe deps entry =>
    dsimp only [poolCoalg, poolStep, MintOriginPost]
    cases pol.workerReply (st.workers (pol.pickWorker st.rrCursor (.buildExe deps entry)))
      (.buildExe deps entry) trivial with
    | ok es =>
      exact ⟨List.mem_cons_self, fun e he => match List.mem_cons.mp he with
        | Or.inl hEq => Or.inr hEq
        | Or.inr hIn => Or.inl hIn⟩
    | error _ => exact fun _ h => h
  | verifyExeSeal _ =>
    exact fun _ h => h
  | evalFast _ _ _ =>
    exact fun _ h => h

/-- **虚装备单步 2-胞腔**：多 Worker 池单步演化经 `projLedger` 投影必落入单调偏序虚箭头 `ledgerSubPro`。 -/
def pool_ledgerStepCell {n : Nat} {Cache : Type} {oracle : PureCompilerOracle}
    (pol : PoolPolicy n Cache oracle) (q : KernelOp) :=
  ledgerStepSound (pool_soundKernelLedger pol) q

end LojitaKernel.DaemonTransport
