import LojitaCtx.Oracle.Coalg
import LojitaCtx.Posix.Types

/-!
# 常驻编译器服务 4 指令规约与单调印章账本蓝图（`LojitaCtx.Oracle.Spec`）

## 本文件用到的范畴式编程核心原语（来自 `ColoredPolycategory`、`Base` 与 `Coalg`）
- **核心层（`Core`）**：`Boundary`、`Hyperedge`、`ColorTree.mono`、`PolyArrow`、`ColoredPolycategory`、`baseProjection`。
- **函子层（`Functor`）**：`ColorMap`、`PolyArrowMap` / `PolyArrowMap.edge_eq`、`PolyProfunctorMap`、`ColorFunctor`、`Proarrow`。
- **虚装备层（`Equipment`）**：`companion`、`vcompProf`、`composeArrow`、`ProChain`、`evalChain`、`VirtualCell`。
- **底世界与余代数层（`Base` / `Coalg`）**：`ServiceBase.lift`、`coalgCat`、`serverCat`、`restrictCoalg`、
  `stepStateMap`、`serverCat_terminal`、`multi_process_non_interference`。

## 结构总览（彻底废除平面 `DataSort`/`SpecPort`/`KernelHom` 壳，完全复用 `Base` + `Coalg`）
1. **极简 4 指令编译器协议 `KernelOp` 与容器签名 `KernelSig`**（物理上无 `stop` 构造子）：
   - `checkModule`：防爆分流 + 诚信底线验题 → `ModSeal`；
   - `buildExe`：入口验证 + 静态 ELF 编译写入 `TreeCAS` → `ExeSeal`；
   - `verifyExeSeal`：查询单调印章账本 → `Bool`；
   - `evalFast`：显式高性能闭项计算器通道（与内核 TCB 分离）→ `FastEvalResult`。
2. **`KernelSpecCat := serverCat KernelSig` 与 `T0` / 终结性 / 无干扰自动继承**：
   - 直接复用 `Coalg` 的 `serverCat` 与 `coalgCat`，零重复建模；
   - 自动继承 `NoCtrl`（`kernelSpecCat_arrow_noCtrl` / `kernelSpecCat_baseProjection_noCtrl`）、
     终余代数唯一性（`kernelCoalg_terminal`）与无状态指令多进程无干扰（`kernel_stateless_non_interference`）。
3. **单调认知印章账本的虚装备抽象解释（`VirtualCell` + `ProChain`）与不可伪造定理**：
   - 将偏序 `SealLedger.Sub` 编码为虚装备预序虚箭头 `ledgerSubPro : Proarrow LedgerTree LedgerTree`，
     并证 `vcompProf` 传递闭合；
   - 将任意多进程历史 `hs : List KernelOp` 编码为 `historyChain : ProChain`，证明单步与多步历史均诱导
     非空洞虚装备 2-胞腔 `ledgerStepSound` / `ledgerHistorySound : VirtualCell`（并给出反向提取 `ledgerStepSub_of_sound`）；
   - 证明认知印章不可伪造定理 `unforged_exe_seal_across_history`。
-/

namespace LojitaCtx.Oracle
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix

/-! ## 1. 极简 4 指令编译器协议与认知印章 -/

/-- 模块引用：原始 UTF-8 源码字节，或 64 字符十六进制 `TreeCAS` SHA-256 摘要。 -/
inductive ModRef where
  | inline  (src : Bytes)
  | casBlob (sha256 : Bytes)
  deriving Repr, Inhabited

def ModRef.ctorIdx : ModRef → Nat
  | .inline _  => 0
  | .casBlob _ => 1
deriving instance DecidableEq, BEq for ModRef

/-- 模块验题通过印章（通过防爆分流与零 `sorry`/不安全逃逸审计）。 -/
structure ModSeal where
  snapHash : Bytes
  modName  : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- 兼容旧命名的别名（供阶段 3 `Ownership` 平滑迁移）。 -/
abbrev ClosedSeal := ModSeal

/-- 已验证静态 Linux ELF 二进制印章（实体存于 `TreeCAS`）。 -/
structure ExeSeal where
  binBlobHash : Bytes
  entry       : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- 显式高性能闭项求值器返回结果（`engine` 标注 `"ground"` 或 `"bytecode"`，与内核 TCB 明确区分）。 -/
structure FastEvalResult where
  engine : Bytes
  value  : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- 根常驻编译器服务 `lojita-kerneld` 的极简 4 指令（**物理上无 `stop` 指令**）。 -/
inductive KernelOp where
  | checkModule   (deps : List ModRef) (mod : ModRef)
  | buildExe      (deps : List ModRef) (entry : Bytes)
  | verifyExeSeal (exe : ExeSeal)
  | evalFast      (deps : List ModRef) (mod : ModRef) (declName : Bytes)
  deriving Repr, Inhabited

def KernelOp.ctorIdx : KernelOp → Nat
  | .checkModule ..   => 0
  | .buildExe ..      => 1
  | .verifyExeSeal .. => 2
  | .evalFast ..      => 3
deriving instance DecidableEq, BEq for KernelOp

/-- 纯数学无状态操作谓词（用于缓存/淘汰透明性与多进程无干扰定理）。 -/
def KernelOp.isStateless : KernelOp → Prop
  | .verifyExeSeal _ => False
  | _                => True

inductive KernelRetKind where
  | modSeal | exeSeal | sealValid | fastEval
  deriving Repr, Inhabited

def KernelRetKind.ctorIdx : KernelRetKind → Nat
  | .modSeal   => 0
  | .exeSeal   => 1
  | .sealValid => 2
  | .fastEval  => 3
deriving instance DecidableEq, BEq for KernelRetKind

def KernelRetKind.Payload : KernelRetKind → Type
  | .modSeal   => ModSeal
  | .exeSeal   => ExeSeal
  | .sealValid => Bool
  | .fastEval  => FastEvalResult

def KernelOp.retKind : KernelOp → KernelRetKind
  | .checkModule ..   => .modSeal
  | .buildExe ..      => .exeSeal
  | .verifyExeSeal .. => .sealValid
  | .evalFast ..      => .fastEval

abbrev KernelReply (k : KernelRetKind) : Type :=
  Except Bytes k.Payload

/-- 根常驻编译器服务的容器签名 `KernelSig` 与零 `fuel` 终余代数类型 `KernelServer`。 -/
def KernelSig : Sig where
  Op  := KernelOp
  Ret := fun q => KernelReply q.retKind

abbrev KernelServer : Type := Server KernelSig

/-! ## 2. 直接实例化 `ServiceBase.lift`（零自造电路壳，自动继承全部底座性质） -/

/-- 根常驻编译器服务的标准终余代数有色复范畴（`ServiceBase.lift` 实例）。 -/
abbrev KernelSpecCat :
    ColoredPolycategory.{0, 0} (ServiceLiftedTree KernelSig KernelServer) :=
  serverCat KernelSig

/-- 任意具体有状态编译器守护进程实现的有色复范畴。 -/
abbrev KernelCoalgCat {S : Type} (c : ServerCoalg KernelSig S) :
    ColoredPolycategory.{0, 0} (ServiceLiftedTree KernelSig S) :=
  coalgCat c

/-- 自动继承 `T0` 不可关停门禁：`KernelSpecCat` 每条多箭头均不含 `.ctrl`。 -/
theorem kernelSpecCat_arrow_noCtrl (a : KernelSpecCat.ArrowIdx) :
    NoCtrl (KernelSpecCat.arrowEdge a).1 ∧ NoCtrl (KernelSpecCat.arrowEdge a).2 :=
  coalgCat_arrow_noCtrl (Server.coalg KernelSig) a

/-- 经 `baseProjection` 投回底空间仍满足 `NoCtrl`。 -/
theorem kernelSpecCat_baseProjection_noCtrl (a : KernelSpecCat.baseProjection.ArrowIdx) :
    NoCtrl (KernelSpecCat.baseProjection.arrowEdge a).1 ∧
    NoCtrl (KernelSpecCat.baseProjection.arrowEdge a).2 :=
  coalgCat_baseProjection_noCtrl (Server.coalg KernelSig) a

/-- 终余代数泛性质实例化：从任意具体编译器实现指向 `KernelSpecCat` 的保色函子唯一确定为 `c.unfold`。 -/
theorem kernelCoalg_terminal {S : Type} (c : ServerCoalg KernelSig S)
    (f : S → KernelServer)
    (F : ColorFunctor (stateColorMap KernelSig f) (KernelCoalgCat c) KernelSpecCat) :
    f = c.unfold :=
  serverCat_terminal c f F

/-- 无状态编译器指令（`checkModule`/`buildExe`/`evalFast`）的多进程并发无干扰定理。 -/
theorem kernel_stateless_non_interference {S : Type}
    {c : ServerCoalg KernelSig S} {inv : S → Prop} {spec : (q : KernelOp) → KernelSig.Ret q}
    (hRef : RefinesSpecOn KernelOp.isStateless c inv spec) {s₀ : S} (hInit : inv s₀)
    (noise : List KernelOp) (ownPrefix : List KernelOp) {q : KernelOp} (hStateless : q.isStateless) :
    ((c.unfold s₀).after noise).replyAt ownPrefix q = spec q :=
  multi_process_non_interference hRef hInit noise ownPrefix hStateless

/-! ## 3. 单调认知印章账本、虚装备 `VirtualCell` 单调精化与不可伪造定理 -/

structure SealLedger where
  mintedMods : List ModSeal := []
  mintedExes : List ExeSeal := []
  deriving Repr, DecidableEq, Inhabited

def SealLedger.Sub (L₁ L₂ : SealLedger) : Prop :=
  (∀ m ∈ L₁.mintedMods, m ∈ L₂.mintedMods) ∧
  (∀ e ∈ L₁.mintedExes, e ∈ L₂.mintedExes)

theorem SealLedger.sub_refl (L : SealLedger) : L.Sub L :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem SealLedger.sub_trans {L₁ L₂ L₃ : SealLedger}
    (h₁₂ : L₁.Sub L₂) (h₂₃ : L₂.Sub L₃) : L₁.Sub L₃ :=
  ⟨fun m h => h₂₃.1 m (h₁₂.1 m h), fun e h => h₂₃.2 e (h₁₂.2 e h)⟩

def MintOriginPost (L L' : SealLedger) : (q : KernelOp) → KernelSig.Ret q → Prop
  | .buildExe _ _, .ok minted =>
      minted ∈ L'.mintedExes ∧ ∀ e ∈ L'.mintedExes, e ∈ L.mintedExes ∨ e = minted
  | _, _ =>
      ∀ e ∈ L'.mintedExes, e ∈ L.mintedExes

/-- 根常驻服务印章账本的完备性不变式：单调增长、精确核验、且新 `ExeSeal` 仅由 `buildExe` 签发。 -/
def SoundKernelLedger {S : Type} (c : ServerCoalg KernelSig S)
    (ledgerOf : S → SealLedger) (inv : S → Prop) : Prop :=
  ∀ (s : S), inv s →
    (∀ (q : KernelOp), inv (c.step s q).2 ∧ (ledgerOf s).Sub (ledgerOf (c.step s q).2)) ∧
    (∀ (cand : ExeSeal),
      (c.step s (.verifyExeSeal cand)).1 = .ok ((ledgerOf s).mintedExes.contains cand)) ∧
    (∀ (q : KernelOp), MintOriginPost (ledgerOf s) (ledgerOf (c.step s q).2) q (c.step s q).1)

/-! ### 3.1 账本单调性的虚装备抽象解释（`projLedger` + `ledgerSubPro` + `VirtualCell`） -/

/-- 抽象账本域颜色树。 -/
abbrev LedgerTree : ColorTree.{0, 0} := ColorTree.mono SealLedger _root_.id

/-- 将账本单调偏序 `SealLedger.Sub` 直接编码为虚装备预序虚箭头 `Proarrow LedgerTree LedgerTree`。 -/
def ledgerSubPro : Proarrow.{0, 0} LedgerTree LedgerTree :=
  .mk { p : SealLedger × SealLedger // p.1.Sub p.2 }
      (fun ⟨⟨L₁, L₂⟩, _⟩ => .base (Hyperedge.unary L₁ L₂))

/-- 保色抽象投影：将受不变式约束的服务状态投影到账本域 `LedgerTree`。 -/
def projLedger {S : Type} {inv : S → Prop} (ledgerOf : S → SealLedger) :
    ColorMap.{0, 0} (StateTree { s : S // inv s }) LedgerTree :=
  .color (fun s => ledgerOf s.1) (fun s => .point s (ledgerOf s.1))

/-- 将任意有限请求历史 `hs : List KernelOp` 直接编码为虚装备状态演化链 `ProChain`。 -/
def historyChain {S : Type} (c : ServerCoalg KernelSig S) :
    List KernelOp → ProChain.{0, 0} (StateTree S) (StateTree S)
  | []      => .nil (StateTree S)
  | q :: qs => .cons (companion (stepStateMap c q)) (historyChain c qs)

/-- `SoundKernelLedger` 诱导受限不变式余代数。 -/
def soundRestrictCoalg {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) :
    ServerCoalg KernelSig { s : S // inv s } :=
  restrictCoalg c inv (fun s hs q => ((hSound s hs).1 q).1)

/-- **单步账本单调性虚装备 2-胞腔（`VirtualCell`）**：
    每条请求 `q` 的具体状态演化沿 `projLedger` 投影后，必然落入单调偏序 `ledgerSubPro`。 -/
def ledgerStepSound {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) (q : KernelOp) :
    VirtualCell (projLedger (inv := inv) ledgerOf) (projLedger (inv := inv) ledgerOf)
      (.single (companion (stepStateMap (soundRestrictCoalg hSound) q)))
      ledgerSubPro :=
  .mk
    (fun s => ⟨(ledgerOf s.1, ledgerOf (c.step s.1 q).2), ((hSound s.1 s.2).1 q).2⟩)
    (fun _ => .baseOfEq _ _ rfl)

/-- **反向提取（证明 `ledgerStepSound` 绝非空壳）**：
    由 `VirtualCell` 直接提取具体单步转移的账本单调性 `(ledgerOf s.1).Sub (ledgerOf (c.step s.1 q).2)`。 -/
theorem ledgerStepSub_of_sound {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hInv : ∀ s, inv s → ∀ q, inv (c.step s q).2) (q : KernelOp)
    (cell : VirtualCell (projLedger (inv := inv) ledgerOf) (projLedger (inv := inv) ledgerOf)
      (.single (companion (stepStateMap (restrictCoalg c inv hInv) q)))
      ledgerSubPro) :
    ∀ (s : S), inv s → (ledgerOf s).Sub (ledgerOf (c.step s q).2) := by
  cases cell with
  | mk mapK hetM =>
      intro s hs
      let sv : { s : S // inv s } := ⟨s, hs⟩
      rcases hMap : mapK sv with ⟨⟨L₁, L₂⟩, hSub⟩
      have hEdge := PolyArrowMap.edge_eq (hetM sv)
      rw [hMap] at hEdge
      dsimp only [projLedger, stepStateMap, restrictCoalg, companion, ColorMap.isPoint,
        ColorMap.mapObj, PolyArrow.edge, Hyperedge.map, Hyperedge.unary, Boundary.map, Boundary.unit] at hEdge
      have h1 := congrArg Prod.fst hEdge
      have h2 := congrArg Prod.snd hEdge
      injection h1 with _ hf1
      injection h2 with _ hf2
      have hL₁ : ledgerOf s = L₁ := congrFun hf1 PUnit.unit
      have hL₂ : ledgerOf (c.step s q).2 = L₂ := congrFun hf2 PUnit.unit
      subst hL₁
      subst hL₂
      exact hSub

private theorem isBase_of_map {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} :
    PolyArrowMap cmIn cmOut a₁ a₂ → a₁.isLifted = a₂.isLifted
  | .base _ _ _ => rfl
  | .lifted _ _ _ _ => rfl

private def composeArrowToLedger {S : Type} (proj : ColorMap.{0, 0} (StateTree S) LedgerTree)
    {a₁ a₂ : PolyArrow (StateTree S).subColor (StateTree S).subColor}
    {L₁ L₂ L₂' L₃ : SealLedger}
    (am₁ : PolyArrowMap proj.sub proj.sub a₁ (.base (Hyperedge.unary L₁ L₂)))
    (am₂ : PolyArrowMap proj.sub proj.sub a₂ (.base (Hyperedge.unary L₂' L₃)))
    (comp : Composable a₁ a₂) :
    PolyArrowMap proj.sub proj.sub (composeArrow a₁ a₂ comp) (.base (Hyperedge.unary L₁ L₃)) := by
  have hE₁ := PolyArrowMap.edge_eq am₁
  have hE₂ := PolyArrowMap.edge_eq am₂
  have hB₁ := isBase_of_map am₁
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      cases eA with | mk inA midA =>
      cases eB with | mk midB outB =>
      have h1 : Boundary.map proj.mapObj inA = Boundary.unit L₁ := congrArg Prod.fst hE₁
      have h2 : Boundary.map proj.mapObj outB = Boundary.unit L₃ := congrArg Prod.snd hE₂
      exact .baseOfEq _ _ (Prod.ext h1 h2)
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ => exact Bool.noConfusion hB₁

private def vcompLedgerSub {S : Type} (proj : ColorMap.{0, 0} (StateTree S) LedgerTree)
    {P₁ P₂ : Proarrow.{0, 0} (StateTree S) (StateTree S)}
    (pm₁ : PolyProfunctorMap proj.sub proj.sub P₁ ledgerSubPro)
    (pm₂ : PolyProfunctorMap proj.sub proj.sub P₂ ledgerSubPro) :
    PolyProfunctorMap proj.sub proj.sub (vcompProf P₁ P₂) ledgerSubPro :=
  match P₁, P₂, pm₁, pm₂ with
  | .mk _ het₁, .mk _ het₂, .mk mapK₁ hetM₁, .mk mapK₂ hetM₂ =>
      let mapPair (k₁ : _) (k₂ : _) (comp : Composable (het₁ k₁) (het₂ k₂)) :
          { p : SealLedger × SealLedger // p.1.Sub p.2 } :=
        let p₁ := mapK₁ k₁
        let p₂ := mapK₂ k₂
        have hMidL : p₁.1.2 = p₂.1.1 := by
          have hE₁ := PolyArrowMap.edge_eq (hetM₁ k₁)
          have hE₂ := PolyArrowMap.edge_eq (hetM₂ k₂)
          have hOut₁ := congrArg Prod.snd hE₁
          have hIn₂  := congrArg Prod.fst hE₂
          rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
          have hSame : Boundary.map proj.mapObj (het₁ k₁).edge.2 =
                       Boundary.map proj.mapObj (het₂ k₂).edge.1 :=
            congrArg (Boundary.map proj.mapObj) hMid
          have hEq : Boundary.unit p₁.1.2 = Boundary.unit p₂.1.1 :=
            hOut₁.symm.trans (hSame.trans hIn₂)
          injection hEq with _ hf
          exact congrFun hf PUnit.unit
        ⟨(p₁.1.1, p₂.1.2), SealLedger.sub_trans p₁.2 (hMidL ▸ p₂.2)⟩
      .mk (fun ⟨k₁, k₂, comp⟩ => mapPair k₁ k₂ comp)
          (fun ⟨k₁, k₂, comp⟩ => composeArrowToLedger proj (hetM₁ k₁) (hetM₂ k₂) comp)

private def evalHistorySoundAux {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) :
    (P : Proarrow.{0, 0} (StateTree { s : S // inv s }) (StateTree { s : S // inv s })) →
    (hs : List KernelOp) →
    PolyProfunctorMap (projLedger (inv := inv) ledgerOf).sub (projLedger (inv := inv) ledgerOf).sub
      P ledgerSubPro →
    PolyProfunctorMap (projLedger (inv := inv) ledgerOf).sub (projLedger (inv := inv) ledgerOf).sub
      (evalChainAux P (historyChain (soundRestrictCoalg hSound) hs)) ledgerSubPro
  | _, [],      pmP => pmP
  | _, q :: qs, pmP =>
      vcompLedgerSub (projLedger (inv := inv) ledgerOf) pmP
        (evalHistorySoundAux hSound _ qs (ledgerStepSound hSound q))

/-- **多步历史账本单调性虚装备 2-胞腔（`ProChain` + `VirtualCell`）**：
    跨任意多进程请求历史 `hs`，整条演化链 `historyChain` 经 `evalChain` 切消后依然满足账本单调精化。 -/
def ledgerHistorySound {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) (hs : List KernelOp) :
    VirtualCell (projLedger (inv := inv) ledgerOf) (projLedger (inv := inv) ledgerOf)
      (historyChain (soundRestrictCoalg hSound) hs) ledgerSubPro :=
  match hs with
  | [] =>
      .mk (fun s => ⟨(ledgerOf s.1, ledgerOf s.1), SealLedger.sub_refl (ledgerOf s.1)⟩)
          (fun _ => .baseOfEq _ _ rfl)
  | q :: qs =>
      evalHistorySoundAux hSound _ qs (ledgerStepSound hSound q)

/-! ### 3.2 认知印章不可伪造定理 -/

def MintedAlongHistory {S : Type} (c : ServerCoalg KernelSig S) (s₀ : S)
    (hs : List KernelOp) (cand : ExeSeal) : Prop :=
  ∃ (pre post : List KernelOp) (deps : List ModRef) (entry : Bytes),
    hs = pre ++ (.buildExe deps entry) :: post ∧
    (c.step (c.runHistory s₀ pre) (.buildExe deps entry)).1 = .ok cand

private theorem ledger_mem_origin {S : Type} {c : ServerCoalg KernelSig S}
    {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv) :
    ∀ (hs : List KernelOp) {s₀ : S}, inv s₀ →
      inv (c.runHistory s₀ hs) ∧
      ∀ cand ∈ (ledgerOf (c.runHistory s₀ hs)).mintedExes,
        cand ∈ (ledgerOf s₀).mintedExes ∨ MintedAlongHistory c s₀ hs cand
  | [], s₀, hInv => ⟨hInv, fun _ h => Or.inl h⟩
  | q :: qs, s₀, hInv => by
    rcases hSound s₀ hInv with ⟨hStepInv, _, hMint⟩
    have hInv1 : inv (c.step s₀ q).2 := (hStepInv q).1
    rcases ledger_mem_origin hSound qs hInv1 with ⟨hInvEnd, hOriginTail⟩
    refine ⟨hInvEnd, fun cand hMemEnd => ?_⟩
    rcases hOriginTail cand hMemEnd with hInStep1 | ⟨pre, post, deps, entry, hEq, hOk⟩
    · cases q with
      | buildExe d e =>
        cases hRep : (c.step s₀ (.buildExe d e)).1 with
        | error _ =>
          have hM := hMint (.buildExe d e)
          rw [hRep] at hM
          exact Or.inl (hM cand hInStep1)
        | ok m =>
          have hM := hMint (.buildExe d e)
          rw [hRep] at hM
          rcases hM.2 cand hInStep1 with hOld | rfl
          · exact Or.inl hOld
          · exact Or.inr ⟨[], qs, d, e, rfl, hRep⟩
      | checkModule a b => exact Or.inl ((hMint (.checkModule a b)) cand hInStep1)
      | verifyExeSeal a => exact Or.inl ((hMint (.verifyExeSeal a)) cand hInStep1)
      | evalFast a b d  => exact Or.inl ((hMint (.evalFast a b d)) cand hInStep1)
    · exact Or.inr ⟨q :: pre, post, deps, entry, by rw [hEq]; rfl, hOk⟩

/-- **认知印章不可伪造定理**：
    从空账本出发，跨任意多进程历史 `hs`，`verifyExeSeal cand = .ok true` 仅当 `cand` 确系
    本常驻服务在历史中通过 `buildExe` 亲手编译签发。 -/
theorem unforged_exe_seal_across_history {S : Type}
    {c : ServerCoalg KernelSig S} {ledgerOf : S → SealLedger} {inv : S → Prop}
    (hSound : SoundKernelLedger c ledgerOf inv)
    {s₀ : S} (hInit : inv s₀) (hEmpty : (ledgerOf s₀).mintedExes = [])
    (hs : List KernelOp) (cand : ExeSeal)
    (hAccepted : (c.unfold s₀).replyAt hs (.verifyExeSeal cand) = .ok true) :
    MintedAlongHistory c s₀ hs cand := by
  rcases ledger_mem_origin hSound hs hInit with ⟨hInvHs, hOrigin⟩
  have hVerifyEq := (hSound (c.runHistory s₀ hs) hInvHs).2.1 cand
  dsimp only [ServerCoalg.unfold] at hAccepted
  rw [hVerifyEq] at hAccepted
  injection hAccepted with hBool
  have hMem : cand ∈ (ledgerOf (c.runHistory s₀ hs)).mintedExes :=
    List.contains_iff_mem.mp hBool
  rcases hOrigin cand hMem with hInInit | hMinted
  · rw [hEmpty] at hInInit
    exact False.elim (List.not_mem_nil hInInit)
  · exact hMinted

end LojitaCtx.Oracle
