import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import Ownership.Spec

namespace LojitaOrch.Spec
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle Ownership.Spec

/-
# 分形持久节点编排规约与硬门禁蓝图（`LojitaOrch.Spec`）

全部复用仓库已有成熟范畴底座（零临时造范畴壳、零 `sorry`/`partial`/`fuel`）：
- `LojitaCtx.ColoredPolycategory`（`ColorTree`、`ColorMap`、`Proarrow`、`VirtualCell`）；
- `LojitaCtx.Oracle.Coalg`（`Sig`、`ServerCoalg`、`coalgCat` = `ServiceBase.lift`、`coalgCat_arrow_noCtrl`）；
- `LojitaCtx.Oracle.Spec`（`ModSeal`、单调账本 `VirtualCell` 抽象解释范式）；
- `Ownership.Spec`（静态目录对象 `ResSt`）。

本蓝图形式化锁定三条不可绕过的编排门禁：
1. **单调账本门禁**：任意操作 `q : NodeOp` 均诱导非空洞虚装备 2-胞腔 `nodeLedgerStepSound : VirtualCell`，
   `solved` 与 `refuted` 只增不删（并附反向提取定理 `nodeLedgerStepSub_of_sound`）；
2. **反驳永久短路门禁**：一旦某键 `k` 写入 `refuted`，沿任意后续历史 `hs : List NodeOp` 推进，
   任何以 `k` 为目标或前提的 `checkGate` 必返回阻断印章（`refuted_gate_permanent`）；
3. **一致性账本门禁**：已被证伪的键永远无法再记入 `solved`（`cannot_record_solved_after_refuted`）。
-/

/- ## 1. 单节点静态目录形状（`Ownership.Spec.ResSt`）与单调账本 -/

def asciiBytes (s : String) : Bytes := s.toUTF8.data.toList

/-- 持久节点标准静态所有权目录对象 `s : ResSt`。 -/
def nodeResSt : ResSt :=
  .dir [
    (asciiBytes "spec",  .dir []),
    (asciiBytes "src",   .dir []),
    (asciiBytes ".node", .dir [
      (asciiBytes "ledger",    .file .bytes),
      (asciiBytes "session",   .file .bytes),
      (asciiBytes "node.conf", .file .bytes)
    ])
  ]

/-- 单节点单调认知印章账本：`solved` 与 `refuted` 均只接受 `lojita-kerneld` 签发的 `ModSeal`。 -/
structure NodeLedger where
  solved  : List (Bytes × ModSeal) := []
  refuted : List (Bytes × ModSeal) := []
  deriving Repr, DecidableEq, Inhabited

def NodeLedger.Sub (L₁ L₂ : NodeLedger) : Prop :=
  (∀ e ∈ L₁.solved, e ∈ L₂.solved) ∧
  (∀ e ∈ L₁.refuted, e ∈ L₂.refuted)

theorem NodeLedger.sub_refl (L : NodeLedger) : L.Sub L :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem NodeLedger.sub_trans {L₁ L₂ L₃ : NodeLedger}
    (h₁₂ : L₁.Sub L₂) (h₂₃ : L₂.Sub L₃) : L₁.Sub L₃ :=
  ⟨fun e h => h₂₃.1 e (h₁₂.1 e h), fun e h => h₂₃.2 e (h₁₂.2 e h)⟩

def lookupSeal (k : Bytes) : List (Bytes × ModSeal) → Option ModSeal
  | []           => none
  | (k', s) :: r => if k' == k then some s else lookupSeal k r

def lookupAnyRefuted (refuted : List (Bytes × ModSeal)) : List Bytes → Option (Bytes × ModSeal)
  | []      => none
  | k :: ks =>
    match lookupSeal k refuted with
    | some s => some (k, s)
    | none   => lookupAnyRefuted refuted ks

/-- 单节点持久化状态：账本 + 后端无关会话槽位 `(backend, sessionRef)`。 -/
structure NodeState where
  ledger     : NodeLedger := {}
  backend    : Bytes := []
  sessionRef : Bytes := []
  deriving Repr, DecidableEq, Inhabited

/- ## 2. 节点服务签名 `NodeSig`、余代数 `nodeCoalg` 与 `ServiceBase.lift` -/

inductive NodeOp where
  | checkGate     (target : Bytes) (premises : List Bytes)
  | recordSolved  (key : Bytes) (mSeal : ModSeal)
  | recordRefuted (key : Bytes) (mSeal : ModSeal)
  | lookupSolved  (key : Bytes)
  | getSession
  | setSession    (backend sessionRef : Bytes)
  deriving Repr, DecidableEq, Inhabited

def NodeOp.Ret : NodeOp → Type
  | .checkGate ..     => Option (Bytes × ModSeal)
  | .recordSolved ..  => Bool
  | .recordRefuted .. => Unit
  | .lookupSolved ..  => Option ModSeal
  | .getSession       => Bytes × Bytes
  | .setSession ..    => Unit

def NodeSig : Sig where
  Op  := NodeOp
  Ret := NodeOp.Ret

/-- 单节点核心余代数（零 `fuel`、纯总函数）：
    - `checkGate` 优先检测 `target :: premises` 是否命中 `refuted`；
    - `recordSolved` 若命中 `refuted` 则拒绝写入返回 `false`；
    - `recordRefuted` 单调追加 `refuted`。 -/
def nodeCoalg : ServerCoalg NodeSig NodeState where
  step s
    | .checkGate target premises =>
        (lookupAnyRefuted s.ledger.refuted (target :: premises), s)
    | .recordSolved key mSeal =>
        match lookupSeal key s.ledger.refuted with
        | some _ => (false, s)
        | none   =>
            (true, { s with ledger := { s.ledger with solved := (key, mSeal) :: s.ledger.solved } })
    | .recordRefuted key mSeal =>
        ((), { s with ledger := { s.ledger with refuted := (key, mSeal) :: s.ledger.refuted } })
    | .lookupSolved key =>
        (lookupSeal key s.ledger.solved, s)
    | .getSession =>
        ((s.backend, s.sessionRef), s)
    | .setSession backend ref =>
        ((), { s with backend := backend, sessionRef := ref })

/-- 直接实例化 `ServiceBase.lift`（零自造范畴壳），自动继承 `NoCtrl`。 -/
abbrev NodeCat : ColoredPolycategory.{0, 0} (ServiceLiftedTree NodeSig NodeState) :=
  coalgCat nodeCoalg

theorem nodeCat_arrow_noCtrl (a : NodeCat.ArrowIdx) :
    NoCtrl (NodeCat.arrowEdge a).1 ∧ NoCtrl (NodeCat.arrowEdge a).2 :=
  coalgCat_arrow_noCtrl nodeCoalg a

/- ## 3. 虚装备单调性 `VirtualCell` 与反驳永久短路定理 -/

abbrev NodeLedgerTree : ColorTree.{0, 0} := ColorTree.mono NodeLedger _root_.id

def nodeLedgerSubPro : Proarrow.{0, 0} NodeLedgerTree NodeLedgerTree :=
  .mk { p : NodeLedger × NodeLedger // p.1.Sub p.2 }
      (fun ⟨⟨L₁, L₂⟩, _⟩ => .base (Hyperedge.unary L₁ L₂))

def projNodeLedger : ColorMap.{0, 0} (StateTree NodeState) NodeLedgerTree :=
  .color (fun s => s.ledger) (fun s => .point s s.ledger)

theorem nodeCoalg_step_sub (s : NodeState) (q : NodeOp) :
    s.ledger.Sub (nodeCoalg.step s q).2.ledger := by
  cases q with
  | checkGate _ _ => exact NodeLedger.sub_refl _
  | recordSolved key mSeal =>
      dsimp only [nodeCoalg]
      cases h : lookupSeal key s.ledger.refuted with
      | some _ => exact NodeLedger.sub_refl _
      | none   => exact ⟨fun _ he => List.mem_cons_of_mem _ he, fun _ he => he⟩
  | recordRefuted _ _ =>
      exact ⟨fun _ he => he, fun _ he => List.mem_cons_of_mem _ he⟩
  | lookupSolved _ => exact NodeLedger.sub_refl _
  | getSession => exact NodeLedger.sub_refl _
  | setSession _ _ => exact NodeLedger.sub_refl _

/-- **单步账本单调性虚装备 2-胞腔（`VirtualCell`）**。 -/
def nodeLedgerStepSound (q : NodeOp) :
    VirtualCell projNodeLedger projNodeLedger
      (.single (companion (stepStateMap nodeCoalg q)))
      nodeLedgerSubPro :=
  .mk
    (fun s => ⟨(s.ledger, (nodeCoalg.step s q).2.ledger), nodeCoalg_step_sub s q⟩)
    (fun _ => .baseOfEq _ _ rfl)

/-- **反向提取（证明 `nodeLedgerStepSound` 非空壳）**。 -/
theorem nodeLedgerStepSub_of_sound (q : NodeOp)
    (cell : VirtualCell projNodeLedger projNodeLedger
      (.single (companion (stepStateMap nodeCoalg q)))
      nodeLedgerSubPro) :
    ∀ s : NodeState, s.ledger.Sub (nodeCoalg.step s q).2.ledger := by
  cases cell with
  | mk mapK hetM =>
      intro s
      rcases hMap : mapK s with ⟨⟨L₁, L₂⟩, hSub⟩
      have hEdge := PolyArrowMap.edge_eq (hetM s)
      rw [hMap] at hEdge
      dsimp only [projNodeLedger, stepStateMap, companion, ColorMap.isPoint,
        ColorMap.mapObj, PolyArrow.edge, Hyperedge.map, Hyperedge.unary,
        Boundary.map, Boundary.unit] at hEdge
      have h1 := congrArg Prod.fst hEdge
      have h2 := congrArg Prod.snd hEdge
      injection h1 with _ hf1
      injection h2 with _ hf2
      have hL₁ : s.ledger = L₁ := congrFun hf1 PUnit.unit
      have hL₂ : (nodeCoalg.step s q).2.ledger = L₂ := congrFun hf2 PUnit.unit
      subst hL₁; subst hL₂
      exact hSub

/-- 沿任意有限操作历史 `hs`，账本单调增长。 -/
theorem nodeCoalg_history_sub (s : NodeState) (hs : List NodeOp) :
    s.ledger.Sub (nodeCoalg.runHistory s hs).ledger := by
  induction hs generalizing s with
  | nil => exact NodeLedger.sub_refl _
  | cons q qs ih =>
      exact NodeLedger.sub_trans (nodeCoalg_step_sub s q) (ih (nodeCoalg.step s q).2)

private theorem lookupSeal_isSome_of_mem {k : Bytes} {m : ModSeal}
    {xs : List (Bytes × ModSeal)} (hMem : (k, m) ∈ xs) :
    (lookupSeal k xs).isSome = true := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases hd with ⟨k', m'⟩
      dsimp only [lookupSeal]
      cases hEq : (k' == k) with
      | true => rfl
      | false =>
          cases hMem with
          | head =>
              have hRefl : (k == k) = true := beq_self_eq_true k
              rw [hRefl] at hEq
              cases hEq
          | tail _ hTl => exact ih hTl

private theorem lookupAnyRefuted_isSome_of_mem {refuted : List (Bytes × ModSeal)}
    {ks : List Bytes} {k : Bytes} {m : ModSeal}
    (hRef : (k, m) ∈ refuted) (hIn : k ∈ ks) :
    (lookupAnyRefuted refuted ks).isSome = true := by
  induction ks with
  | nil => cases hIn
  | cons x xs ih =>
      dsimp only [lookupAnyRefuted]
      cases hLk : lookupSeal x refuted with
      | some _ => rfl
      | none =>
          cases hIn with
          | head =>
              have hSome := lookupSeal_isSome_of_mem hRef
              rw [hLk] at hSome
              cases hSome
          | tail _ hTl => exact ih hTl

/-- **反驳永久短路定理**：一旦键 `k` 写入 `refuted`，无论后续发生任何操作历史 `hs`，
    只要 `k ∈ target :: premises`，`checkGate target premises` 必然返回阻断印章。 -/
theorem refuted_gate_permanent (s : NodeState) (k : Bytes) (mSeal : ModSeal)
    (hs : List NodeOp) (target : Bytes) (premises : List Bytes)
    (hIn : k ∈ target :: premises) :
    let s₁ := (nodeCoalg.step s (.recordRefuted k mSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    ((nodeCoalg.step s₂ (.checkGate target premises)).1).isSome = true := by
  intro s₁ s₂
  have hSub : s₁.ledger.Sub s₂.ledger := nodeCoalg_history_sub s₁ hs
  have hMem : (k, mSeal) ∈ s₂.ledger.refuted := hSub.2 (k, mSeal) (List.Mem.head _)
  exact lookupAnyRefuted_isSome_of_mem hMem hIn

/-- **一致性账本门禁**：已被证伪的键永远不能再通过 `recordSolved` 记入 `solved`。 -/
theorem cannot_record_solved_after_refuted (s : NodeState) (k : Bytes) (rSeal mSeal : ModSeal)
    (hs : List NodeOp) :
    let s₁ := (nodeCoalg.step s (.recordRefuted k rSeal)).2
    let s₂ := nodeCoalg.runHistory s₁ hs
    (nodeCoalg.step s₂ (.recordSolved k mSeal)).1 = false ∧
    (nodeCoalg.step s₂ (.recordSolved k mSeal)).2 = s₂ := by
  intro s₁ s₂
  have hSub : s₁.ledger.Sub s₂.ledger := nodeCoalg_history_sub s₁ hs
  have hMem : (k, rSeal) ∈ s₂.ledger.refuted := hSub.2 (k, rSeal) (List.Mem.head _)
  have hSome := lookupSeal_isSome_of_mem hMem
  dsimp only [nodeCoalg]
  cases hLk : lookupSeal k s₂.ledger.refuted with
  | none => rw [hLk] at hSome; cases hSome
  | some _ => exact ⟨rfl, rfl⟩

/- ## 4. 纯文本配置、账本、会话与外部适配回执编解码（零 JSON 依赖） -/

structure NodeConfig where
  defaultBackend : Bytes := asciiBytes "codex"
  adapterDir     : Bytes := asciiBytes "adapters"
  kernelSock     : Bytes := asciiBytes ".lojita/kerneld.sock"
  casDir         : Bytes := asciiBytes ".lojita/cas"
  model          : Bytes := []
  maxConcurrency : Nat   := 4
  timeoutMs      : Nat   := 180000
  deriving Repr, DecidableEq, Inhabited

/-- 外部后端适配器通过 `fd=3` 回传的结构化回执。 -/
structure AdapterReceipt where
  ok         : Bool       := false
  role       : Bytes      := []   -- "solve" | "refute"
  sessionRef : Bytes      := []
  file       : Bytes      := []
  witness    : Bytes      := []   -- 反驳声明名（仅 role=refute）
  deps       : List Bytes := []
  message    : Bytes      := []
  deriving Repr, DecidableEq, Inhabited

/-- 并发 `race` 中单条分支的声明规格。 -/
structure BranchSpec where
  name       : Bytes      := []
  role       : Bytes      := asciiBytes "solve"  -- "solve" | "refute"
  kind       : Bytes      := asciiBytes "empty"  -- "empty" | "persist"
  dir        : Bytes      := []                  -- persist 分支目录（empty 分支自动分配）
  mode       : Bytes      := asciiBytes "fresh"  -- "fresh" | "resume"
  backend    : Bytes      := []                  -- 空则继承 NodeConfig.defaultBackend
  model      : Bytes      := []                  -- 空则继承 NodeConfig.model
  promptFile : Bytes      := []
  witness    : Bytes      := []                  -- 反驳声明名（可由 adapter 回执覆盖）
  specType   : Bytes      := []                  -- 可选目标规约类型表达式（强类型反驳门禁）
  deps       : List Bytes := []
  deriving Repr, DecidableEq, Inhabited

private def isSpace (b : UInt8) : Bool := b == 32 || b == 9 || b == 13
private def trimL : Bytes → Bytes
  | [] => []
  | b :: bs => if isSpace b then trimL bs else b :: bs
def trim (bs : Bytes) : Bytes := (trimL (trimL bs).reverse).reverse

def splitByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: bs =>
    let rest := splitByte sep bs
    if b == sep then [] :: rest
    else match rest with | [] => [[b]] | r :: rs => (b :: r) :: rs

def splitFirst (sep : UInt8) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: bs =>
    if b == sep then some ([], bs)
    else (splitFirst sep bs).map fun (l, r) => (b :: l, r)

private def parseNatLoop (acc : Nat) : Bytes → Option Nat
  | [] => some acc
  | b :: bs =>
    if b >= 48 && b <= 57 then parseNatLoop (acc * 10 + (b.toNat - 48)) bs
    else none

def parseNat (bs : Bytes) : Option Nat :=
  match trim bs with
  | [] => none
  | xs => parseNatLoop 0 xs

/-- 解析 `key=value` 行格式配置（复用 `activation.conf` 风格）。 -/
def parseKvLines (raw : Bytes) : List (Bytes × Bytes) :=
  (splitByte 10 raw).filterMap fun line =>
    let t := trim line
    match t with
    | [] => none
    | 35 :: _ => none -- '#'
    | _ =>
      match splitFirst 61 t with -- '='
      | none => none
      | some (k, v) =>
        let kt := trim k
        if kt.isEmpty then none else some (kt, trim v)

def lookupKv (k : String) (kvs : List (Bytes × Bytes)) : Option Bytes :=
  let kb := asciiBytes k
  (kvs.find? (fun p => p.1 == kb)).map Prod.snd

def lookupAllKv (k : String) (kvs : List (Bytes × Bytes)) : List Bytes :=
  let kb := asciiBytes k
  kvs.filterMap fun p => if p.1 == kb && !p.2.isEmpty then some p.2 else none

def parseNodeConfig (base : NodeConfig) (raw : Bytes) : NodeConfig :=
  let kvs := parseKvLines raw
  { defaultBackend := (lookupKv "backend" kvs).getD base.defaultBackend
    adapterDir     := (lookupKv "adapter_dir" kvs).getD base.adapterDir
    kernelSock     := (lookupKv "kernel_sock" kvs).getD base.kernelSock
    casDir         := (lookupKv "cas_dir" kvs).getD base.casDir
    model          := (lookupKv "model" kvs).getD base.model
    maxConcurrency := ((lookupKv "max_concurrency" kvs).bind parseNat).getD base.maxConcurrency
    timeoutMs      := ((lookupKv "timeout_ms" kvs).bind parseNat).getD base.timeoutMs }

def formatLedger (L : NodeLedger) : Bytes :=
  let fmtRow (tag : UInt8) (e : Bytes × ModSeal) : Bytes :=
    [tag, 9] ++ e.1 ++ [9] ++ e.2.modName ++ [9] ++ e.2.snapHash ++ [10]
  let sRows := L.solved.reverse.foldl (fun acc e => acc ++ fmtRow 83 e) []  -- 'S'
  let rRows := L.refuted.reverse.foldl (fun acc e => acc ++ fmtRow 82 e) [] -- 'R'
  sRows ++ rRows

def parseLedger (raw : Bytes) : NodeLedger :=
  (splitByte 10 raw).foldl (fun acc line =>
    match splitByte 9 line with -- '\t'
    | [[83], k, mn, sh] =>
        { acc with solved := (k, ⟨sh, mn⟩) :: acc.solved }
    | [[82], k, mn, sh] =>
        { acc with refuted := (k, ⟨sh, mn⟩) :: acc.refuted }
    | _ => acc) {}

def formatSession (backend sessionRef : Bytes) : Bytes :=
  asciiBytes "backend=" ++ backend ++ [10] ++ asciiBytes "session_ref=" ++ sessionRef ++ [10]

def parseSession (raw : Bytes) : Bytes × Bytes :=
  let kvs := parseKvLines raw
  ((lookupKv "backend" kvs).getD [], (lookupKv "session_ref" kvs).getD [])

def parseAdapterReceipt (raw : Bytes) : AdapterReceipt :=
  let kvs := parseKvLines raw
  let st := (lookupKv "STATUS" kvs).getD []
  { ok         := st == asciiBytes "OK"
    role       := (lookupKv "ROLE" kvs).getD []
    sessionRef := (lookupKv "SESSION" kvs).getD []
    file       := (lookupKv "FILE" kvs).getD []
    witness    := (lookupKv "WITNESS" kvs).getD []
    deps       := lookupAllKv "DEP" kvs
    message    := (lookupKv "MSG" kvs).getD [] }

def parseBranchSpec (raw : Bytes) : BranchSpec :=
  let kvs := parseKvLines raw
  { name       := (lookupKv "name" kvs).getD (asciiBytes "branch")
    role       := (lookupKv "role" kvs).getD (asciiBytes "solve")
    kind       := (lookupKv "kind" kvs).getD (asciiBytes "empty")
    dir        := (lookupKv "dir" kvs).getD []
    mode       := (lookupKv "mode" kvs).getD (asciiBytes "fresh")
    backend    := (lookupKv "backend" kvs).getD []
    model      := (lookupKv "model" kvs).getD []
    promptFile := (lookupKv "prompt" kvs).getD []
    witness    := (lookupKv "witness" kvs).getD []
    specType   := (lookupKv "spec" kvs).getD []
    deps       := lookupAllKv "dep" kvs }

/-- 账本编解码往返自测定理（`rfl`）。 -/
theorem ledger_codec_sample :
    let L : NodeLedger :=
      { solved  := [(asciiBytes "P0", ⟨asciiBytes "aaa", asciiBytes "Mod0"⟩)]
        refuted := [(asciiBytes "Bad", ⟨asciiBytes "bbb", asciiBytes "RefMod"⟩)] }
    parseLedger (formatLedger L) = L := rfl

end LojitaOrch.Spec
