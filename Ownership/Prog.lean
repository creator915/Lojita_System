import Ownership.Base
import Ownership.Spec

namespace Ownership.Prog
open LojitaCtx.Posix LojitaCtx.Oracle Ownership.Base Ownership.Spec

/-
# 并发所有权调度演算（`Ownership.Prog`）

1. **目录线性切分与扁平键索引**：
   - `SplitEntries` / `SplitCtx`：无隐式复制的静态目录无交切分见证；
   - `lookupKey` / `freshKey` / `setKey` / `delKey`：按 `Bytes` 名称扁平计算目录形状（零位置塔膨胀）。
2. **局部服务与根服务完全同构（自循环态射 $s \longrightarrow s$，编译期零试错）**：
   - 取消旧版 `srvI`/`srvOwner` 割裂与体内可提前 `stopSharedOwner` 的缺陷；
   - 局部服务通过结构化作用域 `withLocalServer` 挂载到单一静态子树对象 `srvSt : ResSt`：
     - 进入 `body` 时：`slotName` 从可变目录中借出锁定（`body` 内既不能直接改写该子树，也写不出提前关停），
       同时向服务语境 `Θ` 注入 `(epId, .custom sig)`；
     - `body` 内串行与 `Prog.par` 分支均可凭 `epId ∈ Θ` 调用 `callShared`（收发纯 `.dat`，无 `serviceStopped` 试错）；
     - `body` 全部调用态射归约完结后，结构性退出循环、移出 `epId`，将**同一形状静态对象 `srvSt`** 交回给后续 `k`！
3. **跨作用域链接规则 `SubSrvCtx` + `Prog.weaken`（$\Psi_{\text{caller}} \subseteq \Psi_{\text{env}}$）**：
   - 直接在当前作用域内调用未挂载或已关闭服务本来即无法通过编译；
   - `Prog.weaken` 支持把带假设 `Θ₁` 的子程序模块安全嵌入更宽活跃语境 `Θ₂`，若缺失服务则编译拒收（附 `: False` 自测）。
4. **并发竞速与批抢占原语**：保留 `Prog.par`、`awaitAnyP` 与 `abortManyP`。
-/

/- ## 1. 静态无交切分与目录槽位状态 -/

/-- 显式线性切分见证：将目录条目 `Γ` 无交划分为 `Γ₁` 与 `Γ₂`（零复制、零丢失）。 -/
inductive SplitEntries {α : Type} (key : α → Bytes) : List α → List α → List α → Type where
  | nil : SplitEntries key [] [] []
  | left (e : α) {Γ Γ₁ Γ₂ : List α} :
      (Γ₂.all (fun x => key x != key e)) = true →
      SplitEntries key Γ Γ₁ Γ₂ →
      SplitEntries key (e :: Γ) (e :: Γ₁) Γ₂
  | right (e : α) {Γ Γ₁ Γ₂ : List α} :
      (Γ₁.all (fun x => key x != key e)) = true →
      SplitEntries key Γ Γ₁ Γ₂ →
      SplitEntries key (e :: Γ) Γ₁ (e :: Γ₂)

def SplitEntries.swap {α : Type} {key : α → Bytes} {Γ Γ₁ Γ₂ : List α}
    (sp : SplitEntries key Γ Γ₁ Γ₂) : SplitEntries key Γ Γ₂ Γ₁ :=
  match sp with
  | .nil            => .nil
  | .left e h tail  => .right e h tail.swap
  | .right e h tail => .left e h tail.swap

abbrev SplitRes := SplitEntries (α := Bytes × ResSt) Prod.fst

/-- 活跃所有权目录上下文 `DirCtx` 中的条目状态：
    仅含静态文件/目录与有限可抢占 Worker（局部 `Server` 经 `withLocalServer` 作用域托管，不在可变目录中暴露 `stop`）。 -/
inductive SlotSt : Type where
  | file    (ty : ValTy)
  | dir     (entries : List (Bytes × SlotSt))
  | workerI (ret : ValTy) (endF : EndFam)
  deriving Inhabited

mutual
  def SlotSt.beq : SlotSt → SlotSt → Bool
    | .file t₁,       .file t₂       => t₁ == t₂
    | .dir es₁,       .dir es₂       => DirCtx.beq es₁ es₂
    | .workerI r₁ f₁, .workerI r₂ f₂ => (r₁ == r₂) && (f₁ == f₂)
    | _,              _              => false
  termination_by structural s _ => s

  def DirCtx.beq : List (Bytes × SlotSt) → List (Bytes × SlotSt) → Bool
    | [],             []             => true
    | (k₁, s₁) :: r₁, (k₂, s₂) :: r₂ => (k₁ == k₂) && s₁.beq s₂ && DirCtx.beq r₁ r₂
    | _,              _              => false
  termination_by structural xs _ => xs
end

mutual
  theorem SlotSt.beq_iff : (a b : SlotSt) → (a.beq b = true ↔ a = b)
    | .file t₁, .file t₂ => by simp [SlotSt.beq]
    | .dir es₁, .dir es₂ => by
      simp only [SlotSt.beq, SlotSt.dir.injEq]
      exact DirCtx.beq_iff es₁ es₂
    | .workerI r₁ f₁, .workerI r₂ f₂ => by simp [SlotSt.beq]
    | .file _, .dir _ | .file _, .workerI ..
    | .dir _, .file _ | .dir _, .workerI ..
    | .workerI .., .file _ | .workerI .., .dir _ => by simp [SlotSt.beq]

  theorem DirCtx.beq_iff (xs ys : List (Bytes × SlotSt)) :
      DirCtx.beq xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [DirCtx.beq]
    | cons x r₁ =>
      cases ys with
      | nil => simp [DirCtx.beq]
      | cons y r₂ =>
        rcases x with ⟨k₁, s₁⟩
        rcases y with ⟨k₂, s₂⟩
        simp only [DirCtx.beq, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq]
        rw [SlotSt.beq_iff s₁ s₂, DirCtx.beq_iff r₁ r₂]
end

@[instance] def SlotSt.instDecidableEq : DecidableEq SlotSt := fun a b =>
  if h : a.beq b = true then isTrue ((SlotSt.beq_iff a b).mp h)
  else isFalse (fun hEq => h ((SlotSt.beq_iff a b).mpr hEq))

abbrev DirCtx := List (Bytes × SlotSt)
abbrev SplitCtx := SplitEntries (α := Bytes × SlotSt) Prod.fst

mutual
  def SlotSt.ofRes : ResSt → SlotSt
    | .file t => .file t
    | .dir es => .dir (DirCtx.ofResEntries es)
  termination_by structural s => s

  def DirCtx.ofResEntries : ResEntries → DirCtx
    | []          => []
    | (k, s) :: r => (k, SlotSt.ofRes s) :: DirCtx.ofResEntries r
  termination_by structural es => es
end

/-- 按 `Bytes` 名称扁平查找、新鲜性判定、更新与删除。 -/
def lookupKey {α : Type} (n : Bytes) : List (Bytes × α) → Option α
  | []           => none
  | (k, v) :: xs => if k == n then some v else lookupKey n xs

def freshKey {α : Type} (n : Bytes) (xs : List (Bytes × α)) : Bool :=
  (lookupKey n xs).isNone

def setKey {α : Type} (n : Bytes) (newVal : α) : List (Bytes × α) → List (Bytes × α)
  | []           => []
  | (k, v) :: xs => if k == n then (k, newVal) :: xs else (k, v) :: setKey n newVal xs

def delKey {α : Type} (n : Bytes) : List (Bytes × α) → List (Bytes × α)
  | []           => []
  | (k, v) :: xs => if k == n then xs else (k, v) :: delKey n xs

def disjointDir (Δ₁ Δ₂ : DirCtx) : Bool :=
  Δ₁.all (fun e => freshKey e.1 Δ₂)

/-- 显式目录重排见证（不丢不复制）。 -/
inductive Reorder : DirCtx → DirCtx → Type where
  | refl  {Γ : DirCtx} : Reorder Γ Γ
  | cons  {Γ Δ : DirCtx} (e : Bytes × SlotSt) : Reorder Γ Δ → Reorder (e :: Γ) (e :: Δ)
  | swap  {Γ : DirCtx} (a b : Bytes × SlotSt) : Reorder (a :: b :: Γ) (b :: a :: Γ)
  | trans {Γ Δ Θ : DirCtx} : Reorder Γ Δ → Reorder Δ Θ → Reorder Γ Θ

def workCtx (ret : ValTy) (endF : EndFam) (names : List Bytes) : DirCtx :=
  names.map (fun n => (n, .workerI ret endF))

def distinctNames : List Bytes → Bool
  | []      => true
  | n :: ns => !ns.contains n && distinctNames ns

def allWorkersIn (ret : ValTy) (endF : EndFam) (victims : List Bytes) (Γ : DirCtx) : Bool :=
  victims.all (fun n => lookupKey n Γ == some (.workerI ret endF))

def IdxVec (endF : EndFam) : Nat → Type
  | 0     => PUnit
  | k + 1 => endF.Idx × IdxVec endF k

def recoverManySlots (endF : EndFam) :
    (victims : List Bytes) → IdxVec endF victims.length → DirCtx → DirCtx
  | [],      PUnit.unit, Γ => Γ
  | n :: ns, (i, rest),  Γ =>
    recoverManySlots endF ns rest (setKey n (SlotSt.ofRes (endF.atIdx i)) Γ)

/- ## 2. 服务语境 `SharedCtx`（$\Psi$）与子进程契约语境 `SpecCtx` -/

/-- 活跃服务接口种类（与根服务同构，客户端无 `stop` 权）。 -/
inductive SharedKind : Type where
  | oracle
  | custom (sig : WireSig)
  deriving Repr, DecidableEq, Inhabited

/-- 活跃服务语境 `Θ`（文档中的 $\Psi$），跨 `Prog.par` 自由共享。 -/
abbrev SharedCtx := List (Bytes × SharedKind)

/-- 语境包含关系 `SubSrvCtx Θ₁ Θ₂`（$\Psi_{\text{caller}} \subseteq \Psi_{\text{env}}$）：
    用于把带假设 `Θ₁` 的子 `Prog` 模块安全链接进外层活跃语境 `Θ₂`。 -/
def SubSrvCtx (Θ₁ Θ₂ : SharedCtx) : Prop :=
  ∀ (ep : Bytes) (sk : SharedKind), lookupKey ep Θ₁ = some sk → lookupKey ep Θ₂ = some sk

theorem SubSrvCtx.refl (Θ : SharedCtx) : SubSrvCtx Θ Θ :=
  fun _ _ h => h

theorem SubSrvCtx.trans {Θ₁ Θ₂ Θ₃ : SharedCtx}
    (h₁₂ : SubSrvCtx Θ₁ Θ₂) (h₂₃ : SubSrvCtx Θ₂ Θ₃) : SubSrvCtx Θ₁ Θ₃ :=
  fun ep sk h => h₂₃ ep sk (h₁₂ ep sk h)

theorem SubSrvCtx.cons_right {Θ₁ Θ₂ : SharedCtx} (ep : Bytes) (sk : SharedKind)
    (hFresh : freshKey ep Θ₁ = true) (hSub : SubSrvCtx Θ₁ Θ₂) :
    SubSrvCtx Θ₁ ((ep, sk) :: Θ₂) := by
  intro ep' sk' hLook
  dsimp only [lookupKey]
  cases hEq : (ep == ep') with
  | false => exact hSub ep' sk' hLook
  | true =>
    have hName : ep = ep' := beq_iff_eq.mp hEq
    subst hName
    unfold freshKey at hFresh
    rw [hLook] at hFresh
    cases hFresh

theorem SubSrvCtx.cons_both {Θ₁ Θ₂ : SharedCtx} (ep : Bytes) (sk : SharedKind)
    (hSub : SubSrvCtx Θ₁ Θ₂) :
    SubSrvCtx ((ep, sk) :: Θ₁) ((ep, sk) :: Θ₂) := by
  intro ep' sk' hLook
  dsimp only [lookupKey] at hLook ⊢
  cases hEq : (ep == ep') with
  | true => rw [hEq] at hLook; exact hLook
  | false => rw [hEq] at hLook; exact hSub ep' sk' hLook

/-- 逻辑标识与契约规格：区分自循环 `Server`（$s \longrightarrow s$）与有限 `Worker`（$s \longrightarrow \text{EndFam}$）。 -/
abbrev IslandId := Bytes

inductive IslandRole : Type where
  | localSrv (st : ResSt) (sig : WireSig)
  | worker   (reqDir : ResEntries) (ret : ValTy) (endF : EndFam)
  deriving DecidableEq, Inhabited

structure IslandSpec where
  name : IslandId
  role : IslandRole
  deriving DecidableEq, Inhabited

abbrev SpecCtx := List (Bytes × IslandSpec)

/- ## 3. 单步命令 `Cmd` 与有限线性并发脚本 `Prog`（零 `serviceStopped` 试错） -/

/-- 在活跃服务语境 `Θ` 下的单步原子命令（`callShared` 收发纯 `.dat`，无 `serviceStopped` 运行期错误）。 -/
inductive Cmd (Θ : SharedCtx) : SlotSt → SlotSt → Type → Type 1 where
  | read {t : ValTy} :
      Cmd Θ (.file t) (.file t) t.Denote
  | reorder {Γ Δ : DirCtx} (p : Reorder Γ Δ) :
      Cmd Θ (.dir Γ) (.dir Δ) Unit
  | create {Γ : DirCtx} (n : Bytes) (t : ValTy)
      (hFresh : freshKey n Γ = true) (v : t.Denote) :
      Cmd Θ (.dir Γ) (.dir ((n, .file t) :: Γ)) Unit
  | unlink {Γ : DirCtx} {t : ValTy} (n : Bytes)
      (hFile : lookupKey n Γ = some (.file t)) :
      Cmd Θ (.dir Γ) (.dir (delKey n Γ)) Unit
  | mkdir {Γ : DirCtx} (n : Bytes)
      (hFresh : freshKey n Γ = true) :
      Cmd Θ (.dir Γ) (.dir ((n, .dir []) :: Γ)) Unit
  | rmdir {Γ : DirCtx} (n : Bytes)
      (hEmpty : lookupKey n Γ = some (.dir [])) :
      Cmd Θ (.dir Γ) (.dir (delKey n Γ)) Unit
  | callShared {s : SlotSt} {sig : WireSig} (ep : Bytes)
      (hShared : lookupKey ep Θ = some (.custom sig)) (req : sig.req.Denote) :
      Cmd Θ s s sig.rep.Denote
  | callOracleCheck {s : SlotSt} (ep : Bytes)
      (hOracle : lookupKey ep Θ = some .oracle) (deps : List ModRef) (mod : ModRef) :
      Cmd Θ s s (Except Bytes ModSeal)
  | callOracleVerify {s : SlotSt} (ep : Bytes)
      (hOracle : lookupKey ep Θ = some .oracle) (cand : ExeSeal) :
      Cmd Θ s s (Except Bytes Bool)

def Cmd.weaken {Θ₁ Θ₂ : SharedCtx} {s t : SlotSt} {A : Type}
    (hSub : SubSrvCtx Θ₁ Θ₂) : Cmd Θ₁ s t A → Cmd Θ₂ s t A
  | .read                        => .read
  | .reorder p                   => .reorder p
  | .create n t hf v             => .create n t hf v
  | .unlink n hf                 => .unlink n hf
  | .mkdir n hf                  => .mkdir n hf
  | .rmdir n he                  => .rmdir n he
  | .callShared ep hs req        => .callShared ep (hSub ep _ hs) req
  | .callOracleCheck ep ho ds m  => .callOracleCheck ep (hSub ep .oracle ho) ds m
  | .callOracleVerify ep ho cand => .callOracleVerify ep (hSub ep .oracle ho) cand

/-- 有限线性所有权与并发调度脚本 `Prog Ψ Θ s₁ s₂ A`（`μ`）：
    - 局部 `Server` 仅通过结构化 `withLocalServer` 挂载，与根服务同构，零提前关停、零悬垂调用；
    - `Prog` 与 `ActivationPolicy`（`alwaysOn` / `lazySocket`）完全解耦，激活策略由外置配置文件决定。 -/
inductive Prog (Ψ : SpecCtx) : SharedCtx → SlotSt → SlotSt → Type → Type 1 where
  | done {Θ : SharedCtx} {s : SlotSt} {A : Type} (a : A) :
      Prog Ψ Θ s s A
  | step {Θ : SharedCtx} {s t u : SlotSt} {A B : Type}
      (c : Cmd Θ s t A) (k : A → Prog Ψ Θ t u B) :
      Prog Ψ Θ s u B
  | focus {Θ : SharedCtx} {Γ : DirCtx} {s t u : SlotSt} {A B : Type}
      (n : Bytes) (hAt : lookupKey n Γ = some s)
      (child : Prog Ψ Θ s t A)
      (k : A → Prog Ψ Θ (.dir (setKey n t Γ)) u B) :
      Prog Ψ Θ (.dir Γ) u B
  | par {Θ : SharedCtx} {Γ Γ₁ Γ₂ Δ₁ Δ₂ : DirCtx} {u : SlotSt} {A B C : Type}
      (sp : SplitCtx Γ Γ₁ Γ₂)
      (hDisj : disjointDir Δ₁ Δ₂ = true)
      (p₁ : Prog Ψ Θ (.dir Γ₁) (.dir Δ₁) A)
      (p₂ : Prog Ψ Θ (.dir Γ₂) (.dir Δ₂) B)
      (k : A → B → Prog Ψ Θ (.dir (Δ₁ ++ Δ₂)) u C) :
      Prog Ψ Θ (.dir Γ) u C
  | withLocalServer {Θ : SharedCtx} {Γ Δ : DirCtx} {u : SlotSt} {A B : Type}
      {srvSt : ResSt} {sig : WireSig}
      (epId slotName specKey : Bytes)
      (hSpec : lookupKey specKey Ψ = some ⟨specKey, .localSrv srvSt sig⟩)
      (hSlot : lookupKey slotName Γ = some (SlotSt.ofRes srvSt))
      (hFreshOut : freshKey slotName Δ = true)
      (body : Prog Ψ ((epId, .custom sig) :: Θ) (.dir (delKey slotName Γ)) (.dir Δ) A)
      (k : A → Prog Ψ Θ (.dir ((slotName, SlotSt.ofRes srvSt) :: Δ)) u B) :
      Prog Ψ Θ (.dir Γ) u B
  | spawnWorker {Θ : SharedCtx} {Γ : DirCtx} {u : SlotSt} {A : Type}
      {reqDir : ResEntries} {ret : ValTy} {endF : EndFam}
      (slotName specKey : Bytes)
      (hSpec : lookupKey specKey Ψ = some ⟨specKey, .worker reqDir ret endF⟩)
      (hDir : lookupKey slotName Γ = some (.dir (DirCtx.ofResEntries reqDir)))
      (k : Prog Ψ Θ (.dir (setKey slotName (.workerI ret endF) Γ)) u A) :
      Prog Ψ Θ (.dir Γ) u A
  | awaitWorker {Θ : SharedCtx} {Γ : DirCtx} {u : SlotSt} {A : Type}
      {ret : ValTy} {endF : EndFam}
      (slotName : Bytes)
      (hW : lookupKey slotName Γ = some (.workerI ret endF))
      (k : Option ret.Denote → (i : endF.Idx) →
        Prog Ψ Θ (.dir (setKey slotName (SlotSt.ofRes (endF.atIdx i)) Γ)) u A) :
      Prog Ψ Θ (.dir Γ) u A
  | awaitAnyP {Θ : SharedCtx} {u : SlotSt} {A : Type}
      {ret : ValTy} {endF : EndFam}
      (names : List Bytes)
      (hNonEmpty : names ≠ [])
      (hDistinct : distinctNames names = true)
      (onDone : (n : Bytes) → (hMem : n ∈ names) → ret.Denote → (i : endF.Idx) →
        Prog Ψ Θ (.dir (setKey n (SlotSt.ofRes (endF.atIdx i)) (workCtx ret endF names))) u A)
      (onPending : Prog Ψ Θ (.dir (workCtx ret endF names)) u A) :
      Prog Ψ Θ (.dir (workCtx ret endF names)) u A
  | abortManyP {Θ : SharedCtx} {Γ : DirCtx} {u : SlotSt} {A : Type}
      {ret : ValTy} {endF : EndFam}
      (victims : List Bytes)
      (hDistinct : distinctNames victims = true)
      (hAllW : allWorkersIn ret endF victims Γ = true)
      (k : (idxs : IdxVec endF victims.length) →
        Prog Ψ Θ (.dir (recoverManySlots endF victims idxs Γ)) u A) :
      Prog Ψ Θ (.dir Γ) u A

/-- **跨作用域语境削弱/链接规则（$\Psi_{\text{caller}} \subseteq \Psi_{\text{env}}$）**：
    允许在当前活跃语境 `Θ₂` 中复用仅依赖子语境 `Θ₁` 的 `Prog` 模块（含嵌套 `withLocalServer`）；
    若 `Θ₁` 含未挂载或已退出服务，则 `SubSrvCtx Θ₁ Θ₂` 不可构造，编译器直接拒收。 -/
def Prog.weaken {Ψ : SpecCtx} {Θ₁ Θ₂ : SharedCtx} {s t : SlotSt} {A : Type}
    (hSub : SubSrvCtx Θ₁ Θ₂) : Prog Ψ Θ₁ s t A → Prog Ψ Θ₂ s t A
  | .done a => .done a
  | .step c k => .step (c.weaken hSub) (fun a => (k a).weaken hSub)
  | .focus n hAt child k => .focus n hAt (child.weaken hSub) (fun a => (k a).weaken hSub)
  | .par sp dj p₁ p₂ k => .par sp dj (p₁.weaken hSub) (p₂.weaken hSub) (fun a b => (k a b).weaken hSub)
  | .withLocalServer ep sn sk hs hslot hfo body k =>
    .withLocalServer ep sn sk hs hslot hfo
      (body.weaken (SubSrvCtx.cons_both ep _ hSub))
      (fun a => (k a).weaken hSub)
  | .spawnWorker sn sk hs hd k => .spawnWorker sn sk hs hd (k.weaken hSub)
  | .awaitWorker sn hw k => .awaitWorker sn hw (fun r i => (k r i).weaken hSub)
  | .awaitAnyP ns hne hd onD onP =>
    .awaitAnyP ns hne hd (fun n hm r i => (onD n hm r i).weaken hSub) (onP.weaken hSub)
  | .abortManyP vs hd ha k => .abortManyP vs hd ha (fun idxs => (k idxs).weaken hSub)

/-- 结构化单子顺序复合 `Prog.bind`（零 `sorry`）。 -/
def Prog.bind {Ψ : SpecCtx} {Θ : SharedCtx} {s t u : SlotSt} {A B : Type}
    (p : Prog Ψ Θ s t A) (f : A → Prog Ψ Θ t u B) : Prog Ψ Θ s u B :=
  match p with
  | .done a => f a
  | .step c k => .step c (fun a => (k a).bind f)
  | .focus n hAt child k => .focus n hAt child (fun a => (k a).bind f)
  | .par sp dj p₁ p₂ k => .par sp dj p₁ p₂ (fun a b => (k a b).bind f)
  | .withLocalServer ep sn sk hs hslot hfo body k =>
    .withLocalServer ep sn sk hs hslot hfo body (fun a => (k a).bind f)
  | .spawnWorker sn sk hs hd k => .spawnWorker sn sk hs hd (k.bind f)
  | .awaitWorker sn hw k => .awaitWorker sn hw (fun r i => (k r i).bind f)
  | .awaitAnyP ns hne hd onD onP =>
    .awaitAnyP ns hne hd (fun n hm r i => (onD n hm r i).bind f) (onP.bind f)
  | .abortManyP vs hd ha k => .abortManyP vs hd ha (fun idxs => (k idxs).bind f)

/-- 单槽抢占 `abortOneP` 直接由 `abortManyP` 派生。 -/
def abortOneP {Ψ : SpecCtx} {Θ : SharedCtx} {Γ : DirCtx} {u : SlotSt} {A : Type}
    {ret : ValTy} {endF : EndFam}
    (victim : Bytes)
    (hW : lookupKey victim Γ = some (.workerI ret endF))
    (k : (i : endF.Idx) →
      Prog Ψ Θ (.dir (setKey victim (SlotSt.ofRes (endF.atIdx i)) Γ)) u A) :
    Prog Ψ Θ (.dir Γ) u A :=
  .abortManyP (ret := ret) [victim] rfl
    (by simp [allWorkersIn, hW])
    (fun (i, PUnit.unit) => k i)

/- ## 4. 编译期链接拒收验证与具体并发/局部服务示例 -/

/-- **编译期自测（`: False`）**：未挂载（或已退出 `withLocalServer`）的服务 `[101]` 不可链接入空语境 `[]`
    或仅含根预言机的语境 `[([1], .oracle)]`。 -/
theorem unmounted_service_cannot_link :
    SubSrvCtx [([101], .custom credDbSig)] [([1], .oracle)] → False := by
  intro hSub
  have h := hSub [101] (.custom credDbSig) rfl
  cases h

abbrev dbSpecCtx : SpecCtx :=
  [([100], ⟨[100], .localSrv credDbResSt credDbSig⟩)]

/-- 独立子程序模块：声明自身假设 `Θ_caller = [([101], .custom credDbSig)]`，对空目录槽发起一次凭证调用并删除该目录。 -/
def dbCallSubProg (dirName : Bytes) (secret : Bytes) (delta : UInt32) :
    Prog dbSpecCtx [([101], .custom credDbSig)]
      (.dir [(dirName, .dir [])]) (.dir (delKey dirName [(dirName, .dir [])])) (Bytes ⊕ UInt32) :=
  .step (.callShared (sig := credDbSig) [101] rfl (secret, delta)) fun rep =>
  .step (.rmdir dirName (by simp [lookupKey])) fun _ =>
  .done rep

/-- **具体 `Prog` 示例 1（`parLocalServerProg`）**：
    1. 在空目录创建 `[100]/[99]`（初值 `10`）；
    2. 通过 `withLocalServer` 将 `[100]` 挂载为自循环局部服务（端点 `[101]`），`[100]` 在 `body` 内锁定不可提前关停；
    3. `body` 内拆分两个无交子目录 `[97]`、`[98]` 并行调用 `[101]`（经 `Prog.weaken` 复用 `dbCallSubProg`）；
    4. `body` 归约完结后结构性退出循环，自动收回同一形状对象 `[100]`（含更新后文件 `[99]`），读取终值并清理回 `Dir []`！ -/
def parLocalServerProg (secret : Bytes) :
    Prog dbSpecCtx [([1], .oracle)] (.dir []) (.dir [])
      ((Bytes ⊕ UInt32) × (Bytes ⊕ UInt32) × UInt32) :=
  .step (.mkdir [100] rfl) fun _ =>
  .focus [100] rfl (.step (.create [99] .uint32 rfl 10) .done) fun _ =>
  .withLocalServer (srvSt := credDbResSt) (sig := credDbSig) (Δ := [])
    [101] [100] [100] rfl
    (by simp [credDbResSt, SlotSt.ofRes, DirCtx.ofResEntries, lookupKey, setKey])
    rfl
    (body :=
      let hSub : SubSrvCtx [([101], .custom credDbSig)] [([101], .custom credDbSig), ([1], .oracle)] :=
        SubSrvCtx.cons_both [101] (.custom credDbSig) (fun _ _ h => by cases h)
      .step (.mkdir [97] rfl) fun _ =>
      .step (.mkdir [98] rfl) fun _ =>
      .par
        (Γ₁ := [([97], .dir [])])
        (Γ₂ := [([98], .dir [])])
        (Δ₁ := [])
        (Δ₂ := [])
        (SplitEntries.right (key := Prod.fst) ([98], SlotSt.dir []) rfl
          (SplitEntries.left (key := Prod.fst) ([97], SlotSt.dir []) rfl .nil))
        rfl
        ((dbCallSubProg [97] secret 12).weaken hSub)
        ((dbCallSubProg [98] secret 20).weaken hSub)
        fun rA rB => .done (rA, rB))
    fun (rA, rB) =>
      .focus [100] rfl
        (.focus [99] rfl (.step .read .done) fun finalVal =>
         .step (.unlink (t := .uint32) [99] rfl) fun _ => .done finalVal)
        fun finalVal =>
          .step (.rmdir [100] rfl) fun _ =>
          .done (rA, rB, finalVal)

abbrev emptyWorkerEnd : EndFam := EndFam.singleton (.dir [])
abbrev workerSpecCtx : SpecCtx :=
  [([119], ⟨[119], .worker [] .uint32 emptyWorkerEnd⟩)]

/-- **具体 `Prog` 示例 2（`batchPreemptProg`）**：
    并行派生两个 Worker `[1]`、`[2]` 与文件 `[9]`，使用 `abortManyP` 批量抢占回收两个 Worker，
    保持 `[9]` 不受影响并全部清理回 `Dir []`。 -/
def batchPreemptProg :
    Prog workerSpecCtx [] (.dir []) (.dir []) UInt32 :=
  .step (.create [9] .uint32 rfl 77) fun _ =>
  .step (.mkdir [2] rfl) fun _ =>
  .step (.mkdir [1] rfl) fun _ =>
  .spawnWorker [1] [119] rfl (by simp [DirCtx.ofResEntries, lookupKey]) <|
  .spawnWorker [2] [119] rfl (by simp [DirCtx.ofResEntries, lookupKey, setKey]) <|
  .abortManyP (ret := .uint32) (endF := emptyWorkerEnd) [[1], [2]] rfl rfl fun (⟨0, _⟩, ⟨0, _⟩, PUnit.unit) =>
    .step (.rmdir [1] (by simp [recoverManySlots, EndFam.atIdx, emptyWorkerEnd, EndFam.singleton, SlotSt.ofRes, DirCtx.ofResEntries, lookupKey, setKey])) fun _ =>
    .step (.rmdir [2] (by simp [recoverManySlots, EndFam.atIdx, emptyWorkerEnd, EndFam.singleton, SlotSt.ofRes, DirCtx.ofResEntries, lookupKey, setKey, delKey])) fun _ =>
    .focus [9] rfl (.step .read .done) fun v =>
    .step (.unlink (t := .uint32) [9] rfl) fun _ =>
    .done v

end Ownership.Prog
